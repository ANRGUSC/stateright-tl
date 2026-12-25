//! The worker process and its protocol. See `integration/lasso-worker/PROTOCOL.md`.
use super::{
    super::*,
    LASSO_REVISION, LassoFailure, WorkerInfo,
    query::{Column, Node, Sent},
};
use std::{
    fmt::Write as _,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        Mutex,
        mpsc::{Receiver, RecvTimeoutError, Sender, channel, sync_channel},
    },
    time::Duration,
};

pub(super) const PROTOCOL: u32 = 1;
const MAGIC: &[u8] = b"stateright-lasso";
const HEADER: usize = 25;
/// The worker's bound on a request.
const MAX_REQUEST: u64 = 16 << 30;
const MAX_REPLY: u64 = 1 << 30;
/// A worker that says nothing for this long at the start is no worker.
const START: Duration = Duration::from_secs(60);
const STDERR: usize = 4096;

const HELLO: u8 = 1;
const GRAPH: u8 = 2;
const COLUMN: u8 = 3;
const KEEP: u8 = 4;
const CHECK: u8 = 5;
const FINISH: u8 = 6;
const READY: u8 = 129;
const LOADED: u8 = 130;
const ANSWER: u8 = 133;
const ERROR: u8 = 255;

/// The sources a worker is built from, in the order `setup.sh` reads them.
const SOURCES: [&[u8]; 5] = [
    include_bytes!("../../../integration/lasso-worker/lean-toolchain"),
    include_bytes!("../../../integration/lasso-worker/lakefile.toml"),
    include_bytes!("../../../integration/lasso-worker/lake-manifest.json"),
    include_bytes!("../../../integration/lasso-worker/Bridge.lean"),
    include_bytes!("../../../integration/lasso-worker/Main.lean"),
];
/// The POSIX `cksum` of the worker sources and their length. This detects stale builds, not tampering.
pub(super) fn digest() -> String {
    let mut crc = 0u32;
    let mut len = 0u64;
    let mut feed = |byte: u8| {
        crc ^= (byte as u32) << 24;
        for _ in 0..8 {
            crc = (crc << 1) ^ if crc >> 31 == 1 { 0x04C1_1DB7 } else { 0 };
        }
    };
    for byte in SOURCES.into_iter().flatten() {
        feed(*byte);
        len += 1;
    }
    let mut n = len;
    while n > 0 {
        feed(n as u8);
        n >>= 8;
    }
    format!("{}-{len}", !crc)
}

/// Find the worker without searching the PATH or anything that depends on the current directory.
pub(super) fn locate(given: Option<&Path>) -> Result<PathBuf, LassoFailure> {
    let hint =
        "Run integration/lasso-worker/setup.sh from the sources of this version of Stateright";
    let named = |path: PathBuf, by: &str| {
        // Otherwise the system would look up a bare name on the PATH.
        let path = std::path::absolute(&path).unwrap_or(path);
        if path.is_file() {
            Ok(path)
        } else {
            let path = path.display();
            Err(LassoFailure::Missing(format!(
                "{by} names {path}, which is not a file. {hint}"
            )))
        }
    };
    if let Some(path) = given {
        return named(path.into(), "LassoOptions::executable");
    }
    if let Some(path) = std::env::var_os("STATERIGHT_LASSO").filter(|p| !p.is_empty()) {
        return named(path.into(), "STATERIGHT_LASSO");
    }
    let var = |name| {
        std::env::var_os(name)
            .filter(|p| !p.is_empty())
            .map(PathBuf::from)
    };
    // The XDG specification says to ignore a relative path.
    let xdg = var("XDG_DATA_HOME").filter(|p| p.is_absolute());
    let Some(data) = xdg.or_else(|| Some(var("HOME")?.join(".local/share"))) else {
        return Err(LassoFailure::Missing(format!(
            "neither STATERIGHT_LASSO nor HOME is set. {hint}"
        )));
    };
    let versions = data.join("stateright-lasso");
    let path = versions.join(digest()).join("stateright-lasso");
    if path.is_file() {
        return Ok(path);
    }
    let mut message = format!("{} does not exist", path.display());
    if std::fs::read_dir(&versions).is_ok_and(|mut d| d.next().is_some()) {
        message += ", though workers for other versions are installed next to it";
    }
    Err(LassoFailure::Missing(format!(
        "{message}. {hint}, or name a worker in STATERIGHT_LASSO"
    )))
}

/// Every frame and its answer carry these numbers, so an answer cannot be taken for that of another request.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Ids {
    pub session: u64,
    pub graph: u64,
    pub query: u64,
}

struct Frame(Vec<u8>);
impl Frame {
    fn new(kind: u8, ids: Ids, payload: usize) -> Self {
        let mut f = Self(Vec::with_capacity(8 + HEADER + payload));
        f.u64(0);
        f.0.push(kind);
        for n in [ids.session, ids.graph, ids.query] {
            f.u64(n);
        }
        f
    }
    fn u32(&mut self, n: u32) {
        self.0.extend(n.to_le_bytes());
    }
    fn u64(&mut self, n: u64) {
        self.0.extend(n.to_le_bytes());
    }
    fn done(mut self) -> Vec<u8> {
        let len = self.0.len() as u64 - 8;
        self.0[..8].copy_from_slice(&len.to_le_bytes());
        self.0
    }
}
pub(super) fn hello_frame(ids: Ids) -> Vec<u8> {
    let mut f = Frame::new(HELLO, ids, MAGIC.len() + 4);
    f.0.extend(MAGIC);
    f.u32(PROTOCOL);
    f.done()
}
pub(super) fn graph_frame<M: Model>(ids: Ids, g: &Graph<M>) -> Result<Vec<u8>, LassoFailure> {
    let (states, edges, roots) = (g.states.len(), g.stats.edges, g.roots.len());
    let large =
        || LassoFailure::Unsupported("the graph is too large for the worker protocol".into());
    let size = states
        .checked_add(edges)
        .and_then(|n| n.checked_add(roots)?.checked_mul(4))
        .and_then(|n| n.checked_add(24 + edges / 8 + 1))
        .filter(|n| *n as u64 <= MAX_REQUEST - HEADER as u64)
        .ok_or_else(large)?;
    let narrow = |n: usize| u32::try_from(n).map_err(|_| large());
    let mut f = Frame::new(GRAPH, ids, size);
    for n in [states, edges, roots] {
        f.u64(n as u64);
    }
    for &r in &g.roots {
        f.u32(narrow(r)?);
    }
    for row in &g.out {
        f.u32(narrow(row.len())?);
    }
    let mut stutter = vec![0u8; edges.div_ceil(8)];
    for (i, e) in g.out.iter().flatten().enumerate() {
        f.u32(narrow(e.to)?);
        stutter[i / 8] |= (e.action.is_none() as u8) << (i % 8);
    }
    f.0.extend(stutter);
    Ok(f.done())
}
pub(super) fn column_frame(ids: Ids, number: u32, c: &Column) -> Vec<u8> {
    let mut f = Frame::new(COLUMN, ids, 5 + c.bits.len());
    f.u32(number);
    f.0.push(c.steps as u8);
    f.0.extend(&c.bits);
    f.done()
}
pub(super) fn keep_frame(ids: Ids, columns: u32) -> Vec<u8> {
    let mut f = Frame::new(KEEP, ids, 4);
    f.u32(columns);
    f.done()
}
/// Without this at its end, a recorded request would stop the worker when the file ends.
pub(super) fn finish_frame(ids: Ids) -> Vec<u8> {
    Frame::new(FINISH, ids, 0).done()
}
/// Without nodes this asks for a fair run.
pub(super) fn check_frame<S, A>(
    ids: Ids,
    fs: &[Fairness<S, A>],
    nodes: Option<&[Node]>,
) -> Vec<u8> {
    let count = nodes.map_or(0, <[Node]>::len);
    let mut f = Frame::new(CHECK, ids, 9 + 9 * (fs.len() + count));
    f.0.push(nodes.is_none() as u8);
    f.u32(fs.len() as u32);
    for (j, class) in fs.iter().enumerate() {
        f.0.push(class.strong as u8);
        f.u32(2 * j as u32);
        f.u32(2 * j as u32 + 1);
    }
    f.u32(count as u32);
    for &Node(op, a, b) in nodes.unwrap_or(&[]) {
        f.0.push(op);
        f.u32(a);
        f.u32(b);
    }
    f.done()
}

/// Reads a payload of known length. Every read checks that the bytes are there.
struct Payload<'a>(&'a [u8]);
impl<'a> Payload<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], LassoFailure> {
        let (head, tail) = self
            .0
            .split_at_checked(n)
            .ok_or_else(|| LassoFailure::Protocol("a message ends early".into()))?;
        self.0 = tail;
        Ok(head)
    }
    fn u8(&mut self) -> Result<u8, LassoFailure> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, LassoFailure> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, LassoFailure> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn string(&mut self) -> Result<String, LassoFailure> {
        let n = self.u32()? as usize;
        String::from_utf8(self.take(n)?.into())
            .map_err(|_| LassoFailure::Protocol("a message is not UTF-8".into()))
    }
    fn end(self) -> Result<(), LassoFailure> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(LassoFailure::Protocol(
                "a message has trailing bytes".into(),
            ))
        }
    }
}

pub(super) struct Answer {
    pub trace: Option<Trace>,
    pub parse: Duration,
    pub check: Duration,
}
pub(super) fn answer(payload: &[u8]) -> Result<Answer, LassoFailure> {
    let invalid = |m: &str| LassoFailure::Protocol(m.into());
    let mut p = Payload(payload);
    let parse = Duration::from_nanos(p.u64()?);
    let check = Duration::from_nanos(p.u64()?);
    let outcome = p.u8()?;
    let _explored = p.u64()?;
    let (prefix, cycle) = (p.u64()?, p.u64()?);
    let trace = match outcome {
        0 if prefix == 0 && cycle == 0 => None,
        1 => {
            // Compare before converting or allocating.
            if prefix.checked_add(cycle).and_then(|n| n.checked_mul(8)) != Some(p.0.len() as u64) {
                return Err(invalid(
                    "a counterexample has another length than announced",
                ));
            }
            let mut hops = |n: u64| -> Result<Vec<Hop>, LassoFailure> {
                (0..n)
                    .map(|_| Ok((p.u32()? as usize, p.u32()? as usize)))
                    .collect()
            };
            let (prefix, cycle) = (hops(prefix)?, hops(cycle)?);
            let Some(&(start, _)) = prefix.first().or(cycle.first()) else {
                return Err(invalid("a counterexample is empty"));
            };
            Some(Trace {
                start,
                prefix,
                cycle,
            })
        }
        _ => return Err(invalid("unknown outcome")),
    };
    p.end()?;
    Ok(Answer {
        trace,
        parse,
        check,
    })
}

pub(super) type Received = Result<(u8, Ids, Vec<u8>), LassoFailure>;
/// Read one frame. A false length costs no more memory than the bytes that actually arrive.
pub(super) fn read_frame(input: &mut impl Read) -> Received {
    let gone = |e: std::io::Error| {
        LassoFailure::Exited(match e.kind() {
            std::io::ErrorKind::UnexpectedEof => "its output ended".into(),
            _ => format!("reading its output failed: {e}"),
        })
    };
    let mut len = [0; 8];
    input.read_exact(&mut len).map_err(gone)?;
    let len = u64::from_le_bytes(len);
    if !(HEADER as u64..=MAX_REPLY).contains(&len) {
        return Err(LassoFailure::Protocol(format!(
            "a message claims {len} bytes"
        )));
    }
    let mut header = [0; HEADER];
    input.read_exact(&mut header).map_err(gone)?;
    let mut payload = vec![];
    let expected = len - HEADER as u64;
    let read = input
        .take(expected)
        .read_to_end(&mut payload)
        .map_err(gone)?;
    if read as u64 != expected {
        return Err(LassoFailure::Exited(
            "its output ended inside a message".into(),
        ));
    }
    let id = |i: usize| u64::from_le_bytes(header[i..i + 8].try_into().unwrap());
    let ids = Ids {
        session: id(1),
        graph: id(9),
        query: id(17),
    };
    Ok((header[0], ids, payload))
}

/// A running worker. Three threads move its bytes, so neither side can block the other on a full pipe and the
/// caller can always give up. Dropping it kills and reaps the process.
pub(super) struct Worker {
    child: Child,
    input: Sender<Vec<u8>>,
    output: Receiver<Received>,
    stderr: Arc<Mutex<Vec<u8>>>,
    cancel: Option<Arc<AtomicBool>>,
    pub session: u64,
    pub info: WorkerInfo,
    pub columns: Sent,
}
impl Drop for Worker {
    fn drop(&mut self) {
        // It holds nothing worth saving. Both calls fail only if it is already gone.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Worker {
    pub fn start(
        path: PathBuf,
        cancel: Option<Arc<AtomicBool>>,
        until: Option<Instant>,
    ) -> Result<Self, LassoFailure> {
        let mut child = Command::new(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                let hint = "Check that it is executable and built for this machine";
                LassoFailure::Start(format!("{}: {e}. {hint}", path.display()))
            })?;
        let mut stdin = child.stdin.take().expect("piped");
        let mut stdout = child.stdout.take().expect("piped");
        let mut pipe = child.stderr.take().expect("piped");
        let (input, frames) = channel::<Vec<u8>>();
        std::thread::spawn(move || {
            for frame in frames {
                // A broken pipe shows as the end of the output.
                if stdin.write_all(&frame).and_then(|_| stdin.flush()).is_err() {
                    break;
                }
            }
        });
        // One slot, so a worker that talks too much waits instead of filling memory.
        let (answers, output) = sync_channel(1);
        std::thread::spawn(move || {
            loop {
                let frame = read_frame(&mut stdout);
                let last = frame.is_err();
                if answers.send(frame).is_err() || last {
                    break;
                }
            }
        });
        let stderr = Arc::new(Mutex::new(vec![]));
        let tail = stderr.clone();
        std::thread::spawn(move || {
            let mut piece = [0; 1024];
            while let Ok(n @ 1..) = pipe.read(&mut piece) {
                let mut tail = tail.lock().unwrap();
                tail.extend(&piece[..n]);
                let excess = tail.len().saturating_sub(STDERR);
                tail.drain(..excess);
            }
        });
        let session = rand::random();
        let mut worker = Self {
            child,
            input,
            output,
            stderr,
            cancel,
            session,
            info: WorkerInfo {
                executable: path,
                protocol: PROTOCOL,
                lasso: String::new(),
                lean: String::new(),
                sources: String::new(),
                target: String::new(),
            },
            columns: Sent::default(),
        };
        worker.hello(until)?;
        Ok(worker)
    }
    fn hello(&mut self, until: Option<Instant>) -> Result<(), LassoFailure> {
        let ids = Ids {
            session: self.session,
            graph: 0,
            query: 0,
        };
        let patience = Instant::now() + START;
        let limit = until.map_or(patience, |t| t.min(patience));
        let reply = self.request(vec![hello_frame(ids)], ids, READY, Some(limit));
        let payload = reply.map_err(|e| match e {
            LassoFailure::Interrupted(Reason::Timeout) if until != Some(limit) => {
                LassoFailure::Start(format!("no greeting within {START:?}"))
            }
            // It knows only what it reads, so its refusal is about the version.
            LassoFailure::Rejected(m) => {
                LassoFailure::Incompatible(format!("{m}. Run setup.sh again"))
            }
            other => other,
        })?;
        let mut p = Payload(&payload);
        let protocol = p.u32()?;
        if protocol != PROTOCOL {
            return Err(LassoFailure::Incompatible(format!(
                "it speaks protocol {protocol}, this crate {PROTOCOL}. Run setup.sh again"
            )));
        }
        for text in [
            &mut self.info.lasso,
            &mut self.info.lean,
            &mut self.info.sources,
            &mut self.info.target,
        ] {
            *text = p.string()?;
        }
        p.end()?;
        for (what, found, expected) in [
            ("Lasso revision", &self.info.lasso, LASSO_REVISION),
            ("source digest", &self.info.sources, &digest()),
        ] {
            if found != expected {
                return Err(LassoFailure::Incompatible(format!(
                    "{} has {what} {found:?}, this crate needs {expected:?}. Run setup.sh again",
                    self.info.executable.display()
                )));
            }
        }
        Ok(())
    }
    /// Hand over the graph. Returns the time the worker spent on it.
    pub fn load<M: Model>(
        &mut self,
        frame: Vec<u8>,
        g: &Graph<M>,
        until: Option<Instant>,
    ) -> Result<Duration, LassoFailure> {
        let id = |i: usize| u64::from_le_bytes(frame[i..i + 8].try_into().unwrap());
        let ids = Ids {
            session: id(9),
            graph: id(17),
            query: id(25),
        };
        let payload = self.request(vec![frame], ids, LOADED, until)?;
        let mut p = Payload(&payload);
        let (states, edges) = (p.u64()?, p.u64()?);
        let time = Duration::from_nanos(p.u64()?);
        p.end()?;
        if (states, edges) != (g.states.len() as u64, g.stats.edges as u64) {
            return Err(LassoFailure::Protocol(
                "the worker loaded another graph".into(),
            ));
        }
        Ok(time)
    }
    pub fn check(
        &mut self,
        ids: Ids,
        frames: Vec<Vec<u8>>,
        until: Option<Instant>,
    ) -> Result<Answer, LassoFailure> {
        answer(&self.request(frames, ids, ANSWER, until)?)
    }
    /// Send frames and wait for the one answer they produce. After any error the worker must be dropped.
    fn request(
        &mut self,
        frames: Vec<Vec<u8>>,
        ids: Ids,
        kind: u8,
        until: Option<Instant>,
    ) -> Result<Vec<u8>, LassoFailure> {
        let limits = Limits {
            deadline: until,
            cancel: self.cancel.clone(),
            ..Limits::default()
        };
        for frame in frames {
            // The writer has stopped if the worker is gone. The reader knows why.
            let _ = self.input.send(frame);
        }
        loop {
            let (got, from, payload) = match self.output.recv_timeout(Duration::from_millis(10)) {
                Ok(Ok(frame)) => frame,
                Ok(Err(LassoFailure::Exited(m))) => return Err(self.exited(m)),
                Ok(Err(e)) => return Err(e),
                Err(RecvTimeoutError::Timeout) => {
                    limits.poll().map_err(LassoFailure::Interrupted)?;
                    continue;
                }
                Err(RecvTimeoutError::Disconnected) => {
                    return Err(self.exited("its output ended".into()));
                }
            };
            if from != ids {
                return Err(LassoFailure::Protocol(
                    "an answer to another request".into(),
                ));
            }
            if got == ERROR {
                let mut p = Payload(&payload);
                let message = p.string()?;
                p.end()?;
                return Err(LassoFailure::Rejected(message));
            }
            if got != kind {
                return Err(LassoFailure::Protocol(format!(
                    "message {got} instead of {kind}"
                )));
            }
            // An answer that arrives too late is still not used.
            limits.poll().map_err(LassoFailure::Interrupted)?;
            return Ok(payload);
        }
    }
    /// Explain an end of output with the exit status and the last words on stderr.
    fn exited(&mut self, mut message: String) -> LassoFailure {
        for _ in 0..50 {
            if let Ok(Some(status)) = self.child.try_wait() {
                let _ = write!(message, " ({status})");
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        // Let the last bytes through.
        std::thread::sleep(Duration::from_millis(2));
        let tail = self.stderr.lock().unwrap();
        let text = String::from_utf8_lossy(&tail);
        if !text.trim().is_empty() {
            let _ = write!(message, ". It wrote: {}", text.trim());
        }
        LassoFailure::Exited(message)
    }
    /// Is the process still there?
    pub fn alive(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }
    pub fn peak_kib(&self) -> Option<u64> {
        let status = std::fs::read_to_string(format!("/proc/{}/status", self.child.id())).ok()?;
        let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
        line.trim().strip_suffix(" kB")?.trim().parse().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn answers_are_checked() {
        let payload = |outcome: u8, counts: [u64; 3], hops: &[u32]| {
            let mut b = [0u64.to_le_bytes(), 0u64.to_le_bytes()].concat();
            b.push(outcome);
            b.extend(counts.iter().flat_map(|n| n.to_le_bytes()));
            b.extend(hops.iter().flat_map(|n| n.to_le_bytes()));
            b
        };
        assert!(answer(&payload(0, [7, 0, 0], &[])).unwrap().trace.is_none());
        let t = answer(&payload(1, [0, 1, 1], &[4, 0, 5, 2])).unwrap().trace;
        let expected = Trace {
            start: 4,
            prefix: vec![(4, 0)],
            cycle: vec![(5, 2)],
        };
        assert_eq!(t, Some(expected));
        for bad in [
            payload(2, [0, 0, 0], &[]),
            payload(0, [0, 1, 0], &[1, 1]),
            payload(0, [0, 0, 0], &[1]),
            payload(1, [0, 0, 0], &[]),
            payload(1, [0, 1, 1], &[4, 0, 5]),
            payload(1, [0, u64::MAX, 2], &[1, 1]),
            payload(1, [0, 1 << 61, 0], &[]),
            payload(0, [0, 0, 0], &[])[..20].to_vec(),
        ] {
            assert!(matches!(answer(&bad), Err(LassoFailure::Protocol(_))));
        }
    }
    #[test]
    fn a_false_length_allocates_nothing() {
        let mut input = [&(MAX_REPLY - 1).to_le_bytes()[..], &[0; 30]].concat();
        assert!(matches!(
            read_frame(&mut &input[..]),
            Err(LassoFailure::Exited(_))
        ));
        input[..8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(matches!(
            read_frame(&mut &input[..]),
            Err(LassoFailure::Protocol(_))
        ));
        input[..8].copy_from_slice(&3u64.to_le_bytes());
        assert!(matches!(
            read_frame(&mut &input[..]),
            Err(LassoFailure::Protocol(_))
        ));
    }
}
