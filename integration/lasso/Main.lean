/-
  The worker process. It reads frames on stdin and answers on stdout until stdin closes. PROTOCOL.md specifies them.

  Everything here is unverified: decoding, cloning parallel targets and turning a counterexample back into slots.
  `Raw.check` validates the decoded graph before any search, and the Rust side validates every counterexample.
-/
import Bridge
import BuildInfo
import Std.Data.HashMap
open Lasso

namespace StaterightLasso

def protocolVersion : Nat := 1
def magic : String := "stateright-lasso"

/-- No frame may be longer. The Rust side rejects a graph that would exceed it. -/
def maxFrame : Nat := 16 * 2 ^ 30

/-! ## Bytes -/

def getU32 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! i).toNat ||| (b.get! (i + 1)).toNat <<< 8 ||| (b.get! (i + 2)).toNat <<< 16 ||| (b.get! (i + 3)).toNat <<< 24

def getU64 (b : ByteArray) (i : Nat) : Nat := getU32 b i ||| getU32 b (i + 4) <<< 32

def putLE (b : ByteArray) (bytes n : Nat) : ByteArray :=
  bytes.fold (fun i _ b => b.push (n >>> (8 * i)).toUInt8) b

def putU32 (b : ByteArray) (n : Nat) : ByteArray := putLE b 4 n
def putU64 (b : ByteArray) (n : Nat) : ByteArray := putLE b 8 n
def putString (b : ByteArray) (s : String) : ByteArray := putU32 b s.utf8ByteSize ++ s.toUTF8

/-- A cursor over a payload. Every read checks that the bytes are there. -/
structure Reader where
  bytes : ByteArray
  pos : Nat := 0

abbrev Decode := StateT Reader (Except String)

def advance (n : Nat) : Decode Nat := do
  let r ← get
  if r.pos + n ≤ r.bytes.size then
    set { r with pos := r.pos + n }
    return r.pos
  else throw "payload ends early"

def u8 : Decode Nat := do let i ← advance 1; return ((← get).bytes.get! i).toNat
def u32 : Decode Nat := do let i ← advance 4; return getU32 (← get).bytes i
def u64 : Decode Nat := do let i ← advance 8; return getU64 (← get).bytes i

/-- `n` numbers of four bytes each. The length is checked before anything is allocated. -/
def u32s (n : Nat) : Decode (Array Nat) := do
  let i ← advance (4 * n)
  let b := (← get).bytes
  return n.fold (fun k _ a => a.push (getU32 b (i + 4 * k))) (Array.mkEmpty n)

def raw (n : Nat) : Decode ByteArray := do
  let i ← advance n
  return (← get).bytes.extract i (i + n)

def decode (b : ByteArray) (d : Decode α) : Except String α := do
  let (a, r) ← d.run { bytes := b }
  if r.pos == b.size then return a else throw "payload has trailing bytes"

/-- Bits needed for `n` flags, and no stray ones. -/
def column (n : Nat) : Decode Column := do
  let c ← raw ((n + 7) / 8)
  if n % 8 != 0 && (c.get! (c.size - 1)).toNat >>> (n % 8) != 0 then throw "bits beyond the end of a column"
  return c

/-! ## Loading a graph -/

/-- Send every step but the first between the same two states to a clone of the target. -/
def liftParallel (states : Nat) (offsets targets : Array Nat) : Array Nat × Array Nat := Id.run do
  -- the last source seen to reach each target, plus one
  let mut last := Array.replicate states 0
  let mut lifted := targets
  let mut clones := #[]
  for s in [0:states] do
    for e in [offsets[s]!:offsets[s + 1]!] do
      let t := targets[e]!
      if last[t]! == s + 1 then
        lifted := lifted.set! e (states + clones.size)
        clones := clones.push t
      else last := last.set! t (s + 1)
  return (lifted, clones)

structure Loaded where
  graph : Graph
  edges : Nat

def loadGraph : Decode Loaded := do
  let states ← u64
  let edges ← u64
  let nroots ← u64
  let roots ← u32s nroots
  let degrees ← u32s states
  let targets ← u32s edges
  let stutter ← column edges
  let offsets := degrees.foldl (fun a d => a.push (a.back! + d)) (Array.mkEmpty (states + 1) |>.push 0)
  if offsets.back! != edges then throw "row lengths do not add up to the number of steps"
  if targets.any (· ≥ states) then throw "a step leads outside the graph"
  if roots.isEmpty then throw "no initial state"
  for s in [0:states] do
    for e in [offsets[s]!:offsets[s + 1]!] do
      if stutter.bit e && targets[e]! != s then throw "a stutter step changes the state"
  let (lifted, clones) := liftParallel states offsets targets
  let g : Raw := { states, roots := roots.toList, offsets, targets, lifted, clones }
  if h : g.check = true then return { graph := ⟨g, g.valid_of_check h⟩, edges }
  else throw "the graph is not closed and total"

/-! ## Queries -/

structure Columns where
  /-- Whether each column describes steps, and its bits. Its index is its id. -/
  all : Array (Bool × Column) := #[]

structure Request where
  feasibility : Bool
  fair : List Fair
  goal : Formula Atom
  state : List Column
  step : List Column

/-- Local numbers for the columns a query uses, in order of first use. -/
structure Used where
  ids : Std.HashMap Nat Nat := {}
  state : Array Column := #[]
  step : Array Column := #[]

def useColumn (cols : Columns) (id : Nat) (used : Used) : Except String (Bool × Nat × Used) := do
  let some (isStep, bits) := cols.all[id]? | throw s!"unknown column {id}"
  match used.ids[id]? with
  | some i => return (isStep, i, used)
  | none =>
    if isStep then
      let i := used.step.size
      return (true, i, { used with ids := used.ids.insert id i, step := used.step.push bits })
    else
      let i := used.state.size
      return (false, i, { used with ids := used.ids.insert id i, state := used.state.push bits })

def request (cols : Columns) : Decode Request := do
  let feasibility ← u8
  if feasibility > 1 then throw "unknown kind of query"
  let mut used : Used := {}
  let mut fair := #[]
  for _ in [0:← u32] do
    let strong ← u8
    if strong > 1 then throw "unknown kind of fairness"
    let (isStep, enabled, used') ← useColumn cols (← u32) used
    if isStep then throw "enabledness must be a state column"
    let (isStep, taken, used') ← useColumn cols (← u32) used'
    if !isStep then throw "taken must be a step column"
    used := used'
    fair := fair.push { strong := strong == 1, enabled, taken }
  -- operands come first, so a shared subformula is one shared value
  let mut nodes : Array (Formula Atom) := #[]
  for _ in [0:← u32] do
    let op ← u8
    let a ← u32
    let b ← u32
    let sub (i : Nat) : Decode (Formula Atom) := match nodes[i]? with
      | some f => return f
      | none => throw "a formula refers to a later node"
    let node : Formula Atom ← match op with
      | 0 => pure .ff
      | 1 => pure .tt
      | 2 =>
        let (isStep, i, used') ← useColumn cols a used
        used := used'
        pure (.atom (if isStep then stepAtom i else stateAtom i))
      | 3 => pure (.not (← sub a))
      | 4 => pure (.and (← sub a) (← sub b))
      | 5 => pure (.or (← sub a) (← sub b))
      | 6 => pure (.next (← sub a))
      | 7 => pure (.until (← sub a) (← sub b))
      | 8 => pure (.release (← sub a) (← sub b))
      | _ => throw s!"unknown operator {op}"
    nodes := nodes.push node
  let goal ← match feasibility, nodes.back? with
    | 0, some f => pure f
    | 1, none => pure .ff
    | _, _ => throw "a property needs a formula and a feasibility query has none"
  return { feasibility := feasibility == 1, fair := fair.toList, goal, state := used.state.toList, step := used.step.toList }

/-! ## Counterexamples -/

/-- The slot of the step from `u` that leads to `v`. Lifting makes it unique. -/
def slotOf (g : Raw) (u v : Nat) : Except String (Nat × Nat) := do
  let s := g.base u
  let first := g.offset s
  let mut found := none
  for k in [0:g.degree s] do
    if g.lift (first + k) == v then
      if found.isSome then throw "two steps of a row lead to the same lifted state"
      found := some k
  match found with
  | some k => return (s, k)
  | none => throw "the counterexample takes a step that does not exist"

def hops (g : Raw) : List Nat → Except String (Array (Nat × Nat))
  | [] => return #[]
  | u :: rest => do
    let mut u := u
    let mut out := #[]
    for v in rest do
      out := out.push (← slotOf g u v)
      u := v
    return out

/-- Lasso's `loop` repeats the last state of `stem` in front of the cycle proper, whose last state steps back to its
first. See `EmptinessResult` and `lassoAt`. Dropping the automaton state may repeat system states, never steps. -/
def lasso (g : Raw) (stem loop : List (Nat × Nat)) : Except String (Array (Nat × Nat) × Array (Nat × Nat)) := do
  let stem := stem.map (·.1)
  let cycle := loop.tail.map (·.1)
  let some entry := cycle.head? | throw "the counterexample has no cycle"
  if stem.getLast? != some entry then throw "the cycle does not start where the stem ends"
  return (← hops g stem, ← hops g (cycle ++ [entry]))

/-! ## The loop -/

structure Header where
  kind : UInt8
  session : Nat
  graph : Nat
  query : Nat

def headerSize : Nat := 25

/-- Read exactly `n` bytes, a bounded piece at a time so a false length cannot force a huge allocation. -/
def readExact (input : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  while out.size < n do
    let piece ← input.read (min (n - out.size) (2 ^ 20)).toUSize
    if piece.isEmpty then break
    out := piece.copySlice 0 out out.size piece.size false
  return out

def readFrame (input : IO.FS.Stream) : IO (Option (Header × ByteArray)) := do
  let len ← readExact input 8
  if len.isEmpty then return none
  if len.size < 8 then throw (IO.userError "input ends inside a frame")
  let len := getU64 len 0
  if len < headerSize || len > maxFrame then throw (IO.userError s!"frame length {len} is out of range")
  let h ← readExact input headerSize
  let payload ← readExact input (len - headerSize)
  if h.size + payload.size != len then throw (IO.userError "input ends inside a frame")
  return some ({ kind := h.get! 0, session := getU64 h 1, graph := getU64 h 9, query := getU64 h 17 }, payload)

def reply (output : IO.FS.Stream) (h : Header) (kind : UInt8) (payload : ByteArray) : IO Unit := do
  let b := putU64 (ByteArray.emptyWithCapacity (33 + payload.size)) (headerSize + payload.size)
  let b := putU64 (putU64 (putU64 (b.push kind) h.session) h.graph) h.query
  output.write (b ++ payload)
  output.flush

structure State where
  session : Option Nat := none
  graph : Option (Nat × Loaded) := none
  columns : Columns := {}

def hello (payload : ByteArray) : Except String ByteArray := do
  let version ← decode payload do
    let m ← raw magic.utf8ByteSize
    if m != magic.toUTF8 then throw "bad magic"
    u32
  if version != protocolVersion then
    throw s!"this worker speaks protocol {protocolVersion}, the client asked for {version}"
  return [lassoRevision, Lean.versionString, sourceDigest, System.Platform.target].foldl putString
    (putU32 .empty protocolVersion)

def check (g : Raw) (r : EmptinessResult (Nat × Nat)) : Except String (ByteArray → ByteArray) := do
  match r with
  | .empty n => return fun b => putU64 (putU64 (putU64 (b.push 0) n) 0) 0
  | .nonEmpty stem loop =>
    let (prefix', cycle) ← lasso g stem loop
    return fun b =>
      let b := putU64 (putU64 (putU64 (b.push 1) 0) prefix'.size) cycle.size
      (prefix' ++ cycle).foldl (fun b (s, k) => putU32 (putU32 b s) k) b

def handle (output : IO.FS.Stream) (st : State) (h : Header) (payload : ByteArray) : IO State := do
  let ok {α} (r : Except String α) : IO α := IO.ofExcept r
  let start ← IO.monoNanosNow
  if h.kind == 1 then
    if st.session.isSome then throw (IO.userError "second hello")
    reply output h 129 (← ok (hello payload))
    return { session := some h.session }
  if st.session != some h.session then throw (IO.userError "frame of another session")
  if h.kind == 2 then
    let loaded ← ok (decode payload loadGraph)
    let g := loaded.graph.1
    let ns := (← IO.monoNanosNow) - start
    reply output h 130 ([g.states, loaded.edges, g.size, ns].foldl putU64 .empty)
    return { st with graph := some (h.graph, loaded), columns := {} }
  let some (id, loaded) := st.graph | throw (IO.userError "no graph is loaded")
  if id != h.graph then throw (IO.userError "frame of another graph")
  match h.kind with
  | 3 =>
    let col ← ok <| decode payload do
      let id ← u32
      if id != st.columns.all.size then throw s!"column {id} is out of order"
      let isStep ← u8
      if isStep > 1 then throw "unknown kind of column"
      return (isStep == 1, ← column (if isStep == 1 then loaded.edges else loaded.graph.1.states))
    return { st with columns := ⟨st.columns.all.push col⟩ }
  | 4 =>
    let keep ← ok (decode payload u32)
    return { st with columns := ⟨st.columns.all.take keep⟩ }
  | 5 =>
    let r ← ok (decode payload (request st.columns))
    let parsed ← IO.monoNanosNow
    let g := loaded.graph
    let answer ← IO.lazyPure fun _ =>
      if r.feasibility then checkFeasible g r.state r.step r.fair else checkProperty g r.state r.step r.fair r.goal
    -- the answer is computed when it is inspected
    let body ← ok (check g.1 answer)
    let done ← IO.monoNanosNow
    reply output h 133 (body (putU64 (putU64 .empty (parsed - start)) (done - parsed)))
    return st
  | k => throw (IO.userError s!"unknown frame kind {k}")

partial def serve (input output : IO.FS.Stream) (st : State) : IO Unit := do
  let some (h, payload) ← readFrame input | return
  let st ← try handle output st h payload catch e =>
    reply output h 255 (putString .empty (toString e))
    throw e
  serve input output st

end StaterightLasso

open StaterightLasso in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    try serve (← IO.getStdin) (← IO.getStdout) {} catch e =>
      IO.eprintln s!"stateright-lasso: {e}"
      return 1
    return 0
  | ["--version"] =>
    IO.println s!"stateright-lasso protocol {protocolVersion}, Lasso {lassoRevision}, Lean {Lean.versionString}, sources {sourceDigest}, {System.Platform.target}"
    return 0
  | _ =>
    IO.eprintln "stateright-lasso speaks a binary protocol on stdin and stdout. The only option is --version."
    return 2
