use srtl_symbolic::{Verdict, direct};
use std::{env, fs, path::Path, time::Duration};
fn main() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    let [_, backend, file, choices, depth] = args.as_slice() else {
        return Err("usage: direct auto|z3|manyan step.rs choices depth".into());
    };
    let backend = match backend.as_str() {
        "auto" if env::var_os("MANYAN").is_some() => "manyan",
        "auto" => "z3",
        "manyan" | "z3" => backend.as_str(),
        _ => return Err("expected auto, z3 or manyan".into()),
    };
    eprintln!("selected {backend}");
    let path = env::var_os(backend.to_uppercase()).ok_or("set Z3 or MANYAN")?;
    let v = direct::check(
        &fs::read_to_string(file).map_err(|e| e.to_string())?,
        choices.parse().map_err(|_| "choices")?,
        depth.parse().map_err(|_| "depth")?,
        backend,
        Path::new(&path),
        Duration::from_secs(30),
    )?;
    match v {
        Verdict::SafeThrough(d) => println!("{{\"safe_through\":{d}}}"),
        Verdict::Violation(i) => println!("{{\"inputs\":{i:?}}}"),
        Verdict::Unknown(e) => return Err(e),
    }
    Ok(())
}
