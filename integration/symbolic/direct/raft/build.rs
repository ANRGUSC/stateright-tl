// Keep the source model verbatim, including its private properties. Leave the
// standalone example CLI (and its dev-only dependencies) out of this binary.
use std::{env, fs, path::PathBuf};
fn main() {
    println!("cargo:rerun-if-changed=step.rs");
    let step = fs::read_to_string("step.rs").unwrap();
    assert_eq!(step.matches("let mutant = 0u64;").count(), 1);
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("fault.rs"),
        step.replace("let mutant = 0u64;", "let mutant = 1u64;"),
    )
    .unwrap();
    let path = "../../../../examples/raft.rs";
    println!("cargo:rerun-if-changed={path}");
    let src = fs::read_to_string(path).expect("read examples/raft.rs");
    let (model, _) = src
        .split_once("\nfn main()")
        .expect("find Raft CLI boundary");
    assert!(model.contains("fn properties()"));
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("raft_model.rs"),
        model,
    )
    .unwrap();
}
