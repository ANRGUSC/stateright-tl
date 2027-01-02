// Keep the source model verbatim, including its private properties. Leave the
// standalone example CLI (and its dev-only dependencies) out of this binary.
use std::{env, fs, path::PathBuf};
fn main() {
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
