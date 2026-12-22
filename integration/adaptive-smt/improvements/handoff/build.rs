//! The existing models are included, not copied. `include!` rejects inner doc
//! comments, so drop those of engine/main.rs.
use std::{env, fs, path::Path};
fn main() {
    let src = Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join("../../engine/main.rs");
    let text = fs::read_to_string(&src).unwrap();
    let body: Vec<_> = text.lines().filter(|l| !l.starts_with("//!")).collect();
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("engine.rs");
    fs::write(out, body.join("\n")).unwrap();
    println!("cargo:rerun-if-changed={}", src.display());
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=EXTRACTED_METHODS");
}
