//! Makes the three published harnesses includable, without copying them.
//! The only edits are dropping `//!` lines and making one `#[path]` absolute.
use std::{env, fs, path::Path};

fn main() {
    let here = env::var("CARGO_MANIFEST_DIR").unwrap();
    let root = Path::new(&here).join("../../../..").canonicalize().unwrap();
    let demo = root.join("integration/adaptive-smt");
    let context = root.join("integration/malachite/context.rs");
    for (name, file) in [
        ("engine", "engine/main.rs"),
        ("native", "extraction/native.rs"),
        ("tally", "examples/malachite/tally.rs"),
    ] {
        let source = demo.join(file);
        println!("cargo:rerun-if-changed={}", source.display());
        let text: String = fs::read_to_string(source)
            .unwrap()
            .lines()
            .filter(|line| !line.starts_with("//!"))
            .map(|line| line.replace("../../../malachite/context.rs", context.to_str().unwrap()))
            .map(|line| line + "\n")
            .collect();
        fs::write(
            Path::new(&env::var("OUT_DIR").unwrap()).join(format!("{name}.rs")),
            text,
        )
        .unwrap();
    }
    let methods = root.join("target/adaptive/upstream/methods.rs");
    println!("cargo:rerun-if-changed={}", methods.display());
    println!("cargo:rustc-env=EXTRACTED_METHODS={}", methods.display());
}
