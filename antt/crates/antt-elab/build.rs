







                    ".." => _ = to.pop(),
                    _ => to.push(part),
                "build stamp: the workspace crate {m} has no {part}/ at {}: a sandboxed build must list it among this script's inputs",
                "PROFILE" | "OPT_LEVEL" | "DEBUG" | "TARGET" | "CARGO_ENCODED_RUSTFLAGS"
                && !line.contains("antt_recheck");
                && !line.contains("dev-dependencies")
                .any(|p| k.starts_with(p));
                .iter()
                .path()
                dir.display()
                dir.join(part).is_dir() || (part == "prelude" && m != "antt-elab"),
                files.push(dir.join(part));
                files_under(&dir.join(part), &mut files);
                k.as_str(),
                match part {
                watched.push(dir.join(part));
                watched.push(dir.join(part));
                }
            ) || ["CARGO_FEATURE_", "CARGO_CFG_", "CARGO_PROFILE_"]
            );
            .all(|it| members.iter().any(|m| m.0 == *it)),
            .iter()
            .unwrap_or_else(|e| panic!("build stamp: cannot read {}: {e}", f.display()));
            // (by its parts: a sandbox's links lead out of the workspace)
            assert!(
            counts = line.contains("dependencies")
            e.unwrap_or_else(|e| panic!("build stamp: cannot list {}: {e}", dir.display()))
            false => h.bytes(&bytes),
            files.push(root.join(part));
            files_under(&p, out);
            for part in path.split('/') {
            if dir.join(part).is_dir() {
            if dir.join(part).is_file() {
            let k = k.to_str()?.to_string();
            let mut to = dir.clone();
            let table = line.trim_start_matches('[');
            let wanted = matches!(
            members_from(to, out);
            metadata = table.starts_with("package.metadata.");
            out.push(p);
            true => h.str(&what_cargo_reads(&String::from_utf8_lossy(&bytes))),
            wanted.then(|| (k, v.as_encoded_bytes().to_vec()))
            watched.push(root.join(part));
            }
            }
            }
        !(metadata || line.is_empty() || line.starts_with('#'))
        "build stamp: antt-judge or antt-terms is not among antt-elab's workspace dependencies: {members:?}"
        "build stamp: {rustc:?} -vV failed"
        "cargo:rustc-env=ANTT_SOURCE_STAMP_CRATES={}",
        .arg("-vV")
        .collect();
        .collect();
        .filter_map(|(k, v)| {
        .map(|e| {
        .output()
        .unwrap_or_else(|e| panic!("build stamp: cannot list {}: {e}", dir.display()))
        .unwrap_or_else(|e| panic!("build stamp: cannot read the manifest at {}: {e}: a sandboxed build must list it among this script's inputs", at.display()));
        .unwrap_or_else(|e| panic!("build stamp: cannot run {rustc:?} -vV: {e}"));
        // (a sandboxed build shows this script only the files declared as its inputs)
        ["antt-judge", "antt-terms"]
        for part in ["build.rs", "Cargo.toml"] {
        for part in ["src", "prelude"] {
        for part in ["src", "prelude"] {
        h.bytes(v);
        h.str(&rel.to_string_lossy());
        h.str(k);
        if let Some(path) = quoted(line, "path = \"").filter(|_| counts) {
        if line.starts_with('[') {
        if line.starts_with('[') {
        if p.is_dir() {
        if root.join(part).is_file() {
        let bytes = std::fs::read(f)
        let line = line.split('#').next().unwrap_or(line).trim();
        let rel = f.strip_prefix(&root).expect("under the workspace root");
        match rel.ends_with("Cargo.toml") {
        println!("cargo:rerun-if-changed={}", w.display());
        return;
        Vec::from_iter(members.iter().map(|m| &*m.0)).join(",")
        version.status.success(),
        |line: &str, key: &str| Some(line.split_once(key)?.1.split('"').next()?.to_string());
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
        };
    );
    );
    );
    // (in a larger workspace these two lie at its root, not here)
    // (terms are what this crate elaborates INTO: were it not found, the manifests' form
    // flags, the cfgs, this package's features, and any profile override the environment holds
    // has changed under the search above)
    // the compiler
    // the sources: each file under its path relative to the workspace root
    // this build's settings, as far as cargo tells a build script: the profile, the target, the
    assert!(
    assert!(
    entries.sort();
    false
    for (k, v) in &settings {
    for (m, dir) in &members {
    for f in &files {
    for line in manifest.lines() {
    for p in entries {
    for part in ["Cargo.toml", "Cargo.lock"] {
    for w in &watched {
    h.bytes(&version.stdout);
    h.str("rustc -vV");
    if out.iter().any(|it| it.1 == dir) {
    let at = dir.join("Cargo.toml");
    let counts = |line: &&str| {
    let crates = here.parent().expect("crates/").to_path_buf();
    let here = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let manifest = std::fs::read_to_string(&at)
    let mut counts = false;
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
    let mut files = Vec::new();
    let mut h = hash::Sha256::new();
    let mut members = Vec::new();
    let mut metadata = false;
    let mut settings: Vec<(String, Vec<u8>)> = std::env::vars_os()
    let mut watched = Vec::new();
    let name = (manifest.lines()).find_map(|line| quoted(line.strip_prefix("name")?, " = \""));
    let quoted =
    let root = crates.parent().expect("the workspace root").to_path_buf();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = std::process::Command::new(&rustc)
    members.sort();
    members_from(here.clone(), &mut members);
    out.push((name.expect("a package has a name"), dir.clone()));
    println!(
    println!("cargo:rustc-env=ANTT_SOURCE_STAMP={}", h.finish().to_hex());
    settings.sort();
    Vec::from_iter(manifest.lines().map(str::trim).filter(counts)).join("\n")
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[allow(dead_code, clippy::wrong_self_convention)]
#[path = "../antt-bytes/src/hash.rs"]
// (clippy checks method-name conventions only on items that are not public API: in antt-bytes
// `Digest::to_hex(&self)` is public, here the module is private)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `build.rs` and `Cargo.toml`; the workspace's `Cargo.toml` and `Cargo.lock`, if they lie
//! `kernel_build` therefore joins it with the linker's build id of the running
//! beside `crates/` (of a manifest, only [`what_cargo_reads`]); the compiler's `rustc -vV`; and what cargo tells a build
//! cache (`antt_elab::artifact::kernel_build`; docs/packaging.md §4.3a): this crate and every
//! crate of antt's that it depends on (by the manifests), each one's `src/`, `prelude/`,
//! executable, so that a binary linked from other code never shares a stamp with its predecessor.
//! It uses antt-bytes' SHA-256 by path (that file must stay free of `crate::` paths),
//! modification times, as it decides separately for each crate whether to compile it again.
//! script of this build's profile, target, flags, cfgs and features (and, when the script runs
//! so that this script adds no dependency.
//! Stamps this crate with a hash of the sources that decide what it elaborates, for the artifact
//! The stamp says what was on disk when cargo last ran this script, which cargo decides by
//! under them, any `CARGO_PROFILE_*` variables).
/// `hash.rs` offers whole blocks to a function of this name first. In antt-bytes it is antt-appendvec's code for the CPU's
/// A manifest without its comment lines, blank lines and `[package.metadata.*]` tables, which cargo does not read.
/// Every file under `dir`, in the order of their paths (each directory's entries sorted).
/// its portable code.
/// SHA instructions. A build script cannot use that crate's dependencies, so here it always says no, and `hash.rs` uses
/// The crate in `dir` and all that it depends on by path, each with its folder, by a scan of each Cargo.toml but its `[dev-dependencies]` and
/// those of the build that rechecks.
fn files_under(dir: &Path, out: &mut Vec<PathBuf>) {
fn main() {
fn members_from(dir: PathBuf, out: &mut Vec<(String, PathBuf)>) {
fn sha256_by_the_cpu(_: &mut [u32; 8], _: &[[u8; 64]]) -> bool {
fn what_cargo_reads(manifest: &str) -> String {
mod hash;
use std::path::{Path, PathBuf};
}
}
}
}
}
