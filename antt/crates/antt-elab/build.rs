// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stamps this crate with a hash of the sources that decide what it elaborates, for the artifact
//! cache (`antt_elab::artifact::kernel_build`; docs/packaging.md §4.3a): this crate and every
//! crate of antt's that it depends on (by the manifests), each one's `src/`, `prelude/`,
//! `build.rs` and `Cargo.toml`; the workspace's `Cargo.toml` and `Cargo.lock`, if they lie
//! beside `crates/` (of a manifest, only [`what_cargo_reads`]); the compiler's `rustc -vV`; and what cargo tells a build
//! script of this build's profile, target, flags, cfgs and features (and, when the script runs
//! under them, any `CARGO_PROFILE_*` variables).
//!
//! The stamp says what was on disk when cargo last ran this script, which cargo decides by
//! modification times, as it decides separately for each crate whether to compile it again.
//! `kernel_build` therefore joins it with the linker's build id of the running
//! executable, so that a binary linked from other code never shares a stamp with its predecessor.
//!
//! It uses antt-bytes' SHA-256 by path (that file must stay free of `crate::` paths),
//! so that this script adds no dependency.

// (clippy checks method-name conventions only on items that are not public API: in antt-bytes
// `Digest::to_hex(&self)` is public, here the module is private)
#[path = "../antt-bytes/src/hash.rs"]
#[allow(dead_code, clippy::wrong_self_convention)]
mod hash;

use std::path::{Path, PathBuf};

/// `hash.rs` offers whole blocks to a function of this name first. In antt-bytes it is antt-appendvec's code for the CPU's
/// SHA instructions. A build script cannot use that crate's dependencies, so here it always says no, and `hash.rs` uses
/// its portable code.
fn sha256_by_the_cpu(_: &mut [u32; 8], _: &[[u8; 64]]) -> bool {
    false
}

/// Every file under `dir`, in the order of their paths (each directory's entries sorted).
fn files_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("build stamp: cannot list {}: {e}", dir.display()))
        .map(|e| {
            e.unwrap_or_else(|e| panic!("build stamp: cannot list {}: {e}", dir.display()))
                .path()
        })
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            files_under(&p, out);
        } else {
            out.push(p);
        }
    }
}

/// The crate in `dir` and all that it depends on by path, each with its folder, by a scan of each Cargo.toml but its `[dev-dependencies]` and
/// those of the build that rechecks.
fn members_from(dir: PathBuf, out: &mut Vec<(String, PathBuf)>) {
    if out.iter().any(|it| it.1 == dir) {
        return;
    }
    let at = dir.join("Cargo.toml");
    let manifest = std::fs::read_to_string(&at)
        .unwrap_or_else(|e| panic!("build stamp: cannot read the manifest at {}: {e}: a sandboxed build must list it among this script's inputs", at.display()));
    let quoted =
        |line: &str, key: &str| Some(line.split_once(key)?.1.split('"').next()?.to_string());
    let name = (manifest.lines()).find_map(|line| quoted(line.strip_prefix("name")?, " = \""));
    out.push((name.expect("a package has a name"), dir.clone()));
    let mut counts = false;
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or(line).trim();
        if line.starts_with('[') {
            counts = line.contains("dependencies")
                && !line.contains("dev-dependencies")
                && !line.contains("antt_recheck");
        }
        if let Some(path) = quoted(line, "path = \"").filter(|_| counts) {
            // (by its parts: a sandbox's links lead out of the workspace)
            let mut to = dir.clone();
            for part in path.split('/') {
                match part {
                    ".." => _ = to.pop(),
                    _ => to.push(part),
                }
            }
            members_from(to, out);
        }
    }
}

/// A manifest without its comment lines, blank lines and `[package.metadata.*]` tables, which cargo does not read.
fn what_cargo_reads(manifest: &str) -> String {
    let mut metadata = false;
    let counts = |line: &&str| {
        if line.starts_with('[') {
            let table = line.trim_start_matches('[');
            metadata = table.starts_with("package.metadata.");
        }
        !(metadata || line.is_empty() || line.starts_with('#'))
    };
    Vec::from_iter(manifest.lines().map(str::trim).filter(counts)).join("\n")
}
