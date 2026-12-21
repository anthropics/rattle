// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The port gate: every library tree under port/*/ (port/collections, the cubical
//! translation's port/cubical, and any other tree with an antt-project.json there) is checked
//! a library at a time in one session (`session::check_library`: every module elaborated once,
//! dependencies first — the verdicts `antt check` gives file by file), and every module must load
//! and be admitted IN FULL, and declare something unless it holds `mod` lines, and `pub use` lines that pass names on, alone — the same contract as lib/'s library gate. What a port could not get admitted is left
//! out before committing and recorded outside the tree (only expected behavior is
//! committed, no known-failures list), so this gate has no counts and no exceptions. A tree whose
//! library depends on another tree's (port/seplogic on port/collections, docs/packaging.md §2.2) mounts
//! that tree in its own project file: each library NAME is checked once, a dependency's modules elaborated inside a dependent's session are that dependency's own job to
//! report, not the dependent's, and antt's own lib/ (gated by the library gate) may be mounted
//! without being checked here.

use std::path::{Path, PathBuf};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else {
            out.push(p);
        }
    }
}

/// `text` without the license lines at its top.
fn below_the_license(text: &str) -> &str {
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        false => text,
    }
}

#[test]
fn port_gate() {
    use antt_elab::session::Status;
    // (This gate is also what checks again all that the kernel derives for a library's data declarations, which only a kernel with
    // debug assertions does.)
    if !antt_terms::DEBUG_ASSERTIONS {
        panic!(
            "run this gate with debug assertions on, as plain `cargo test` does: without them the kernel does not check again what it derives for a data declaration"
        );
    }
    let port = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../port");
    let mut trees: Vec<PathBuf> = Vec::new();
    let mut failures = Vec::new();
    if let Ok(rd) = std::fs::read_dir(&port) {
        for e in rd.flatten() {
            let p = e.path();
            if p.join(antt_elab::project::PROJECT_FILE).exists() {
                trees.push(p);
            } else if p.is_dir() {
                // a directory of modules without a project file would be skipped silently
                let mut files = Vec::new();
                walk(&p, &mut files);
                if files
                    .iter()
                    .any(|f| f.extension().and_then(|e| e.to_str()) == Some("antt"))
                {
                    failures.push(format!(
                        "{}: holds .antt modules but no {} — not gated",
                        p.display(),
                        antt_elab::project::PROJECT_FILE
                    ));
                }
            }
        }
    }
    trees.sort();
    // the libraries to check: (project, library index), after the per-tree sanity checks. One
    // job per library NAME, run from the project file of the tree that HOLDS its sources; a
    // project file that lists another tree's library (a dependency, by relative path) must
    // declare it identically — same source root, same dependencies — and adds no job for it
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    struct Decl {
        src: PathBuf,
        deps: Vec<String>,
        file: PathBuf,
        /// (project, index) of the tree holding its sources, once seen
        home: Option<(antt_elab::project::Project, usize)>,
    }
    let mut declared: std::collections::BTreeMap<String, Decl> = Default::default();
    for tree in &trees {
        // the libraries' source roots as the project file declares them (a tree whose project
        // file is malformed, or that has no module under any root, fails loudly)
        let project =
            match antt_elab::project::Project::read(&tree.join(antt_elab::project::PROJECT_FILE)) {
                Ok(p) => p,
                Err(e) => {
                    failures.push(e);
                    continue;
                }
            };
        let mut files = Vec::new();
        for (k, lib) in project.libraries.iter().enumerate() {
            if !lib.src().expect("a library of files").is_dir() {
                failures.push(format!(
                    "{}: library `{}`'s source root {} does not exist",
                    tree.display(),
                    lib.name,
                    lib.src().expect("a library of files").display()
                ));
            }
            let src = canon(lib.src().expect("a library of files"));
            let at_home = src.starts_with(canon(tree));
            // a library whose sources lie under another tree is walked and checked there
            if at_home {
                walk(lib.src().expect("a library of files"), &mut files);
            }
            let mut deps: Vec<String> = lib
                .deps
                .iter()
                .map(|&d| project.libraries[d].name.clone())
                .collect();
            deps.sort(); // declaration order means nothing
            match declared.get_mut(&lib.name) {
                Some(d) => {
                    if d.src != src || d.deps != deps {
                        failures.push(format!(
                            "library `{}` is declared differently by {} (src {}, deps {:?}) and {} (src {}, deps {:?}) — one library, one declaration",
                            lib.name,
                            d.file.display(),
                            d.src.display(),
                            d.deps,
                            project.file.display(),
                            src.display(),
                            deps
                        ));
                    } else if at_home {
                        if d.home.is_some() {
                            failures.push(format!(
                                "library `{}`'s sources lie under two port trees at once ({})",
                                lib.name,
                                src.display()
                            ));
                        }
