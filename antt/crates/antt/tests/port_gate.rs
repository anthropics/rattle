





                                "library `{}`'s sources lie under two port trees at once ({})",
                                "{shown}: `{}` {} — {}",
                                d.errors.iter().map(|e| e.render(&m.src)).collect();
                                d.name,
                                d.status.name(),
                                errs.join("; ")
                                lib.name,
                                src.display()
                                || passes_on.starts_with("pub from ")
                                || passes_on.starts_with("pub use ")
                            "library `{}` is declared differently by {} (src {}, deps {:?}) and {} (src {}, deps {:?}) — one library, one declaration",
                            ));
                            ));
                            continue;
                            d.deps,
                            d.file.display(),
                            d.src.display(),
                            deps
                            deps,
                            failures.push(format!(
                            failures.push(format!(
                            failures.push(format!("{shown}: declares nothing"));
                            failures.push(format!("{shown}: stopped: {}", e.render(&m.src)));
                            file: project.file.clone(),
                            home: at_home.then(|| (project.clone(), k)),
                            l.strip_prefix("pub ").unwrap_or(l).starts_with("mod ")
                            let errs: Vec<String> =
                            let passes_on = l.strip_prefix("unfoldable ").unwrap_or(l);
                            lib.name,
                            lines.peek().is_some() && lines.all(is_mod_line);
                            project.file.display(),
                            src,
                            src.display(),
                            |p| p.strip_prefix(&port).unwrap_or(p).display().to_string(),
                            || m.name.clone(),
                        "{}: holds .antt modules but no {} — not gated",
                        ));
                        );
                        // (a long `use` group goes on over lines that begin with a space or with its closer)
                        // (a module may be there for the tree alone: comments aside, `mod` lines, and `pub use` lines that pass its children's names on)
                        antt_elab::project::PROJECT_FILE
                        d.home = Some((project.clone(), k));
                        Decl {
                        Err(e) => return (vec![format!("{}: {e}", project.file.display())], 0),
                        failures.push(format!(
                        failures.push(format!("{shown}: {why} (docs/packaging.md §2.2)"));
                        for d in m.decls.iter().filter(|d| d.status != Status::Admitted) {
                        if d.home.is_some() {
                        if let Some(e) = &m.stopped {
                        if m.decls.is_empty() && !names_its_children_alone {
                        let begins = |l: &&str| !l.starts_with("--") && !l.starts_with([' ', '}']);
                        let is_mod_line = |l: &str| {
                        let lines = below_the_license(&m.src).lines();
                        let mut lines = lines.filter(begins).peekable();
                        let names_its_children_alone =
                        let shown = m.path.as_ref().map_or_else(
                        let shown = p.strip_prefix(&port).unwrap_or(p).display().to_string();
                        lib.name.clone(),
                        Ok(c) => c,
                        p.display(),
                        seen += 1;
                        }
                        }
                        }
                        }
                        },
                        };
                    "{shown}: unexpected file under a port tree's source root"
                    "{}: library `{}`'s source root {} does not exist",
                    (failures, seen)
                    ));
                    );
                    .any(|f| f.extension().and_then(|e| e.to_str()) == Some("antt"))
                    .iter()
                    // (an admitted declaration can still carry an `internal:` note)
                    // a dependency's modules are its own job's to report (its dependents here
                    // fail at the import if it failed)
                    continue;
                    declared.insert(
                    failures.extend(internal::in_modules(checked.own_modules()));
                    failures.push(e);
                    failures.push(format!(
                    for (p, why) in &checked.unusable {
                    for m in checked.own_modules() {
                    if d.src != src || d.deps != deps {
                    let checked = match antt_elab::session::check_library(&project, lib, opts) {
                    let mut failures: Vec<String> = Vec::new();
                    let mut seen = 0usize;
                    let opts = antt_elab::session::CheckOptions::on(stack);
                    lib.name,
                    lib.src().expect("a library of files").display()
                    tree.display(),
                    }
                    }
                    }
                    } else if at_home {
                    };
                "{}: lists library `{name}` at {}, under no port tree that declares it as its own — it would go ungated",
                "{}: no module under its own libraries' source roots — a port tree is not committed empty",
                ));
                ));
                .collect();
                .deps
                .iter()
                .map(|&d| project.libraries[d].name.clone())
                // a directory of modules without a project file would be skipped silently
                antt_terms::with_large_stack(move |stack| {
                d.file.display(),
                d.src.display()
                Err(e) => {
                failures.push(format!(
                failures.push(format!(
                if files
                let mut files = Vec::new();
                None => {
                Ok(p) => p,
                Some(d) => {
                tree.display()
                trees.push(p);
                walk(&p, &mut files);
                walk(lib.src().expect("a library of files"), &mut files);
                {
                }
                }
                }
                }
                })
            "no modules under any port tree of {} (by each tree's antt-project.json) — the gate refuses to pass vacuously",
            "PORT-GATE: {} failure(s):\n{}",
            "run this gate with debug assertions on, as plain `cargo test` does: without them the kernel does not check again what it derives for a data declaration"
            )),
            ));
            .any(|p| p.extension().and_then(|e| e.to_str()) == Some("antt"))
            .iter()
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            // a library whose sources lie under another tree is walked and checked there
            deps.sort(); // declaration order means nothing
            failures.join("\n")
            failures.len(),
            failures.push(format!(
            if !lib.src().expect("a library of files").is_dir() {
            if at_home {
            if p.extension().and_then(|e| e.to_str()) != Some("antt") && !p.ends_with("LICENSE") {
            if p.join(antt_elab::project::PROJECT_FILE).exists() {
            let at_home = src.starts_with(canon(tree));
            let mut deps: Vec<String> = lib
            let p = e.path();
            let port = port.clone();
            let shown = p.strip_prefix(&port).unwrap_or(p).display().to_string();
            let src = canon(lib.src().expect("a library of files"));
            match antt_elab::project::Project::read(&tree.join(antt_elab::project::PROJECT_FILE)) {
            match declared.get_mut(&lib.name) {
            None => failures.push(format!(
            None if d.src == lib_src && d.deps.is_empty() => {}
            out.push(p);
            port.display()
            Some(job) => jobs.push(job),
            std::thread::spawn(move || {
            walk(&p, out);
            }
            }
            }
            }
            }
            } else if p.is_dir() {
            })
            };
        "PORT-GATE: {seen} module(s) in {} tree(s) under {}",
        ));
        );
        );
        .collect();
        .into_iter()
        .map(|(project, lib)| {
        // file is malformed, or that has no module under any root, fails loudly)
        // the libraries' source roots as the project file declares them (a tree whose project
        // what lies under a source root that is neither a module nor a license
        /// (project, index) of the tree holding its sources, once seen
        deps: Vec<String>,
        failures.extend(f);
        failures.push(format!(
        false => text,
        file: PathBuf,
        for (k, lib) in project.libraries.iter().enumerate() {
        for e in rd.flatten() {
        for p in &files {
        home: Option<(antt_elab::project::Project, usize)>,
        if !files
        if p.is_dir() {
        let (f, n) = w
        let mut files = Vec::new();
        let project =
        match d.home {
        panic!(
        panic!(
        port.display()
        return;
        seen += n;
        src: PathBuf,
        trees.len(),
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        {
        }
        }
        }
        }
        }
        }
        } else {
        })
    );
    // (This gate is also what checks again all that the kernel derives for a library's data declarations, which only a kernel with
    // antt's own library lib/ is a home outside port/: a port tree may depend on it (it is gated
    // by fixture_gate's library_gate, not here), so listing it adds no job and is not "ungated"
    // debug assertions does.)
    // declare it identically — same source root, same dependencies — and adds no job for it
    // declared dependency elaborates what it imports of it inside its own session), so the
    // each library in ONE session — every module elaborated once, dependencies first, exactly
    // gate's wall time is its largest library's
    // job per library NAME, run from the project file of the tree that HOLDS its sources; a
    // project file that lists another tree's library (a dependency, by relative path) must
    // side by side, each on its own kernel thread: the sessions share nothing (a library with a
    // the libraries to check: (project, library index), after the per-tree sanity checks. One
    // the verdicts `antt check` gives file by file (session::check_library) — and the libraries
    entries.sort();
    eprintln!(
    for (name, d) in declared {
    for p in entries {
    for tree in &trees {
    for w in workers {
    if !antt_terms::DEBUG_ASSERTIONS {
    if !failures.is_empty() {
    if let Ok(rd) = std::fs::read_dir(&port) {
    if seen == 0 {
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let lib_src = canon(&port.join("../lib/src"));
    let mut declared: std::collections::BTreeMap<String, Decl> = Default::default();
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    let mut failures = Vec::new();
    let mut jobs: Vec<(antt_elab::project::Project, usize)> = Vec::new();
    let mut seen = 0;
    let mut trees: Vec<PathBuf> = Vec::new();
    let Ok(rd) = std::fs::read_dir(dir) else {
    let port = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../port");
    let workers: Vec<_> = jobs
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
    struct Decl {
    trees.sort();
    use antt_elab::session::Status;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a library at a time in one session (`session::check_library`: every module elaborated once,
//! and be admitted IN FULL, and declare something unless it holds `mod` lines, and `pub use` lines that pass names on, alone — the same contract as lib/'s library gate. What a port could not get admitted is left
//! committed, no known-failures list), so this gate has no counts and no exceptions. A tree whose
//! dependencies first — the verdicts `antt check` gives file by file), and every module must load
//! library depends on another tree's (port/seplogic on port/collections, docs/packaging.md §2.2) mounts
//! out before committing and recorded outside the tree (only expected behavior is
//! report, not the dependent's, and antt's own lib/ (gated by the library gate) may be mounted
//! that tree in its own project file: each library NAME is checked once, a dependency's modules elaborated inside a dependent's session are that dependency's own job to
//! The port gate: every library tree under port/*/ (port/collections, the cubical
//! translation's port/cubical, and any other tree with an antt-project.json there) is checked
//! without being checked here.
/// `text` without the license lines at its top.
fn below_the_license(text: &str) -> &str {
fn port_gate() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
mod internal;
use std::path::{Path, PathBuf};
}
}
}
