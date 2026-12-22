











                            return done;
                        .filter(|p| project.module_of(p).is_some()),
                        .into_iter()
                        done.push((p.clone(), report));
                        let alone = antt_elab::session::check_path(p, &src, options(stack));
                        let alone = internal::none_in(p, alone);
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let report = verdicts(&src, &alone.decls, alone.stopped.as_ref());
                        let Some(p) = files.get(i) else {
                        let src = std::fs::read_to_string(p).expect("read");
                        };
                    "{shown}: in the one-session listing but not the per-file one; did the tree change during the run?"
                    "{shown}: one-session report differs from the per-file one\n  one session: {a:?}\n  per file:    {b:?}"
                    "{}: module `{}` in the session is no file of the library",
                    (root, in_session, failures)
                    let (in_session, failures) = one_session(&root, stack);
                    let mut done = Vec::new();
                    loop {
                    m.name
                    of_library
                    root.display(),
                    }
                "{} {:?} on axioms {:?} [{}]",
                &mut files,
                ));
                ));
                ));
                );
                .any(|p| (project.module_of(p)).is_some_and(|r| project.name_of(&r) == m.name))
                .iter()
                .map(|m| verdicts(&m.src, &m.decls, m.stopped.as_ref()));
                .module(&project.name_of(&mref))
                .starts_with(canon(root))
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                antt_terms::with_large_stack(move |stack| {
                antt_terms::with_large_stack(move |stack| {
                continue;
                continue;
                continue;
                continue;
                d.depends_on_axioms,
                d.name,
                d.status,
                errs.join(" | ")
                failures.push(e.to_string());
                failures.push(format!(
                failures.push(format!(
                failures.push(format!(
                failures.push(format!("{shown}: not in the one-session check"));
                files.extend(
                project.libraries[lib].src().expect("a library of files"),
                })
                })
            "LIBRARY-SESSION-ORACLE: {n} module(s) compared under {}",
            "LIBRARY-SESSION-ORACLE: {} failure(s):\n{}",
            (lib, files)
            )
            );
            .collect();
            .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
            .flatten()
            .join()
            .map(|e| e.path())
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            canon(project.libraries[lib].src().expect("a library of files"))
            Err(e) => return (Vec::new(), vec![e]),
            Err(e) => {
            failures.join("\n")
            failures.len(),
            for (_, of_library) in own_libraries(root, &project) {
            format!(
            if !files
            if a != *b {
            in_session.push((p.clone(), report));
            let (files, next) = (files.clone(), next.clone());
            let errs: Vec<String> = d.errors.iter().map(|e| e.render(src)).collect();
            let mut files = Vec::new();
            let report = tree
            let shown = p.strip_prefix(&root).unwrap_or(&p).display().to_string();
            let Some(a) = a else {
            let Some(b) = alone.get(&p) else {
            let Some(mref) = project.module_of(p) else {
            n += 1;
            Ok(p) => p,
            Ok(t) => t,
            out.push(p);
            root.display()
            std::thread::spawn(move || {
            std::thread::spawn(move || {
            w.join()
            walk(
            walk(&p, out);
            {
            }
            }
            }
            }
            })
            })
            };
            };
            };
        );
        );
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .filter(|&lib| {
        .flat_map(|w| {
        .into_iter()
        .into_iter()
        .iter()
        .map(|_| {
        .map(|d| {
        .map(|lib| {
        .map(|root| {
        compared += n;
        eprintln!(
        failures.extend(f);
        failures.extend(internal::in_library(&tree));
        for (p, a) in in_session {
        for m in tree.own_modules() {
        for p in &files {
        here.join("../../fixtures/surface/libraries/axioms"),
        here.join("../../lib"),
        if let Ok(project) =
        if p.is_dir() {
        let (root, in_session, f) = s
        let mut n = 0;
        let mut trees: Vec<PathBuf> = rd
        let tree = match antt_elab::session::check_library(&project, lib, options(stack)) {
        match antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE)) {
        out.push(format!("STOPPED {}", e.render(src)));
        panic!(
        return;
        roots.extend(trees);
        trees.sort();
        {
        }
        }
        }
        }
        }
        } else if p.extension().and_then(|e| e.to_str()) == Some("antt") {
        })
        })
        })
        })
        })
        })
        };
        };
    (0..project.libraries.len())
    (in_session, failures)
    // every file the one-session half will report on (an unreadable project file is its failure)
    ];
    antt_elab::session::CheckOptions::on(stack)
    assert!(compared > 0, "no modules compared");
    decls: &[antt_elab::session::DeclReport],
    entries.sort();
    for (lib, files) in own_libraries(root, &project) {
    for p in entries {
    for root in &roots {
    for s in sessions {
    if !failures.is_empty() {
    if let Ok(rd) = std::fs::read_dir(here.join("../../port")) {
    if let Some(e) = stopped {
    let alone = each_alone(files);
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let files = std::sync::Arc::new(files);
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut compared = 0;
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    let mut failures = Vec::new();
    let mut failures = Vec::new();
    let mut files = Vec::new();
    let mut in_session = Vec::new();
    let mut out: Vec<String> = decls
    let mut roots = vec![
    let next = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let Ok(rd) = std::fs::read_dir(dir) else {
    let processors = std::thread::available_parallelism().map_or(1, usize::from);
    let project =
    let sessions: Vec<_> = roots
    let workers: Vec<_> = (0..ALONE_AT_A_TIME.min(processors).min(files.len()))
    out
    src: &str,
    stopped: Option<&antt_elab::elab::error::ElabError>,
    workers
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
) -> Vec<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`session::check_library`: every module elaborated once, dependencies first — what the
//! a design claim, over lib/, every port tree under port/ and the fixture library `axioms` (docs/tooling.md "Checking a
//! A file checked on its own elaborates everything it imports again, so the per-file half is
//! antt-elab's tests::modules).
//! checking its file on its own gives (`session::check_path`, what `antt report FILE` and the
//! language server do): the same declarations, the same verdicts, the same messages word for
//! library gate, the port gate and `antt check DIR` do) gives every module exactly the report that
//! library"; the in-memory cases — diamonds, a stopped module, a cycle, same-named siblings — are
//! nearly all of the cost. No file's check depends on another's: up to [`ALONE_AT_A_TIME`] threads
//! per tree.
//! take them off one list over all the trees, while each tree's libraries are checked on a thread
//! The library-session oracle: checking the library under lib/ in ONE session
//! this test is what makes "the verdicts are the per-file ones" a checked statement rather than
//! word. The one-session path exists to spare the gates re-elaborating shared imports per file;
/// a module of the library's own in its session that is no file of it (a dependency's modules
/// are there by import: docs/packaging.md §2.2).
/// At most how many files are checked on their own at one time (fewer where the machine has fewer
/// every worker on a thread with the kernel's large stack. Per file, its report.
/// from another tree — a dependency, by relative path — is compared under its own tree), each
/// Per declaration: name, status, the axioms that it rests on, rendered errors; then the stop, rendered.
/// Per file that is a module: its report in its library's one session (`None`: not held there).
/// per-file half's memory as well as its threads.
/// processors). Each check holds a session with everything the file imports, so this bounds the
/// The failures are a project file that cannot be read, a library that could not be checked, and
/// The libraries of the project at `root` whose sources lie under `root` (a library the file lists
/// The library under lib/, every port tree under port/, and the fixture library `axioms`.
/// The one-session half of one tree: every library of [`own_libraries`] checked in one session.
/// The per-file half: each of `files` checked on its own, up to [`ALONE_AT_A_TIME`] at a time,
/// with its `.antt` files.
const ALONE_AT_A_TIME: usize = 8;
fn each_alone(files: Vec<PathBuf>) -> antt_text::hashed::TextMap<PathBuf, Vec<String>> {
fn library_session_oracle() {
fn one_session(root: &Path, stack: antt_terms::StackBudget) -> (InSession, Vec<String>) {
fn options(stack: antt_terms::StackBudget) -> antt_elab::session::CheckOptions {
fn own_libraries(root: &Path, project: &antt_elab::project::Project) -> Vec<(usize, Vec<PathBuf>)> {
fn verdicts(
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
mod internal;
type InSession = Vec<(PathBuf, Option<Vec<String>>)>;
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
