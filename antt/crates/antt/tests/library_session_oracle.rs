// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library-session oracle: checking the library under lib/ in ONE session
//! (`session::check_library`: every module elaborated once, dependencies first — what the
//! library gate, the port gate and `antt check DIR` do) gives every module exactly the report that
//! checking its file on its own gives (`session::check_path`, what `antt report FILE` and the
//! language server do): the same declarations, the same verdicts, the same messages word for
//! word. The one-session path exists to spare the gates re-elaborating shared imports per file;
//! this test is what makes "the verdicts are the per-file ones" a checked statement rather than
//! a design claim, over lib/, every port tree under port/ and the fixture library `axioms` (docs/tooling.md "Checking a
//! library"; the in-memory cases — diamonds, a stopped module, a cycle, same-named siblings — are
//! antt-elab's tests::modules).
//!
//! A file checked on its own elaborates everything it imports again, so the per-file half is
//! nearly all of the cost. No file's check depends on another's: up to [`ALONE_AT_A_TIME`] threads
//! take them off one list over all the trees, while each tree's libraries are checked on a thread
//! per tree.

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
        } else if p.extension().and_then(|e| e.to_str()) == Some("antt") {
            out.push(p);
        }
    }
}

/// Per declaration: name, status, the axioms that it rests on, rendered errors; then the stop, rendered.
fn verdicts(
    src: &str,
    decls: &[antt_elab::session::DeclReport],
    stopped: Option<&antt_elab::elab::error::ElabError>,
) -> Vec<String> {
    let mut out: Vec<String> = decls
        .iter()
        .map(|d| {
            let errs: Vec<String> = d.errors.iter().map(|e| e.render(src)).collect();
            format!(
                "{} {:?} on axioms {:?} [{}]",
                d.name,
                d.status,
                d.depends_on_axioms,
                errs.join(" | ")
            )
        })
        .collect();
    if let Some(e) = stopped {
        out.push(format!("STOPPED {}", e.render(src)));
    }
    out
}

/// At most how many files are checked on their own at one time (fewer where the machine has fewer
/// processors). Each check holds a session with everything the file imports, so this bounds the
/// per-file half's memory as well as its threads.
const ALONE_AT_A_TIME: usize = 8;

/// The libraries of the project at `root` whose sources lie under `root` (a library the file lists
/// from another tree — a dependency, by relative path — is compared under its own tree), each
/// with its `.antt` files.
fn own_libraries(root: &Path, project: &antt_elab::project::Project) -> Vec<(usize, Vec<PathBuf>)> {
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    (0..project.libraries.len())
        .filter(|&lib| {
            canon(project.libraries[lib].src().expect("a library of files"))
                .starts_with(canon(root))
        })
        .map(|lib| {
            let mut files = Vec::new();
            walk(
                project.libraries[lib].src().expect("a library of files"),
                &mut files,
            );
            (lib, files)
        })
        .collect()
}

fn options(stack: antt_terms::StackBudget) -> antt_elab::session::CheckOptions {
    antt_elab::session::CheckOptions::on(stack)
}

/// The per-file half: each of `files` checked on its own, up to [`ALONE_AT_A_TIME`] at a time,
/// every worker on a thread with the kernel's large stack. Per file, its report.
fn each_alone(files: Vec<PathBuf>) -> antt_text::hashed::TextMap<PathBuf, Vec<String>> {
    let files = std::sync::Arc::new(files);
    let next = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let processors = std::thread::available_parallelism().map_or(1, usize::from);
    let workers: Vec<_> = (0..ALONE_AT_A_TIME.min(processors).min(files.len()))
        .map(|_| {
            let (files, next) = (files.clone(), next.clone());
            std::thread::spawn(move || {
                antt_terms::with_large_stack(move |stack| {
                    let mut done = Vec::new();
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(p) = files.get(i) else {
                            return done;
                        };
                        let src = std::fs::read_to_string(p).expect("read");
                        let alone = antt_elab::session::check_path(p, &src, options(stack));
                        let alone = internal::none_in(p, alone);
                        let report = verdicts(&src, &alone.decls, alone.stopped.as_ref());
                        done.push((p.clone(), report));
                    }
                })
            })
        })
        .collect();
    workers
        .into_iter()
        .flat_map(|w| {
            w.join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        })
        .collect()
}

/// Per file that is a module: its report in its library's one session (`None`: not held there).
type InSession = Vec<(PathBuf, Option<Vec<String>>)>;

