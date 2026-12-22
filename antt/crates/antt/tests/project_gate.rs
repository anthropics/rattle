









                                "{file}: `{}` is meant to be refused with [{kind}], by the file's header, and is {} — {}",
                                d.name,
                                d.status.name(),
                                errors()
                            ));
                            failures.push(format!(
                        "{file}: `{}` {} — {}",
                        d.name,
                        d.status.name(),
                        errors()
                        if d.status == Status::Admitted || first.as_deref() != Some(kind) {
                        let first = d.errors.first().map(|e| e.kind.name());
                        }
                    "{file}: its header names `{name}`, which it does not declare"
                    "{file}: rests on the axiom {}, which its project file does not accept",
                    )),
                    all.join("; ")
                    axiom.whole_name()
                    let all: Vec<String> = d.errors.iter().map(|e| e.render(&m.src)).collect();
                    None => failures.push(format!(
                    None if matches!(d.status, Status::Admitted | Status::Axiom) => {}
                    Some((kind, _)) => {
                    }
                "no project is at {entry}, which ELSEWHERE in this file leaves to {test}: take the entry out, or correct it"
                "no project that is checked here is at {entry}, which STEP_LIMITS in this file names: take the entry out, or correct it"
                "{shown}: none of its libraries has its sources in the project's own folder, so nothing of it is checked"
                && !m.decls.iter().any(|d| d.name == name)
                ));
                ));
                continue;
                continue;
                failures.push(e);
                failures.push(format!(
                failures.push(format!(
                failures.push(format!("{file}: stopped: {}", e.render(&m.src)));
                jobs.push((project.clone(), k, steps));
                let errors = || -> String {
                match meant.filter(|(_, name)| *name == d.name) {
                projects(&p, out);
                }
                };
            ));
            ));
            ));
            *entry == shown || (entry.ends_with('/') && shown.starts_with(entry))
            ..options
            .display()
            .join()
            .to_string();
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            continue;
            Err(e) => return (vec![format!("{}: {e}", shown(&project.file))], 0),
            Err(e) => {
            failures.push(format!(
            failures.push(format!(
            failures.push(format!(
            failures.push(format!("{}: {why} (docs/packaging.md §2.2)", shown(p)));
            for axiom in &m.not_accepted {
            for d in &m.decls {
            if !name.starts_with('.') && name != "target" && name != "node_modules" {
            if let Some((_, name)) = meant
            if let Some(e) = &m.stopped {
            if own(library.src().expect("a library of files")) {
            let file = (m.path.as_deref()).map_or_else(|| m.name.clone(), shown);
            let meant = meant_to_be_refused(&m.src);
            let root = root.clone();
            limited[k] = true;
            met[k] = true;
            natives: antt_terms::native::NativeSet::none_of(offered),
            None => CheckOptions::on(stack),
            Ok(checked) => checked,
            Ok(project) => project,
            out.push(p);
            seen += 1;
            Some(steps) => CheckOptions::under(Limits::on(stack).with_max_steps(steps)),
            std::thread::spawn(move || check(&root, &project, lib, steps))
            {
            }
            }
            }
            }
            }
            }
            }
        "crates/antt/tests/steps_bound_time",
        "crates/antt/tests/trees/grind",
        "docs/primer",
        "fixture_gate.rs",
        "fixture_gate.rs, library_gate",
        "fixture_gate.rs, native_library_gate",
        "fixture_gate.rs, native_text_library_gate",
        "fixtures/",
        "grind.rs, the_library_that_the_oracle_edits_is_admitted",
        "it wants the native numbers",
        "its texts are made for a step limit of their own",
        "lib",
        "lib/native",
        "lib/native-text",
        "many are meant to be refused, or take flags: each file is held to its own header; it finds them by program",
        "one declaration has a hole on purpose; the others are held to be admitted",
        "port/",
        "port_gate.rs",
        "primer.rs, the_project_the_primer_ships_is_the_copy_s_and_checks",
        "PROJECT-GATE: {} failure(s):\n{}",
        "PROJECT-GATE: {} project(s) under {}; checked here: {} ({seen} module(s)); the others are held by the tests that ELSEWHERE names",
        "src/Holes.antt is unfinished on purpose; the other files are held to be admitted in full",
        "steps_bound_time_surface_guard.rs",
        "the same contract, and its `-- nf:` pins",
        "the same contract, under `--allow-native-ext nat`",
        "the same contract, with the native extensions that its project file names",
        "the same contract; it finds the trees under port/ by program",
        "tools/second-reading/controls",
        "tools/second-reading/run.py, a step of the whole gate",
        (failures, seen)
        .collect();
        .map(|(project, lib, steps)| {
        // (a dependency's modules are for the gate of the project that holds them)
        // (a project file turns on the native extensions that it names)
        // its own libraries: those whose sources lie in its folder. What it lists of another project is a dependency.
        failures.extend(found);
        failures.extend(internal::in_modules(checked.own_modules()));
        failures.is_empty(),
        failures.join("\n")
        failures.len(),
        failures.push("no module was checked here: the gate refuses to pass vacuously".to_string());
        files.len(),
        for (k, library) in project.libraries.iter().enumerate() {
        for (p, why) in &checked.unusable {
        for m in checked.own_modules() {
        here.join(", ")
        here.push(shown);
        if !met {
        if !met {
        if jobs.len() == before {
        if let Some(k) = listed {
        if let Some(k) = steps {
        if p.is_dir() {
        let (found, modules) = worker
        let (mut failures, mut seen) = (Vec::new(), 0);
        let before = jobs.len();
        let checked = match check_library(&project, lib, options) {
        let folder = file.parent().expect("a file lies in a folder");
        let listed = ELSEWHERE.iter().position(|(entry, _, _)| {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let offered = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let options = CheckOptions {
        let options = match steps {
        let own = |src: &Path| std::fs::canonicalize(src).is_ok_and(|src| src.starts_with(folder));
        let project = match Project::read(file) {
        let shown = (folder.strip_prefix(&root).expect("found below it"))
        let shown = |p: &Path| p.strip_prefix(&root).unwrap_or(p).display().to_string();
        let steps = STEP_LIMITS.iter().position(|(entry, _, _)| *entry == shown);
        let steps = steps.map(|k| STEP_LIMITS[k].1);
        return;
        root.display(),
        seen += modules;
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if name == PROJECT_FILE {
        })
        });
        };
        };
        };
        };
    "docs/slow-checks/toys",
    "some of its files are meant to be refused at this limit; at the default they would take five times as long, or pass; run-all.sh passes the same limit",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    );
    // (the Mathlib library has a check of its own)
    // side by side, each on a thread of its own: the sessions share nothing
    10_000_000,
    antt_terms::with_large_stack(move |stack| {
    assert!(
    entries.sort();
    eprintln!(
    files.retain(|it| !it.starts_with(root.join("mathlib")));
    for ((entry, _, _), met) in STEP_LIMITS.iter().zip(limited) {
    for ((entry, test, _), met) in ELSEWHERE.iter().zip(met) {
    for file in &files {
    for p in entries {
    for worker in workers {
    if seen == 0 {
    let (kind, name) = rest.split_once("] ")?;
    let (root, project) = (root.to_path_buf(), project.clone());
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    let mut failures: Vec<String> = Vec::new();
    let mut files = Vec::new();
    let mut here: Vec<String> = Vec::new();
    let mut jobs: Vec<(Project, usize, Option<u64>)> = Vec::new();
    let mut limited = vec![false; STEP_LIMITS.len()];
    let mut met = vec![false; ELSEWHERE.len()];
    let mut seen = 0;
    let Ok(entries) = std::fs::read_dir(dir) else {
    let rest = src.lines().next()?.strip_prefix("-- expect: reject [")?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = std::fs::canonicalize(&root).expect("antt's folder");
    let workers: Vec<_> = (jobs.into_iter())
    projects(&root, &mut files);
    Some((kind, name.trim()))
    }
    }
    }
    }
    }
    }
    })
    };
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
)];
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (fixtures/README.md): `-- expect: reject [Kind] name` as its first line. Then `name` must end refused, its first error
//! `antt-project.json` under antt's folder), so that a new one is gated from the day it is committed. Each is either on
//! A file may say itself that one declaration of it is meant to be refused, by the header of antt's fixtures
//! checked here: each of its own libraries whole, in one session, with no cache (`session::check_library`, as the port gate
//! checking with every test green.
//! does), and every module must load and be admitted IN FULL, on no axiom but those that the project file accepts.
//! of that kind, and every other declaration of the file admitted. A project whose texts are written for another step limit
//! than the default is checked under that limit: [`STEP_LIMITS`].
//! The project gate: EVERY PROJECT OF THIS REPOSITORY IS HELD TO SOMETHING. The projects are found by program (every
//! the written list below, [`ELSEWHERE`], which names the test that holds it and says why it is not held here, or it is
//! Why it is here: the other gates each name the trees that they walk, so a project that none of them names could stop
/// (what is wrong, how many modules were seen).
/// An entry that meets no project fails the gate.
/// Checks library `lib` of `project` whole, under `steps` steps a task if that is given and under the default if not:
/// Every project file below `dir`, sorted. Build products and hidden folders are passed over.
/// project below that folder), the test, and why the project is not checked here. An entry that meets no project fails the gate.
/// The projects that another test holds: the project's folder, from antt's own (one that ends in `/` stands for every
/// The projects that are checked here under a step limit other than the default: the project's folder, the limit, and why.
/// What a module's first line says is meant to be refused: (the kind of its first error, the declaration).
];
const ELSEWHERE: &[(&str, &str, &str)] = &[
const STEP_LIMITS: &[(&str, u64, &str)] = &[(
fn check(root: &Path, project: &Project, lib: usize, steps: Option<u64>) -> (Vec<String>, usize) {
fn every_project_is_held_to_something() {
fn meant_to_be_refused(src: &str) -> Option<(&str, &str)> {
fn projects(dir: &Path, out: &mut Vec<PathBuf>) {
mod internal;
use antt_elab::project::{PROJECT_FILE, Project};
use antt_elab::session::{CheckOptions, Status, check_library};
use antt_terms::store::Limits;
use std::path::{Path, PathBuf};
}
}
}
}
