// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The project gate: EVERY PROJECT OF THIS REPOSITORY IS HELD TO SOMETHING. The projects are found by program (every
//! `antt-project.json` under antt's folder), so that a new one is gated from the day it is committed. Each is either on
//! the written list below, [`ELSEWHERE`], which names the test that holds it and says why it is not held here, or it is
//! checked here: each of its own libraries whole, in one session, with no cache (`session::check_library`, as the port gate
//! does), and every module must load and be admitted IN FULL, on no axiom but those that the project file accepts.
//!
//! A file may say itself that one declaration of it is meant to be refused, by the header of antt's fixtures
//! (fixtures/README.md): `-- expect: reject [Kind] name` as its first line. Then `name` must end refused, its first error
//! of that kind, and every other declaration of the file admitted. A project whose texts are written for another step limit
//! than the default is checked under that limit: [`STEP_LIMITS`].
//!
//! Why it is here: the other gates each name the trees that they walk, so a project that none of them names could stop
//! checking with every test green.

use std::path::{Path, PathBuf};

use antt_elab::project::{PROJECT_FILE, Project};
use antt_elab::session::{CheckOptions, Status, check_library};
use antt_terms::store::Limits;

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

/// The projects that another test holds: the project's folder, from antt's own (one that ends in `/` stands for every
/// project below that folder), the test, and why the project is not checked here. An entry that meets no project fails the gate.
const ELSEWHERE: &[(&str, &str, &str)] = &[
    (
        "lib",
        "fixture_gate.rs, library_gate",
        "the same contract, and its `-- nf:` pins",
    ),
    (
        "lib/native",
        "fixture_gate.rs, native_library_gate",
        "the same contract, under `--allow-native-ext nat`",
    ),
    (
        "crates/antt/tests/trees/grind",
        "grind.rs, the_library_that_the_oracle_edits_is_admitted",
        "it wants the native numbers",
    ),
    (
        "lib/native-text",
        "fixture_gate.rs, native_text_library_gate",
        "the same contract, with the native extensions that its project file names",
    ),
    (
        "port/",
        "port_gate.rs",
        "the same contract; it finds the trees under port/ by program",
    ),
    (
        "fixtures/",
        "fixture_gate.rs",
        "many are meant to be refused, or take flags: each file is held to its own header; it finds them by program",
    ),
    (
        "docs/primer",
        "primer.rs, the_project_the_primer_ships_is_the_copy_s_and_checks",
        "src/Holes.antt is unfinished on purpose; the other files are held to be admitted in full",
    ),
    (
        "tools/second-reading/controls",
        "tools/second-reading/run.py, a step of the whole gate",
        "one declaration has a hole on purpose; the others are held to be admitted",
    ),
    (
        "crates/antt/tests/steps_bound_time",
        "steps_bound_time_surface_guard.rs",
        "its texts are made for a step limit of their own",
    ),
];

/// The projects that are checked here under a step limit other than the default: the project's folder, the limit, and why.
/// An entry that meets no project fails the gate.
const STEP_LIMITS: &[(&str, u64, &str)] = &[(
    "docs/slow-checks/toys",
    10_000_000,
    "some of its files are meant to be refused at this limit; at the default they would take five times as long, or pass; run-all.sh passes the same limit",
)];

/// Every project file below `dir`, sorted. Build products and hidden folders are passed over.
fn projects(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            if !name.starts_with('.') && name != "target" && name != "node_modules" {
                projects(&p, out);
            }
        } else if name == PROJECT_FILE {
            out.push(p);
        }
    }
}

/// What a module's first line says is meant to be refused: (the kind of its first error, the declaration).
fn meant_to_be_refused(src: &str) -> Option<(&str, &str)> {
    let rest = src.lines().next()?.strip_prefix("-- expect: reject [")?;
    let (kind, name) = rest.split_once("] ")?;
    Some((kind, name.trim()))
}

/// Checks library `lib` of `project` whole, under `steps` steps a task if that is given and under the default if not:
/// (what is wrong, how many modules were seen).
fn check(root: &Path, project: &Project, lib: usize, steps: Option<u64>) -> (Vec<String>, usize) {
    let (root, project) = (root.to_path_buf(), project.clone());
    antt_terms::with_large_stack(move |stack| {
        let shown = |p: &Path| p.strip_prefix(&root).unwrap_or(p).display().to_string();
        let options = match steps {
            Some(steps) => CheckOptions::under(Limits::on(stack).with_max_steps(steps)),
            None => CheckOptions::on(stack),
        };
        // (a project file turns on the native extensions that it names)
        let offered = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let options = CheckOptions {
            natives: antt_terms::native::NativeSet::none_of(offered),
            ..options
        };
        let checked = match check_library(&project, lib, options) {
            Ok(checked) => checked,
            Err(e) => return (vec![format!("{}: {e}", shown(&project.file))], 0),
        };
        let (mut failures, mut seen) = (Vec::new(), 0);
        for (p, why) in &checked.unusable {
            failures.push(format!("{}: {why} (docs/packaging.md §2.2)", shown(p)));
        }
        failures.extend(internal::in_modules(checked.own_modules()));
        // (a dependency's modules are for the gate of the project that holds them)
        for m in checked.own_modules() {
            seen += 1;
            let file = (m.path.as_deref()).map_or_else(|| m.name.clone(), shown);
            if let Some(e) = &m.stopped {
                failures.push(format!("{file}: stopped: {}", e.render(&m.src)));
                continue;
            }
