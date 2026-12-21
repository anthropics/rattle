// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal that was kept says what a fresh check says. The fixtures that are refused are checked as whole libraries, over an empty cache and again; and each module
//! whose refusals were kept is held to that first check, and some to a check of the module alone, with no cache: so the words do not go by what else the session holds.

mod common;

#[path = "common/seen.rs"]
mod seen;

use antt_elab::session::{DeclReport, ModuleReport, RecordUse, Status};

/// All of what was not admitted, but how it came and how long it took.
fn amiss(m: &ModuleReport) -> Vec<String> {
    let amiss =
        |d: &&DeclReport| !matches!(d.status, Status::Admitted | Status::Axiom) && !d.assumed;
    (m.decls.iter().filter(amiss).cloned())
        .map(|mut d| {
            (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
            (d.reused, d.record) = (false, RecordUse::NotAsked);
            format!("{d:?}")
        })
        .collect()
}

#[test]
fn kept_refusals_say_what_a_fresh_check_says() {
    let root = seen::antt_root().join("fixtures/surface");
    let cache = std::env::temp_dir().join(format!("antt-kept-refusals-{}", std::process::id()));
    let kept = antt_terms::with_large_stack(move |stack| {
        let mut kept = 0;
        for (name, holes) in [("reject", false), ("report", false), ("report", true)] {
            let file = root.join(name).join(antt_elab::project::PROJECT_FILE);
            let project = antt_elab::project::Project::read(&file).expect("a project file");
            let lib = 0;
            let check = || {
                let opts = antt_elab::session::CheckOptions {
                    session_wanted: false,
                    ..seen::options(stack, Some((&cache.join(holes.to_string()), 1)), holes)
                };
                antt_elab::session::check_library(&project, lib, opts).expect("a session")
            };
            let (cold, warm) = (check(), check());
            for (cold, warm) in cold.modules.iter().zip(&warm.modules) {
                let whole = |m: &ModuleReport| (m.name.clone(), m.verdict(), amiss(m));
                assert_eq!(whole(cold), whole(warm), "cold, and warm");
                if warm.origin.taken_from_its_file().is_some() && !amiss(warm).is_empty() {
                    kept += 1;
                    // (one in five, for time)
                    if kept % 5 != 0 {
                        continue;
                    }
                    let alone = antt_elab::session::check_modules(
