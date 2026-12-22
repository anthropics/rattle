






                        &mut antt_elab::session::ProjectModules::new(project.clone(), lib),
                        continue;
                        seen::options(stack, None, holes),
                        std::slice::from_ref(&warm.name),
                    )
                    ..seen::options(stack, Some((&cache.join(holes.to_string()), 1)), holes)
                    .expect("a session");
                    // (one in five, for time)
                    assert_eq!(whole(alone), whole(warm), "alone, and kept");
                    if kept % 5 != 0 {
                    kept += 1;
                    let alone = alone.module(&warm.name).expect("reported");
                    let alone = antt_elab::session::check_modules(
                    session_wanted: false,
                    }
                antt_elab::session::check_library(&project, lib, opts).expect("a session")
                assert_eq!(whole(cold), whole(warm), "cold, and warm");
                if warm.origin.taken_from_its_file().is_some() && !amiss(warm).is_empty() {
                let opts = antt_elab::session::CheckOptions {
                let whole = |m: &ModuleReport| (m.name.clone(), m.verdict(), amiss(m));
                }
                };
            "{said}\n{cold}\n{warm}"
            (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
            (d.reused, d.record) = (false, RecordUse::NotAsked);
            .arg("check")
            .arg(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .expect("antt runs");
            .output()
            count(&cold) > 0 && count(&cold) == count(&warm),
            for (cold, warm) in cold.modules.iter().zip(&warm.modules) {
            format!("{d:?}")
            let (cold, warm) = (check(), check());
            let check = || {
            let file = root.join(name).join(antt_elab::project::PROJECT_FILE);
            let lib = 0;
            let project = antt_elab::project::Project::read(&file).expect("a project file");
            }
            };
        "0 declaration(s) admitted, 3 not",
        "1 with undetermined implicits",
        ("antt-project.json", r#"{"name":"t"}"#),
        ("src/Bad.antt", "abbrev bad : Type 0\nbad = Type 0\n"),
        ("src/Blank.antt", "axiom pub u : Type 1 → _\n"),
        ("src/Hole.antt", "abbrev pub h : Type 1\nh = ?\n"),
        );
        .collect()
        .map(|mut d| {
        assert!(
        common::write(dir.join(file), text).expect("written");
        for (name, holes) in [("reject", false), ("report", false), ("report", true)] {
        kept
        let _ = std::fs::remove_dir_all(cache);
        let count = |run: &str| run.matches(said).count();
        let mut kept = 0;
        let out = std::process::Command::new(common::antt_program())
        String::from_utf8_lossy(&out.stderr).into_owned()
        |d: &&DeclReport| !matches!(d.status, Status::Admitted | Status::Axiom) && !d.assumed;
        }
        })
    (m.decls.iter().filter(amiss).cloned())
    ] {
    ] {
    assert!(!warm.contains("admitted by their signatures"), "{warm}");
    assert!(kept > 500, "the refusals of {kept} modules were kept");
    assert!(warm.contains("4 unchanged"), "{warm}");
    for (file, text) in [
    for said in [
    let (cold, warm) = (check(), check());
    let _ = std::fs::remove_dir_all(&dir);
    let amiss =
    let cache = std::env::temp_dir().join(format!("antt-kept-refusals-{}", std::process::id()));
    let check = || {
    let dir = std::env::temp_dir().join(format!("antt-kept-counts-{}", std::process::id()));
    let kept = antt_terms::with_large_stack(move |stack| {
    let root = seen::antt_root().join("fixtures/surface");
    std::fs::create_dir_all(dir.join("src")).expect("a directory");
    }
    }
    });
    };
#[path = "common/seen.rs"]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A refusal that was kept says what a fresh check says. The fixtures that are refused are checked as whole libraries, over an empty cache and again; and each module
//! whose refusals were kept is held to that first check, and some to a check of the module alone, with no cache: so the words do not go by what else the session holds.
/// `antt check DIR` counts what was kept as it counted it when it was made.
/// All of what was not admitted, but how it came and how long it took.
fn a_second_check_of_a_folder_counts_alike() {
fn amiss(m: &ModuleReport) -> Vec<String> {
fn kept_refusals_say_what_a_fresh_check_says() {
mod common;
mod seen;
use antt_elab::session::{DeclReport, ModuleReport, RecordUse, Status};
}
}
}
