




                "{name}: {:?}, {:?}",
                dir: dir.clone(),
                m.checked_file,
                m.origin
                matches!(m.checked_file, CheckedFile::Held(_)),
                matches!(m.origin, ModuleOrigin::Artifact { .. }),
                threads: 0,
            );
            ..CheckOptions::on(stack)
            .all(|m| matches!(m, CheckedFile::Held(Validity::Loaded { reads }) if *reads > 0))
            .expect("the session opens");
            .path_of("Top"),
            // (the types do not tie the two fields: `Held` goes with `ModuleOrigin::Artifact` alone)
            assert_eq!(
            Cache {
            cache: Some(cache),
            let m = c.module(name).expect("reported");
            m.checked_file.clone()
            }
        (said.iter())
        )
        .collect();
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        // (and its bytes are as they were: it states nothing of `Base` but what it read)
        ["Base", "Top"].map(|name| {
        [CheckedFile::NotFound, CheckedFile::NotFound]
        assert!(c.accepted(), "{:?}", c.modules);
        assert!(passed_over(&base), "{base:?}");
        assert!(tops_file().is_ok_and(|now| now == written));
        assert_eq!(top, first[1]);
        checked(&dir, BASE, TOP),
        dir: dir.clone(),
        dir: dir.to_path_buf(),
        let [base, top] = checked(&dir, base_text, TOP);
        let c = check_modules(&["Top".to_string()], &mut MemoryModules(files), opts)
        let opts = CheckOptions {
        std::fs::read(
        threads: 0,
        threads: 0,
        |said: &CheckedFile| matches!(said, CheckedFile::PassedOver(why) if !why.is_empty());
        })
        };
    );
    // a comment added to `Base`, and then a private definition: it is elaborated again, and `Top`'s file holds by
    // a file that does not parse is a file all the same
    // what it may see of `Base`'s table and by its recorded reads
    antt_terms::with_large_stack(move |stack| {
    assert!(base == first[0] && passed_over(&top), "{base:?}, {top:?}");
    assert!(base == first[0] && passed_over(&top), "{base:?}, {top:?}");
    assert!(held(&again), "{again:?}");
    assert!(held(&first), "{first:?}");
    assert_eq!(
    Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
    for base_text in [&commented, &longer] {
    let [base, top] = checked(&dir, &commented, &edited);
    let [base, top] = checked(&dir, &commented, &edited);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let again = checked(&dir, &commented, TOP);
    let cache = Cache {
    let cache = Cache {
    let commented = format!("{BASE}-- a comment\n");
    let commented = longer;
    let dir = std::env::temp_dir().join(format!("antt-checked-file-{}", std::process::id()));
    let edited = format!("{TOP}\nabbrev two : ℕ\ntwo = suc one\n");
    let files = [("Base", base), ("Top", top)]
    let first = checked(&dir, BASE, TOP);
    let held = |said: &[CheckedFile; 2]| {
    let longer = format!("{commented}\nhelper : ℕ\nhelper = zero\n");
    let passed_over =
    let tops_file = || {
    let written = tops_file().expect("Top has a file");
    std::fs::write(cache.path_of("Top"), "no checked file").expect("written");
    }
    })
    };
    };
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`crate::session::ModuleReport::checked_file`]).
//! What a module's report says of its checked artifact in the cache directory
/// `Top`, which imports `Base`, checked over the cache directory `dir`: what the reports of `Base`
/// and of `Top` say of their checked files.
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const TOP: &str = "from Base use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n";
fn a_report_says_how_the_checked_file_held_or_why_it_was_passed_over() {
fn checked(dir: &std::path::Path, base: &str, top: &str) -> [CheckedFile; 2] {
use crate::artifact::Validity;
use crate::session::{
}
}
};
