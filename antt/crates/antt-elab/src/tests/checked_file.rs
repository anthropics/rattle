// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module's report says of its checked artifact in the cache directory
//! ([`crate::session::ModuleReport::checked_file`]).

use crate::artifact::Validity;
use crate::session::{
    Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
};

const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const TOP: &str = "from Base use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n";

/// `Top`, which imports `Base`, checked over the cache directory `dir`: what the reports of `Base`
/// and of `Top` say of their checked files.
fn checked(dir: &std::path::Path, base: &str, top: &str) -> [CheckedFile; 2] {
    let files = [("Base", base), ("Top", top)]
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect();
    let cache = Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    };
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(cache),
            ..CheckOptions::on(stack)
        };
        let c = check_modules(&["Top".to_string()], &mut MemoryModules(files), opts)
            .expect("the session opens");
        assert!(c.accepted(), "{:?}", c.modules);
        ["Base", "Top"].map(|name| {
            let m = c.module(name).expect("reported");
            // (the types do not tie the two fields: `Held` goes with `ModuleOrigin::Artifact` alone)
            assert_eq!(
                matches!(m.checked_file, CheckedFile::Held(_)),
                matches!(m.origin, ModuleOrigin::Artifact { .. }),
                "{name}: {:?}, {:?}",
                m.checked_file,
                m.origin
            );
            m.checked_file.clone()
        })
    })
}

#[test]
fn a_report_says_how_the_checked_file_held_or_why_it_was_passed_over() {
    let dir = std::env::temp_dir().join(format!("antt-checked-file-{}", std::process::id()));
