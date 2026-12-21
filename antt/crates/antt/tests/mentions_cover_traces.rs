




                Err(why) => failures.push_str(&format!("{}: {why}\n", f.display())),
                Ok(n) => items += n,
            "mentions ⊇ trace: {items} admitted items over {} files",
            // accepted or rejected, whatever WAS admitted is what is examined
            files.len()
            let _ = session.load(&src);
            let mut session = antt_elab::session::kernel::core_session(stack);
            let src = std::fs::read_to_string(f).expect("readable");
            match session.globals().mentions_cover_traces() {
            out.push(p);
            walk(&p, out);
            }
        );
        // the prelude alone is a handful per file; the corpus admits thousands of items
        assert!(failures.is_empty(), "{failures}");
        assert!(files.len() > 50, "found only {} files", files.len());
        assert!(items > 1000, "only {items} items examined");
        eprintln!(
        for f in &files {
        if p.is_dir() {
        let mut failures = String::new();
        let mut files = Vec::new();
        let mut items = 0usize;
        let root = antt_root();
        return;
        walk(&root.join("bench"), &mut files);
        walk(&root.join("fixtures"), &mut files);
        }
        }
        } else if p.extension().is_some_and(|e| e == "antt") {
    antt_terms::with_large_stack(|stack| {
    entries.sort();
    for p in entries {
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    let Ok(entries) = std::fs::read_dir(dir) else {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }
    });
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! item may be checked as soon as everything its terms MENTION is published, because everything
//! its check can read — its recorded trace — lies within those items, the items they mention,
//! the benchmark files and the workload library, so that the rule the scheduler will rest on is
//! The premise of the parallel checker's readiness rule (`docs/parallelism.md`, stage two): an
//! this test runs it explicitly, in whatever profile the tests are built in, over every fixture,
//! transitively, and the built-in prelude. `Globals` holds every admission to it in debug builds;
//! visibly tested against the whole corpus rather than only implied by debug runs.
fn antt_root() -> PathBuf {
fn every_trace_stays_within_the_items_mentions() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
use std::path::{Path, PathBuf};
}
}
}
