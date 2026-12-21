// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The premise of the parallel checker's readiness rule (`docs/parallelism.md`, stage two): an
//! item may be checked as soon as everything its terms MENTION is published, because everything
//! its check can read — its recorded trace — lies within those items, the items they mention,
//! transitively, and the built-in prelude. `Globals` holds every admission to it in debug builds;
//! this test runs it explicitly, in whatever profile the tests are built in, over every fixture,
//! the benchmark files and the workload library, so that the rule the scheduler will rest on is
//! visibly tested against the whole corpus rather than only implied by debug runs.

use std::path::{Path, PathBuf};

fn antt_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt") {
            out.push(p);
        }
    }
}
