// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Printed normal forms re-check (subject reduction, end to end): EVERY definition of every
//! accept fixture has its β-normal form — everything unfolded, printed by the plain printer —
//! admitted again as a NEW definition at the original's declared type, in the session that holds
//! the fixture. This is what makes the kernel-internal formers that appear only in normal forms
//! (`fcoe`, `tcoe` at indexed sorts; `hcom`/`coe` at stuck types; a `vin` or `box` under binders)
//! honest as input — what the printer writes, the checker reads back at the same type — and it
//! is the corpus-wide form of "typing is preserved by reduction": a definition's normal form has
//! the definition's type. (The fixture gate separately pins some normal forms byte for byte via
//! `-- nf:` sidecars; this test does not read those.) A definition may opt out with a line
//! `-- nf-recheck: skip NAME — reason` in its fixture when its normal form is too large or too deep
//! to re-admit (`grep -r 'nf-recheck: skip' fixtures/accept` lists them).

#[path = "common/core_text.rs"]
mod core_text;

use std::path::{Path, PathBuf};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt") {
            out.push(p);
        }
    }
}

#[test]
fn printed_normal_forms_recheck_at_their_declared_types() {
    antt_terms::with_large_stack(|stack| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
        let mut files = Vec::new();
        walk(&root, &mut files);
        files.sort();
        let (mut defs, mut rechecked) = (0usize, 0usize);
        let mut failures = String::new();
        for f in &files {
            let src = std::fs::read_to_string(f).unwrap();
            let skipped: Vec<&str> = src
                .lines()
                .filter_map(|l| l.strip_prefix("-- nf-recheck: skip "))
                .filter_map(|l| l.split_whitespace().next())
                .collect();
            // (on this thread's budget: a normal form too deep to read back is then a failure that
            // names its file, below, and not a stack overflow, which names nothing)
            let mut session = core_text::session(stack);
            if let Err(e) = session.load(&src) {
                failures.push_str(&format!("{}: does not load: {e}\n", f.display()));
                continue;
            }
            let names: Vec<(String, String)> = session
                .items()
                .iter()
                .filter_map(|it| match it {
                    antt_text::Item::Def(d) => {
                        let def = session
                            .globals()
                            .def(*d)
                            .expect("an admitted item is known");
