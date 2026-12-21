




                                .collect();
                                .map(|l| antt_text::names::text_name(l))
                            "{}: the normal form of `{name}` cannot be taken: {e}\n",
                            .def(*d)
                            .expect("an admitted item is known");
                            .globals()
                            f.display()
                            format!(" {{{}}}", quoted.join(" "))
                            let quoted: Vec<_> = (def.level_names.iter())
                            return None;
                            String::new()
                        "{}: the normal form of `{name}` does not re-check at its declared type: {e}\n  {fresh} : {ty}\n  {fresh} = {nf}\n",
                        "{}: the normal form of `{name}` loaded but defined nothing\n",
                        ));
                        // (a proposition symbol's declaration is no term: it has no normal form)
                        continue;
                        f.display()
                        f.display()
                        failures.push_str(&format!(
                        if matches!(def.body, antt_terms::globals::DefBody::Symbol(_)) {
                        let def = session
                        let levels = if def.level_names.is_empty() {
                        Some((def.name.to_string(), levels))
                        }
                        } else {
                        };
                    )),
                    )),
                    .expect("an admitted definition has a type, and a fixture's can be printed");
                    .type_of(&name, stack)
                    // admitted, and really there (not read as zero items)
                    _ => None,
                    antt_text::Item::Def(d) => {
                    continue;
                    Err(e) => failures.push_str(&format!(
                    Err(e) => {
                    Ok(_) => failures.push_str(&format!(
                    Ok(_) if session.type_of(&fresh, stack).is_ok() => rechecked += 1,
                    Ok(nf) => nf,
                    }
                    }
                .collect();
                .collect();
                .filter_map(|it| match it {
                .filter_map(|l| l.split_whitespace().next())
                .filter_map(|l| l.strip_prefix("-- nf-recheck: skip "))
                .items()
                .iter()
                .lines()
                // (written as the text format writes a name: in quotes if it needs them)
                continue;
                defs += 1;
                failures.push_str(&format!("{}: does not load: {e}\n", f.display()));
                if skipped.contains(&name.as_str()) {
                let appended = format!("{written}{levels} : {ty}\n{written} = {nf}\n");
                let fresh = format!("{name}·nf");
                let nf = match session.normal_form(&name, core_text::BY) {
                let ty = session
                let written = antt_text::names::text_name(&fresh);
                match session.load(&appended) {
                }
                }
                })
                };
            "only {defs} definitions in the accept fixtures?"
            "{rechecked} of {defs} normal forms re-checked; failures:\n{failures}"
            // (on this thread's budget: a normal form too deep to read back is then a failure that
            // names its file, below, and not a stack overflow, which names nothing)
            defs > 200,
            failures.is_empty(),
            for (name, levels) in names {
            if let Err(e) = session.load(&src) {
            let mut session = core_text::session(stack);
            let names: Vec<(String, String)> = session
            let skipped: Vec<&str> = src
            let src = std::fs::read_to_string(f).unwrap();
            out.push(p);
            walk(&p, out);
            }
            }
        );
        );
        assert!(
        assert!(
        files.sort();
        for f in &files {
        if p.is_dir() {
        let (mut defs, mut rechecked) = (0usize, 0usize);
        let mut failures = String::new();
        let mut files = Vec::new();
        let p = e.unwrap().path();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
        walk(&root, &mut files);
        }
        }
        } else if p.extension().is_some_and(|e| e == "antt") {
    antt_terms::with_large_stack(|stack| {
    for e in std::fs::read_dir(dir).unwrap() {
    }
    });
#[path = "common/core_text.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`fcoe`, `tcoe` at indexed sorts; `hcom`/`coe` at stuck types; a `vin` or `box` under binders)
//! `-- nf-recheck: skip NAME — reason` in its fixture when its normal form is too large or too deep
//! `-- nf:` sidecars; this test does not read those.) A definition may opt out with a line
//! accept fixture has its β-normal form — everything unfolded, printed by the plain printer —
//! admitted again as a NEW definition at the original's declared type, in the session that holds
//! honest as input — what the printer writes, the checker reads back at the same type — and it
//! is the corpus-wide form of "typing is preserved by reduction": a definition's normal form has
//! Printed normal forms re-check (subject reduction, end to end): EVERY definition of every
//! the definition's type. (The fixture gate separately pins some normal forms byte for byte via
//! the fixture. This is what makes the kernel-internal formers that appear only in normal forms
//! to re-admit (`grep -r 'nf-recheck: skip' fixtures/accept` lists them).
fn printed_normal_forms_recheck_at_their_declared_types() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
mod core_text;
use std::path::{Path, PathBuf};
}
}
