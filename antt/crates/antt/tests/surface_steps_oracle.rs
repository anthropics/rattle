






                    "{}: every declaration reports zero steps\n",
                    "{}: the phases of {} do not add up to its {} elaboration steps: {:?}\n",
                    d.0,
                    d.1,
                    d.4
                    f.display()
                    f.display(),
                && !decls.is_empty()
                && decls.iter().all(|d| d.1 + d.2 + d.3 == 0)
                ));
                ));
                .is_some_and(|f| f.split_whitespace().any(|f| f == "--allow-holes"))
                d.name.clone(),
                d.steps.elaboration,
                d.steps.generated,
                d.steps.kernel,
                d.steps.phases,
                failures.push_str(&format!(
                failures.push_str(&format!(
            && !p.to_string_lossy().ends_with(".core.antt")
            (
            )
            ..CheckOptions::on(stack)
            // and something was counted: an accepted fixture's admitted declarations took steps
            allow_holes,
            for d in decls.iter().filter(|d| d.4.0.iter().sum::<u64>() != d.1) {
            if f.to_string_lossy().contains("/accept/")
            let decls = observe(f, &src, stack);
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            out.push(p);
            r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
            r.strip_prefix("flags:")
            walk(&p, out);
            {
            }
            }
        "surface fixtures not found under {}",
        .any(|r| {
        .collect()
        .decls
        .iter()
        .lines()
        .map(|d| {
        .map_while(|l| l.trim().strip_prefix("-- "))
        .skip(1)
        .take_while(|r| {
        CheckOptions {
        failures
        files.len() > 20,
        for f in &files {
        if p.is_dir() {
        let mut failures = String::new();
        path,
        return;
        root.display()
        src,
        {
        }
        }
        } else if p.extension().is_some_and(|e| e == "antt")
        })
        })
        });
        },
    );
    );
    // a fixture stated under `-- flags: --allow-holes` runs under it here too
    assert!(
    assert!(failures.is_empty(), "{failures}");
    entries.sort();
    for p in entries {
    internal::none_in(path, checked)
    let allow_holes = src
    let checked = check_path(
    let failures = antt_terms::with_large_stack(move |stack| {
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    let mut files = Vec::new();
    let Ok(entries) = std::fs::read_dir(dir) else {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    walk(&root, &mut files);
    }
    });
    };
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! elaboration steps, and the declarations of an accepted fixture must not all report zero.
//! elaboration task, of its kernel check, of the definitions generated from it. The elaboration
//! on every surface fixture. A declaration has three: of its
//! steps' split by phase (`docs/elaborator/s7-report-and-formatter.md` §7.1) must add up to the
//! The surface front end's step counts,
/// A declaration's name, its elaboration, kernel and generated steps, then the elaboration steps by
/// Every declaration of the file.
/// phase.
fn observe(path: &Path, src: &str, stack: antt_terms::StackBudget) -> Vec<Observed> {
fn surface_step_counts_add_up_and_are_not_all_zero() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
mod internal;
type Observed = (String, u64, u64, u64, antt_elab::elab::PhaseSteps);
use antt_elab::session::{CheckOptions, check_path};
use std::path::{Path, PathBuf};
}
}
}
