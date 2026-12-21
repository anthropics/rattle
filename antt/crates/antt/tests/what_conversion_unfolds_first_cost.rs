// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for the choice of what conversion unfolds first (the case
//! "Two different definitions"): of two different definitions the one whose module stands higher in the
//! import graph unfolds, and of two of one module the one admitted later, so whichever reaches the other goes first. Each text of the library fixture `unfolding` is cheap under that rule and was written to make
//! another rule lose: the decision's addendum says which rule, and by how much. The fixture gate holds that the texts
//! are admitted. This test holds what they cost, since some of those rules leave a text admitted and many times dearer.

use antt_elab::session::Status;
use std::path::Path;

/// The status of `decl` in the module `name` of the library, checked as a file, with its elaboration and kernel steps.
fn check(name: &'static str, decl: &'static str) -> (Status, u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!(
                "../../fixtures/surface/libraries/unfolding/src/{name}.antt"
            ))
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(
            checked.stopped.is_none(),
            "{name}: the check stopped early: {:?}",
            checked.stopped
        );
        let d = (checked.decls.iter())
            .find(|d| d.name == decl)
            .unwrap_or_else(|| panic!("{name}: no declaration {decl}"));
        (d.status, d.steps.elaboration, d.steps.kernel)
    })
}

/// Module, declaration, and its elaboration and kernel steps when set. The bound is twice each figure.
const WHEN_SET: &[(&str, &str, u64, u64)] = &[
    ("AnAliasKeepsTheTurnFromItsArgument", "t", 427, 470),
    ("AnAliasKeepsTheTurnFromItsArgument", "tr", 427, 470),
    ("ANotationKeepsTheTurnFromItsArgument", "t", 657, 721),
    (
        "AConstructorsWrapperKeepsTheTurnFromItsArgument",
        "t",
        527,
        572,
    ),
    ("AnObjectMapMeetsItsFunctorFolded", "t", 269, 348),
    ("AWideObjectMapMeetsItsFunctorFolded", "t", 181, 232),
    (
        "AnAliasThatUsesItsVariableSixTimesIsMetFolded",
        "t",
        269,
        348,
    ),
    (
        "TwentyComparisonsOfAnObjectMapWithItsFunctor",
        "t",
        1_122,
        1_424,
