






                "../../fixtures/surface/libraries/unfolding/src/{name}.antt"
                "{name}.{decl}: not admitted ({status:?}) after {e_now} elaboration and {k_now} kernel steps; {e} and {k} when set"
                "{name}.{decl}: {e_now} elaboration and {k_now} kernel steps; {e} and {k} when set"
            "status, elaboration steps and kernel steps of `t`: UsesFun3 (left) against {other} (right)"
            "{name}: the check stopped early: {:?}",
            ))
            ));
            ));
            .canonicalize()
            .expect("the fixture beside crates/");
            .find(|d| d.name == decl)
            .join(format!(
            .unwrap_or_else(|| panic!("{name}: no declaration {decl}"));
            check(other, "t"),
            checked.stopped
            checked.stopped.is_none(),
            dear.push(format!(
            dear.push(format!(
            fun3,
         (fixtures/surface/libraries/unfolding/README.md says what each text guards):\n{}",
        "AConstructorsWrapperKeepsTheTurnFromItsArgument",
        "AnAliasThatUsesItsVariableSixTimesIsMetFolded",
        "AnAliasThatUsesItsVariableSixtyTimesIsMetFolded",
        "status, elaboration steps and kernel steps of `t`: a body of 64 nodes (left) against one of 65 (right)"
        "t",
        "t",
        "t",
        "t",
        "these declarations are no longer admitted within twice the steps that they took when set \
        "TwentyComparisonsOfAnObjectMapWithItsFunctor",
        (d.status, d.steps.elaboration, d.steps.kernel)
        );
        );
        1_122,
        1_424,
        269,
        2_544,
        2_662,
        348,
        527,
        572,
        assert!(
        assert_eq!(
        check("ABodyOfSixtyFiveNodesIsNoCliff", "t"),
        check("ABodyOfSixtyFourNodesIsNoCliff", "t"),
        dear.is_empty(),
        dear.join("\n")
        if status != Status::Admitted {
        let (status, e_now, k_now) = check(name, decl);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let d = (checked.decls.iter())
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
        }
        } else if e_now > 2 * e || k_now > 2 * k {
    (
    (
    (
    (
    ("ABodyOfSixtyFiveNodesIsNoCliff", "t", 448, 491),
    ("ABodyOfSixtyFourNodesIsNoCliff", "t", 448, 491),
    ("AHeadBehindAWrapperIsNotMetTooSoon", "t", 559, 605),
    ("AnAliasKeepsTheTurnFromItsArgument", "t", 427, 470),
    ("AnAliasKeepsTheTurnFromItsArgument", "tr", 427, 470),
    ("AnObjectMapMeetsItsFunctorFolded", "t", 269, 348),
    ("ANotationKeepsTheTurnFromItsArgument", "t", 657, 721),
    ("AWideObjectMapMeetsItsFunctorFolded", "t", 181, 232),
    ("TheSideThatNeedNotUnfoldStaysFolded", "t", 228, 227),
    ("UsesFun3", "t", 427, 470),
    ),
    ),
    ),
    ),
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert_eq!(
    for &(name, decl, e, k) in WHEN_SET {
    for other in ["UsesFun4", "UsesFunLifted"] {
    let fun3 = check("UsesFun3", "t");
    let mut dear = Vec::new();
    }
    }
    })
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! "Two different definitions"): of two different definitions the one whose module stands higher in the
//! another rule lose: the decision's addendum says which rule, and by how much. The fixture gate holds that the texts
//! are admitted. This test holds what they cost, since some of those rules leave a text admitted and many times dearer.
//! Cost guards for the choice of what conversion unfolds first (the case
//! import graph unfolds, and of two of one module the one admitted later, so whichever reaches the other goes first. Each text of the library fixture `unfolding` is cheap under that rule and was written to make
/// Fun3 and Fun4 differ in their names alone. FunLifted holds the same function and one import line more, which
/// Module, declaration, and its elaboration and kernel steps when set. The bound is twice each figure.
/// nothing uses.
/// The status of `decl` in the module `name` of the library, checked as a file, with its elaboration and kernel steps.
/// The two modules differ by one node in a body that is never opened.
];
const WHEN_SET: &[(&str, &str, u64, u64)] = &[
fn check(name: &'static str, decl: &'static str) -> (Status, u64, u64) {
fn neither_a_modules_name_nor_an_unused_import_line_moves_a_step() {
fn one_node_more_in_a_body_moves_no_step() {
fn the_texts_written_against_other_rules_stay_cheap() {
use antt_elab::session::Status;
use std::path::Path;
}
}
}
}
