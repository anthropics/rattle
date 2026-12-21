// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cubes, pretypes and blocks of functions (sections 11.9, 14 and 15): samples of their refusals.

use super::{Advice, Sample, Terms, declared, name, of_an_elim, of_f, sample};
use super::{held_to_the_form, pinned};
use crate::matter::matches::{
    Bar, Barred, ClosedBy, CubeOrigin, Cut, FaceKind, Hypothesis, HypothesisOf,
};
use crate::matter::not_yet_supported::Finding as NotYetSupported;
use crate::matter::{boundary_mismatch, type_mismatch};

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, MayNotBear};
    let inside = |kind: FaceKind| NotYetSupported::MatchSplitInsideACube {
        of: of_f(),
        matched: s.boxed("x"),
        cube: CubeOrigin::Constructor {
            constructor: Box::new(declared("squash")),
        },
        face: s.t("φ"),
        kind,
    };
    let members = || vec![declared("f"), declared("g")];
    let nothing_to_recurse_on = |barred: Vec<Barred>, calls: bool, called: bool| {
        NotYetSupported::MatchMutualFunctionHasNoArgumentToRecurseOn {
            of: of_f(),
            function: declared("g"),
            barred,
            calls,
            called,
            parted: None,
        }
    };
    let variables = || vec![s.entry("x"), s.entry("y")];
    let face_showing = |cube: CubeOrigin, hypotheses: Vec<Hypothesis>| {
        boundary_mismatch::Finding::MatchFaceNotMet {
            of: of_f(),
            cube,
            copied_by: None,
            face: s.t("φ"),
            compared: s.demanded(),
            entries: Vec::new(),
            hypotheses,
            under_equations: None,
        }
    };
    let face = |cube: CubeOrigin| face_showing(cube, Vec::new());
    vec![
        sample(
            "the face is a recursive field",
            MayNotBear,
            inside(FaceKind::Hypothesis),
        ),
        sample("a composition", MayNotBear, inside(FaceKind::Composite)),
        sample("a coercion", MayNotBear, inside(FaceKind::Coercion)),
        sample(
            "the result type's own boundary",
            MayNotBear,
            inside(FaceKind::Goal),
        ),
        sample(
            "",
            Bears,
            crate::matter::unsupported::Finding::MatchPatternAtAPretype {
                of: of_f(),
                entry: s.boxed("y"),
            },
        ),
        sample(
            "at a dimension",
            Bears,
            type_mismatch::Finding::MatchPatternAtADimension {
                of: of_f(),
                entry: Box::new(crate::matter::matches::Entry {
                    ty: None,
                    kind: crate::matter::matches::EntryKind::Cube,
                    ..s.entry("i")
                }),
            },
        ),
        sample(
            "a proof",
            Bears,
            NotYetSupported::MatchProofAmongTheArguments { of: of_f() },
        ),
        sample(
            "a call, where an argument that is left to the body cannot be bound again",
            Bears,
            NotYetSupported::MatchCallBesideADimensionOrAnArgumentAtAPretype {
                of: of_f(),
                entry: s.boxed("y"),
            },
        ),
        sample(
            "the signature",
            Bears,
            NotYetSupported::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                of: of_f(),
                members: members(),
                variables: variables(),
                parted: None,
            },
        ),
        sample(
            "the signature; the block can be cut",
            Bears,
            NotYetSupported::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                of: of_f(),
                members: ["f", "g", "h", "k", "l"].map(declared).into(),
                variables: variables(),
                parted: Some(Box::new(Cut {
                    first: ["f", "g", "h"].map(declared).into(),
                    then: ["k", "l"].map(declared).into(),
                })),
            },
        ),
        sample(
            "the parameters",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInParameters {
                of: of_f(),
                members: members(),
                variables: variables(),
                compared: s.either_way(),
                parted: None,
            },
        ),
        sample(
            "the level arguments",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInLevelArguments {
                of: of_f(),
                members: members(),
                variables: variables(),
            },
        ),
        sample(
            "a parameter's kind",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInTheKindOfAParameter {
                of: of_f(),
                members: members(),
                variables: variables(),
                position: 2,
                cannot_be_shared: false,
            },
        ),
        sample(
            "a parameter that cannot be shared",
            Bears,
            NotYetSupported::MatchMutualFunctionsDifferInTheKindOfAParameter {
                of: of_f(),
                members: members(),
                variables: variables(),
                position: 2,
                cannot_be_shared: true,
            },
        ),
        sample(
            "an argument that cannot be bound again",
            Bears,
            NotYetSupported::MatchMutualFunctionHasADimensionOrAnArgumentAtAPretype {
                of: of_f(),
                members: members(),
                variables: variables(),
                entry: s.boxed("i"),
            },
        ),
        sample(
            "no constructor is written; nothing of the block calls it",
            Bears,
            nothing_to_recurse_on(Vec::new(), true, false),
        ),
        sample(
            "no constructor is written; the block calls it, and it calls nothing of the block",
            Bears,
            nothing_to_recurse_on(Vec::new(), false, true),
        ),
        sample(
            "no constructor is written; it calls and is called",
            Bears,
            nothing_to_recurse_on(Vec::new(), true, true),
        ),
        sample(
            "a variable in some clause, at a type with no recursion but at the first match; and no data type",
            Bears,
            nothing_to_recurse_on(
                vec![
                    Barred {
                        argument: 1,
