




                        NeverInferred::Cofibration => "a cofibration",
                        NeverInferred::Dimension => "a dimension",
                        NeverInferred::ProofOfACofibration => "the proof of a cofibration",
                        NeverInferred::RecursiveField => "a recursive field of a constructor",
                        to.words("drop the brackets")
                    .advice()
                    .advice()
                    .advice()
                    .advice();
                    .braced(argument)
                    .name(argument)
                    .name(instance)
                    .name(instance)
                    .name(instance)
                    .name(of)
                    .name(of)
                    .words("` cannot be implicit in `")
                    .words("` has no name, and the types around it do not determine it, so no use could give it")
                    .words("` is marked `instance`, and its result type does not determine ");
                    .words("` is marked `instance`, and its result type is its argument `")
                    .words("` or is computed from it, so a look-up can't tell which types it fits")
                    .words("`: antt never infers ")
                    .words("bind it in `⦃ ⦄` if it is to be looked up too; if an `abbrev` in the result type computes on it, make that a `record` with one field, or take `abbrev` off it and make the arguments under it explicit (a look-up fills them where the definition does not unfold, and is refused where it does); or take `instance` off");
                    .words("name it, `{x : …}`, or make it explicit");
                    .words("take `instance` off and write it where it is wanted, `⦃x = ")
                    .words("⦄`, or put the result in a `record` with one field");
                    .words(match it_is {
                    _ => (to.words("make it explicit, `(").name(argument)).words(" : …)`"),
                    NeverInferred::ProofOfACofibration => to.words("drop the braces"),
                    NeverInferred::ProofOfACofibration if argument.is_instance() => {
                    None => to.words("the argument before this arrow"),
                    Some(argument) => to.words("its argument `").name(argument).words("`"),
                    }
                    })
                argument,
                it_is,
                match argument {
                match it_is {
                of,
                to.words(", so no look-up could find it")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("this implicit argument in `")
                };
                };
            Finding::ArgumentOfAnInstance { instance, argument } => {
            Finding::ArgumentThatIsNeverInferred {
            Finding::InstanceEndsInAnArgument { instance, argument } => {
            Finding::WithNoName { of } => {
            }
            }
            }
            }
            } => {
        /// the binder's name
        /// the binder's name, if it has one
        /// what the signature declares; for a constructor's field, the type that it builds
        /// what the signature declares; for a constructor's field, the type that it builds
        argument: NamedItem,
        argument: Option<NamedItem>,
        instance: NamedItem,
        it_is: NeverInferred,
        match self {
        of: NamedItem,
        of: NamedItem,
        }
    /// a cofibration
    /// a dimension: dimension arguments are always written
    /// a recursive field of a constructor, which no later field's type nor the target can mention
    /// An argument of a definition that is marked `instance`, which its result type does not determine. The error's place is its binder.
    /// An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine. The error's place is its binder.
    /// An implicit argument or field that is never inferred, whatever stands after it. The error's place is its binder.
    /// the proof of a cofibration, which is never written either
    /// The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The error's place is that argument's binder.
    ArgumentOfAnInstance = "argument-of-an-instance-not-determined-by-its-result" {
    ArgumentThatIsNeverInferred = "implicit-argument-that-is-never-inferred" {
    Cofibration,
    Dimension,
    fn word(&self, to: &mut Wording) {
    InstanceEndsInAnArgument = "instance-ends-in-an-argument" { instance: NamedItem, argument: NamedItem },
    ProofOfACofibration,
    RecursiveField,
    WithNoName = "implicit-argument-with-no-name-not-determined" {
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ImplicitNotDetermined`: no use can give an implicit binder of a declaration (spec §4.11).
/// What is found.
/// What is never inferred.
impl Worded for Finding {
pub enum Finding in ImplicitNotDetermined {
pub enum NeverInferred {
shaped! {
shaped! {
use super::{NamedItem, Worded, Wording};
}
}
}
}
}
