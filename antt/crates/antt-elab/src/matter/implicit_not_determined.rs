// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ImplicitNotDetermined`: no use can give an implicit binder of a declaration (spec §4.11).

use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ImplicitNotDetermined {
    /// An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine. The error's place is its binder.
    WithNoName = "implicit-argument-with-no-name-not-determined" {
        /// what the signature declares; for a constructor's field, the type that it builds
        of: NamedItem,
    },
    /// An implicit argument or field that is never inferred, whatever stands after it. The error's place is its binder.
    ArgumentThatIsNeverInferred = "implicit-argument-that-is-never-inferred" {
        /// the binder's name
        argument: NamedItem,
        /// what the signature declares; for a constructor's field, the type that it builds
        of: NamedItem,
        it_is: NeverInferred,
    },
    /// An argument of a definition that is marked `instance`, which its result type does not determine. The error's place is its binder.
    ArgumentOfAnInstance = "argument-of-an-instance-not-determined-by-its-result" {
        instance: NamedItem,
        /// the binder's name, if it has one
        argument: Option<NamedItem>,
    },
    /// The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The error's place is that argument's binder.
    InstanceEndsInAnArgument = "instance-ends-in-an-argument" { instance: NamedItem, argument: NamedItem },
}
}

shaped! {
/// What is never inferred.
pub enum NeverInferred {
    /// a dimension: dimension arguments are always written
    Dimension,
    /// a cofibration
    Cofibration,
    /// the proof of a cofibration, which is never written either
    ProofOfACofibration,
    /// a recursive field of a constructor, which no later field's type nor the target can mention
    RecursiveField,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::WithNoName { of } => {
                to.words("this implicit argument in `")
                    .name(of)
                    .words("` has no name, and the types around it do not determine it, so no use could give it")
