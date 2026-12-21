// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `cap` finds, and what several tactics share, as data and in words.

use super::*;

antt_elab::shaped! {
/// What the code of this file finds: `cap`'s, and what several of antt's tactics share. Whose call it was: [`antt_elab::matter::ByATactic::tactic`].
pub enum Finding of a tactic {
    /// What `cap` was given is no element of a composite type, `hcom r s A [ φ ↦ z. B ]`.
    CapOfWhatIsOfNoCompositeType = "cap-of-what-is-of-no-composite-type" in TypeMismatch, CallIllFormed { its_type: ShownTerm },
    /// The type of what `cap` was given is an open unknown.
    CapOfWhatHasAnUnknownType = "cap-of-what-has-an-unknown-type" in TypeMismatch, NotDeterminedYet { its_type: Box<Undetermined> },
    /// A call of `simp`, `rw` or `rw⁻¹` with no last argument: what it leaves of the goal must then be a path whose two ends are equal, which the constant path proves, and it is none.
    LeavesNoPathToClose = "tactic-leaves-no-path-to-close" in NoProofFound, NothingFound {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        /// what the call leaves of the goal
        left: ShownTerm,
    },
    /// An entry of `first_of` is no call of a tactic that has lists alone.
    NoCallWithListsAlone = "first-of-no-call-with-lists-alone" in TacticRefused, CallIllFormed,
    // TODO: rebuild `vproj`, `cap` and `tcoe` with the occurrence abstracted (a known fault)
    /// The walk that the rewriting tactics share found an occurrence beneath a stuck form that it does not build anew.
    OccurrenceCannotBeAbstractedYet = "tactic-occurrence-cannot-be-abstracted-yet" in NotYetSupported, NotYetSupported { beneath: StuckForm },
    /// Something that the call goes by is not determined yet, and the call can wait for it (spec §4.13, "What a call goes by"). The elaborator's own refusal says which unknown is open.
    WaitsForWhatItGoesBy = "tactic-waits-for-what-it-goes-by" in RewriteUndetermined, NotDeterminedYet {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        /// what is not determined: a hypothesis, a term of the call's list, or the goal
        goes_by: GoesBy,
        /// whether the unknown stands in the type of what the call goes by, or in its value
        open_in: TypeOrValue,
        refusal: HeldMessage,
    },
    /// The call stands in a statement, or in a body that unfolds for other declarations, and its goal or context is not determined yet (spec §4.13, "Where others read the term"). The elaborator's own refusal says which unknown is open.
    WaitsWhereItsTermIsRead = "tactic-waits-where-its-term-is-read" in RewriteUndetermined, NotDeterminedYet {
        tactic: NamedItem,
        refusal: HeldMessage,
    },
    /// What a call of `rw`, `rw⁻¹` or `simp` is to rewrite is a pretype. The call's result is a coercion along a line of types, and each type on that line must be in some `Type ℓ`.
    RewritesIntoAPretype = "tactic-rewrites-into-a-pretype" in RewriteIntoPretype, CallIllFormed {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        rewrites: Rewritten,
        /// the goal, or the hypothesis's type
        whole: ShownTerm,
        /// set where functions from `𝕀` are all that makes it a pretype: the refusal then says how to write the type of lines
        only_lines: Option<OnlyLines>,
    },
}
}

antt_elab::shaped! {
/// Something that a tactic's call goes by.
pub enum GoesBy {
    /// a variable in reach
    Hypothesis {
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        name: Option<NamedItem>,
    },
    /// a term of the call's list
    ListedTerm {
        /// as it is written, cut after 60 bytes
        entry: Quoted,
    },
    /// the call's goal
    Goal,
}
}

antt_elab::shaped! {
/// What a call rewrites.
pub enum Rewritten {
    /// the goal: `rw L t`, `rw L`; `simp L t`, `simp L`
    TheGoal,
    /// the type of a term in hand: `rw L at h`, `simp L at h`
    TheTypeOfAHypothesis,
}
}

antt_elab::shaped! {
/// A variable's type, or the value that a `let` has bound it to.
pub enum TypeOrValue {
    /// its type
    Type,
    /// its value
    Value,
}
}

antt_elab::shaped! {
/// A stuck form beneath which the walk does not abstract an occurrence.
pub enum StuckForm {
    /// a `vproj` or a `cap`
    VprojOrCap,
