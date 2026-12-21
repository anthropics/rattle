









                        StuckForm::Tcoe => "total-space coercion",
                        StuckForm::VprojOrCap => "`vproj` or `cap`",
                    "give the element a type (annotate its binder, or bind it with a typed `let`)",
                    .advice()
                    .name(tactic)
                    .words(" cannot be abstracted yet")
                    .words("` goes by that, and waits until it is known");
                    .words("give a proof of that as the last argument, `");
                    .words("write the motive with `subst`");
                    .words(match beneath {
                    .words(rewrites);
                    to.clause(only_lines);
                    })
                );
                format!("the hypothesis `{}`", name.spelled())
                format!("the listed term `{}`", entry.text().unwrap_or("…"))
                if let Some(only_lines) = only_lines {
                its_type.or_else(to);
                its_type.which_it_is(to);
                let rewrites = rewrites.in_words();
                only_lines,
                rewrites,
                tactic,
                tactic, refusal, ..
                to.advice()
                to.name(tactic).words(" L t` (`").name(tactic);
                to.term(its_type).words("` (where the context makes `r` equal to `s` such a type IS `A`, and where it makes a face hold it is that face's `B` at `s`: no `cap` is written there)");
                to.term(left).words("` is none");
                to.words(
                to.words(" `").term(whole).words("` is a pretype");
                to.words(" L ?` shows it as a hole's goal), or add what is missing to the list");
                to.words(" to be a type in some `Type ℓ`; ").words(rewrites);
                to.words(". `")
                to.words(". In a signature, a `data` or `record` declaration, a `mod` or `open` line, or the body of an `abbrev` or `unfoldable` definition, a tactic is called only when its goal and every variable around it are determined");
                to.words("` rewrites by a coercion, which needs ")
                to.words("`").name(tactic).words("` has no last argument, so what it leaves must be a path whose two ends are equal, and `");
                to.words("`").name(tactic).words("`: ").held(refusal);
                to.words("`").name(tactic).words("`: ").held(refusal);
                to.words("`").name(tactic);
                to.words("`cap` takes the cap of an element of a composite type, `hcom r s A [ φ ↦ z. B ]`, but this has type `");
                to.words("`cap` takes the cap of an element of a composite type, but this has a type not yet determined here");
                to.words("`first_of` takes a list of calls of tactics, each with a list or nothing and no other argument, such as `first_of (search L, grind L')`");
                to.words("an occurrence beneath a stuck ")
                whole,
                }
            Finding::CapOfWhatHasAnUnknownType { its_type } => {
            Finding::CapOfWhatIsOfNoCompositeType { its_type } => {
            Finding::LeavesNoPathToClose { tactic, left } => {
            Finding::NoCallWithListsAlone => {
            Finding::OccurrenceCannotBeAbstractedYet { beneath } => {
            Finding::RewritesIntoAPretype {
            Finding::WaitsForWhatItGoesBy {
            Finding::WaitsWhereItsTermIsRead { tactic, refusal } => {
            GoesBy::Goal => "the goal".to_string(),
            GoesBy::Hypothesis { name: None } => "a hypothesis".to_string(),
            GoesBy::Hypothesis { name: Some(name) } => {
            GoesBy::ListedTerm { entry } => {
            Rewritten::TheGoal => "the goal",
            Rewritten::TheTypeOfAHypothesis => "the hypothesis's type",
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => {
            } => {
        /// as it is written, cut after 60 bytes
        /// set where functions from `𝕀` are all that makes it a pretype: the refusal then says how to write the type of lines
        /// the goal, or the hypothesis's type
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        /// the tactic, by the name that `Prim` exports it under
        /// the tactic, by the name that `Prim` exports it under
        /// the tactic, by the name that `Prim` exports it under
        /// what is not determined: a hypothesis, a term of the call's list, or the goal
        /// what the call leaves of the goal
        /// whether the unknown stands in the type of what the call goes by, or in its value
        entry: Quoted,
        goes_by: GoesBy,
        left: ShownTerm,
        match self {
        match self {
        match self {
        name: Option<NamedItem>,
        only_lines: Option<OnlyLines>,
        open_in: TypeOrValue,
        refusal: HeldMessage,
        refusal: HeldMessage,
        rewrites: Rewritten,
        tactic: NamedItem,
        tactic: NamedItem,
        tactic: NamedItem,
        tactic: NamedItem,
        whole: ShownTerm,
        }
        }
        }
    // TODO: rebuild `vproj`, `cap` and `tcoe` with the occurrence abstracted (a known fault)
    /// a `vproj` or a `cap`
    /// A call of `simp`, `rw` or `rw⁻¹` with no last argument: what it leaves of the goal must then be a path whose two ends are equal, which the constant path proves, and it is none.
    /// a term of the call's list
    /// a total-space coercion
    /// a variable in reach
    /// An entry of `first_of` is no call of a tactic that has lists alone.
    /// As the elaborator's refusal and a note call it.
    /// its type
    /// its value
    /// Something that the call goes by is not determined yet, and the call can wait for it (spec §4.13, "What a call goes by"). The elaborator's own refusal says which unknown is open.
    /// The call stands in a statement, or in a body that unfolds for other declarations, and its goal or context is not determined yet (spec §4.13, "Where others read the term"). The elaborator's own refusal says which unknown is open.
    /// the call's goal
    /// the goal: `rw L t`, `rw L`; `simp L t`, `simp L`
    /// the type of a term in hand: `rw L at h`, `simp L at h`
    /// The type of what `cap` was given is an open unknown.
    /// The walk that the rewriting tactics share found an occurrence beneath a stuck form that it does not build anew.
    /// What `cap` was given is no element of a composite type, `hcom r s A [ φ ↦ z. B ]`.
    /// What a call of `rw`, `rw⁻¹` or `simp` is to rewrite is a pretype. The call's result is a coercion along a line of types, and each type on that line must be in some `Type ℓ`.
    CapOfWhatHasAnUnknownType = "cap-of-what-has-an-unknown-type" in TypeMismatch, NotDeterminedYet { its_type: Box<Undetermined> },
    CapOfWhatIsOfNoCompositeType = "cap-of-what-is-of-no-composite-type" in TypeMismatch, CallIllFormed { its_type: ShownTerm },
    fn word(&self, to: &mut Wording) {
    Goal,
    Hypothesis {
    LeavesNoPathToClose = "tactic-leaves-no-path-to-close" in NoProofFound, NothingFound {
    ListedTerm {
    NoCallWithListsAlone = "first-of-no-call-with-lists-alone" in TacticRefused, CallIllFormed,
    OccurrenceCannotBeAbstractedYet = "tactic-occurrence-cannot-be-abstracted-yet" in NotYetSupported, NotYetSupported { beneath: StuckForm },
    pub(crate) fn in_words(&self) -> &'static str {
    pub(crate) fn in_words(&self) -> String {
    RewritesIntoAPretype = "tactic-rewrites-into-a-pretype" in RewriteIntoPretype, CallIllFormed {
    Tcoe,
    TheGoal,
    TheTypeOfAHypothesis,
    Type,
    Value,
    VprojOrCap,
    WaitsForWhatItGoesBy = "tactic-waits-for-what-it-goes-by" in RewriteUndetermined, NotDeterminedYet {
    WaitsWhereItsTermIsRead = "tactic-waits-where-its-term-is-read" in RewriteUndetermined, NotDeterminedYet {
    }
    }
    }
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `cap` finds, and what several tactics share, as data and in words.
/// A stuck form beneath which the walk does not abstract an occurrence.
/// A variable's type, or the value that a `let` has bound it to.
/// Something that a tactic's call goes by.
/// What a call rewrites.
/// What the code of this file finds: `cap`'s, and what several of antt's tactics share. Whose call it was: [`antt_elab::matter::ByATactic::tactic`].
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
impl GoesBy {
impl Rewritten {
impl Worded for Finding {
pub enum Finding of a tactic {
pub enum GoesBy {
pub enum Rewritten {
pub enum StuckForm {
pub enum TypeOrValue {
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
