// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `cc` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// What `cc`'s own code finds.
pub enum Finding of a tactic {
    /// An entry of the list is no equation: its type is no path whose two ends have one type.
    EntryIsNoEquation = "cc-entry-is-no-equation" in RewriteNeedsPath, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        its_type: ShownTerm,
        /// the type is a function type
        a_function: bool,
    },
    /// The equations that were taken do not join the goal's two sides, and no bound of `BoundOnComputing` was met. The look through the fields and the number of an entry's instances have bounds
    /// of their own, which `what` tells.
    EquationsDoNotJoinTheSides = "cc-equations-do-not-join-the-sides" in NoProofFound, NothingFound { what: Box<SidesApart> },
    /// The goal is no path whose two ends have one type.
    GoalIsNoEquation = "cc-goal-is-no-equation" in RewriteNeedsPath, NothingFound {
        goal: ShownTerm,
        /// of a goal that lies in a universe: the refusal of the path from `Unit` to it
        from_the_unit: Option<HeldMessage>,
    },
    /// A bound of `BoundOnComputing` was met, and the goal's two sides are still apart. That is no finding that the equations do not join them.
    MetABoundBeforeTheSidesWereJoined = "cc-met-a-bound-before-the-sides-were-joined" in NoProofFound, BoundMet { what: Box<SidesApart> },
    /// The goal, or an entry of the list, is not determined yet. The elaborator's own refusal says which unknown is open.
    NotDetermined = "cc-not-determined" in RewriteUndetermined, NotDeterminedYet { what: Needed, refusal: HeldMessage },
    /// The equations join the goal's two sides, and the kernel refuses each proof that was read off. Its first refusal is told. The error's place is the term that the kernel blames, or else the call.
    ProofIsIllTyped = "cc-proof-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        refusal: Box<KernelsRefusal>,
        tried_again: TriedAgain,
        /// by which steps that proof went
        went_by: Box<NotYet>,
    },
    /// The proof takes several instances of an entry that leaves arguments open and cannot be copied, so it can be used at one place only.
    ProofWantsSeveralInstancesOfAnEntry = "cc-proof-wants-several-instances-of-an-entry" in RewriteUndetermined, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        /// the instances that the proof takes
        instances: Vec<Taken>,
    },
    /// An entry leaves an argument open, a term of the goal or of another equation shows what it should be, and that does not fit the argument. (No text is known to draw it.)
    WhatATermShowsDoesNotFit = "cc-what-a-term-shows-does-not-fit" in RewriteUndetermined, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        argument: LeftOpen,
        /// what the term shows for the argument
        shown: ShownTerm,
    },
}
}

antt_elab::shaped! {
/// What a call of `cc` needs determined.
pub enum Needed {
    /// the goal
    TheGoal,
    /// an entry of the list
    AnEntry,
    /// an entry that leaves something open, of which no term of the goal or of the other equations shows an instance
    AnEntryWithNoInstance,
}
}

antt_elab::shaped! {
/// Whether `cc` tried again without one or another of the equations of a proof that the kernel refused.
pub enum TriedAgain {
    /// without each in turn
    WithoutEach,
    /// without some, until the steps for that were spent
    WithoutSome,
    /// not at all: an entry leaves an argument open
    NotSinceAnEntryWaits,
    /// not at all: the first proof spent the steps for that
    NotSinceTheStepsWereSpent,
    /// the proof took no equation
    NothingToLeaveOut,
}
}

impl Needed {
    /// As the elaborator's refusal calls it.
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            Needed::TheGoal => "the goal",
            Needed::AnEntry | Needed::AnEntryWithNoInstance => "this entry",
        }
    }
}

impl TriedAgain {
    /// A clause that begins with its own full stop, or is empty.
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            TriedAgain::WithoutEach => {
                ". `cc` tried again without each of the proof's equations in turn"
            }
            TriedAgain::WithoutSome => {
                ". `cc` tried again without some of the proof's equations in turn, and stopped after the 1,000,000 steps that it has for that"
            }
            TriedAgain::NotSinceAnEntryWaits => {
                ". `cc` did not try again without one of the proof's equations, since an entry leaves an argument open"
            }
            TriedAgain::NotSinceTheStepsWereSpent => {
                ". `cc` did not try again without one of the proof's equations, since this proof alone took the 1,000,000 steps that it has for that"
            }
            TriedAgain::NothingToLeaveOut => "",
        }
    }
}

antt_elab::shaped! {
/// A call of `cc` that has left the goal's two sides apart: what it went by, and what it left out.
pub struct SidesApart {
    /// the goal's left side
    pub left: ShownTerm,
    /// the goal's right side
    pub right: ShownTerm,
    /// the bounds of `BoundOnComputing` that were met
    pub bounds_met: Vec<MetSoOften>,
    /// if the laws of constructors were broken off: the first two different native literals that the equations had joined
    pub literals: Option<TwoLiterals>,
    /// the first equations that were taken, 24 at most; not one that a law gave whose sides are too long to show whole
    pub taken: Vec<Taken>,
    /// how many equations were taken; one that a law gave past those named may have no proof
    pub taken_in_all: usize,
    /// the entries of which more instances fitted than were taken, as they are written, each cut after 120 bytes
    pub more_instances_fitted: Vec<Quoted>,
    /// how many instances of one entry are taken at most
    pub instances_at_most: usize,
    /// what the look through the fields of the hypotheses that are records could not look into
    pub fields: NotLookedInto,
    /// what was not concluded by the laws of constructors, and why: of the first 6, all but the fields whose values are too long to show whole
    pub not_concluded: Vec<NotConcluded>,
    /// at how many constructors or data types something was not concluded
    pub not_concluded_in_all: usize,
}
}

antt_elab::shaped! {
/// Two literals of one type.
pub struct TwoLiterals {
    pub sides: ShownSides,
    /// they are numbers: their outermost constructor has one field
    pub numbers: bool,
}
}

antt_elab::shaped! {
/// An equation that a call of `cc` took.
pub enum Taken {
    /// an entry of the call's list
    Entry {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
    },
    /// a hypothesis that is a path
    Hypothesis {
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        name: Option<NamedItem>,
    },
    /// a hypothesis that is a path and has no name, as a refusal shows it
    Unnamed { sides: ShownSides },
    /// a field that is a path, of a hypothesis that is a record, or of such a field
    Field { field: ShownTerm },
    /// an instance of an entry that leaves arguments open: a copy of the entry, with those written in
    Instance { instance: ShownTerm },
    /// an instance of an entry that leaves arguments open and cannot be copied
    InstanceNotCopied {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        /// the instance's two sides
        sides: ShownSides,
    },
    /// given by a law of constructors
    ByALaw {
        sides: ShownSides,
        law: LawOfConstructors,
        /// the two applications of constructors that the equations have joined
        from: ShownSides,
    },
}
}

antt_elab::shaped! {
/// The two sides of an equation, said as `left ≡ right`.
pub struct ShownSides {
    pub left: ShownTerm,
    pub right: ShownTerm,
}
}

antt_elab::shaped! {
/// What `cc` concludes where two applications of constructors have been joined.
pub enum LawOfConstructors {
    /// a constructor is injective: the fields of two applications of it are equal
    Injective,
    /// two constructors are apart: from an equation between them the goal follows
    Apart,
    /// the fields of two equal record values, or pairs, are equal
    EqualFields,
}
}

antt_elab::shaped! {
/// A bound on what `cc` computes, and how often a call met it.
pub struct MetSoOften {
    pub bound: BoundOnComputing,
    /// the bound: so many steps
    pub most: u64,
    /// how many times the call met it
    pub times: usize,
}
}

antt_elab::shaped! {
/// What `cc` computes only within a bound.
pub enum BoundOnComputing {
    /// the reading of one form of a term or of a type
    OneForm,
    /// the reading of the normal form of a type, after two such readings were thrown away
    ALaterType,
    /// all the forms of terms that come of opening their definitions one at a time
    FormsInBetween,
    /// all the normal forms of terms
    NormalForms,
    /// putting the constructors that the equations give into the terms
    ConstructorsPutIn,
    /// the kernel's look at the terms into which constructors were put
    KernelsLook,
    /// the normal forms of the sides of the goal and of the equations
    Sides,
    /// the steps that the laws of constructors take
    StepsOfLaws,
}
}

antt_elab::shaped! {
/// Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.
pub enum NotConcluded {
    /// the declaration of their data type has a path constructor
    PathConstructor { from: ShownSides, data_type: ShownTerm },
    /// the type of a field depends on an earlier field
    FieldDependsOnAnEarlierOne {
        from: ShownSides,
        /// the field's two values
        field: ShownSides,
    },
    /// the kernel refused the proof that the two are equal
    ProofIsNotWellTyped { from: ShownSides },
    /// the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied
    ProofTakesAnOpenEntry { from: ShownSides },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::EntryIsNoEquation {
                entry,
                its_type,
                a_function,
            } => {
                to.words("`cc`: the entry `").quoted(entry);
                to.words("` is no equation: its type `").term(its_type);
