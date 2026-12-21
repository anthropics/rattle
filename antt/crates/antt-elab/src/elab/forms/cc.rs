






















                    " steps to read, and was left out",
                    " steps to read, and was left out",
                    "a form of a term or a type took more than ",
                    "after two such types, another took more than ",
                    "list the entry once for each instance, with its implicit arguments written",
                    .clause(&**what);
                    .clause(&**what);
                    .number(instances.len() as u64);
                    .words(" of them in the order written, does not fit it");
                    to.clause(instance);
                    to.what_it_found(refusal);
                    to.words(". `cc` does not fill in a lemma's explicit arguments: write them");
                    to.words(". It would follow if the equations made two constructors equal. To use a hypothesis `h : a ≢ b`, write `h cc` at `⊥`, `λ e. h cc` at a function into `⊥`, or else `absurd (h cc)`. `cc` looked for a path from `Unit` to the goal: ");
                    to.words(": what an entry leaves open is looked for in the terms of the goal and of the other equations, and none of those is an instance of a side of this entry that shows all of it");
                ". `cc` did not try again without one of the proof's equations, since an entry leaves an argument open"
                ". `cc` did not try again without one of the proof's equations, since this proof alone took the 1,000,000 steps that it has for that"
                ". `cc` tried again without each of the proof's equations in turn"
                ". `cc` tried again without some of the proof's equations in turn, and stopped after the 1,000,000 steps that it has for that"
                ". The fields of the hypotheses that are records were looked through for equations",
                "a side of the goal or of an equation was not computed to its normal form, since computing the sides had taken its "
                "a term so written was not looked at by the kernel, and so not computed, since that had taken its "
                "a term was not computed to its normal form, since that had taken its "
                "a term's definitions were not opened one at a time, or not to the end, since that had taken its "
                "putting the constructors that the equations give into the terms was broken off, since that had taken its "
                "the use of the laws of constructors was broken off, since that had taken its "
                );
                );
                );
                .term(&sides.left);
                .words(" equation(s) were taken: ");
                a_function,
                argument,
                entry,
                entry,
                false => "` equal, and `cc` takes them apart one layer at a time; antt's docs/primer-tactics.md has a shorter way, under `cc L`",
                from_the_unit,
                goal,
                if *a_function {
                if let Needed::AnEntryWithNoInstance = what {
                if let Some(refusal) = from_the_unit {
                in_threes(to, met.most);
                its_type,
                let (before, after) = met.bound.what_was_left_out();
                nothing_from(to, from);
                nothing_from(to, from);
                nothing_from(to, from);
                refusal,
                refusal.sentence(to);
                refusal.whose_and_then(to);
                return (
                return (
                shown,
                to.advice().words(
                to.advice().words("write the entry's implicit arguments");
                to.clause(taken);
                to.number(argument.nth.into())
                to.number(met.times as u64).words(" time(s) ").words(before);
                to.quoted(entry).words(" : ").clause(sides)
                to.term(goal).words("` is not one");
                to.words(" argument(s) open, and `").term(shown);
                to.words(" instances of the entry `").quoted(entry);
                to.words(", and ").number(more as u64).words(" more");
                to.words(". `cc` did not conclude `").clause(field);
                to.words(". An argument of the entry is a term whose type waits for what the entry leaves open, so the entry cannot be copied, and `cc` can use it at one place only");
                to.words(". Leave out what is not needed, or prove the goal by `rw` or by hand");
                to.words(". The closure goes by how terms are built and by the types that the way down to them tells, and a step may still rewrite what a type beside it depends on");
                to.words("` from `").clause(from);
                to.words("` has a path constructor, for which the function by cases that would prove it has no case (the constructors of a type that has a path constructor need be neither injective nor apart)");
                to.words("` is no equation: its type `").term(its_type);
                to.words("` is no path `a ≡ b` whose two ends have one type");
                to.words("` leaves ").number(argument.among.into());
                to.words("`").quoted(entry).words("`");
                to.words("`, which a term of the goal or of another equation shows for number ");
                to.words("`: ").list(instances, ", ", |to, instance| {
                to.words("`: the declaration of `").term(data_type);
                to.words("`: the proof of it takes an entry of the list that leaves an argument open and cannot be copied, and such an entry is settled only once the goal's sides are joined. Write the entry's implicit arguments");
                to.words("`: the proof of it that was read off is not well typed");
                to.words("`: the type of that field depends on an earlier field, and `cc` concludes only about the others");
                to.words("`cc` met a bound of its own before the equations had joined `")
                to.words("`cc` proves a path `a ≡ b` whose two ends have one type, and the goal `");
                to.words("`cc`: ").held(refusal).words(". `cc` needs ");
                to.words("`cc`: the entry `").quoted(entry);
                to.words("`cc`: the entry `").quoted(entry);
                to.words("`cc`: the equations do not join `")
                to.words("`cc`: the equations join the two sides, but the proof that is read off is not well typed: ");
                to.words("`cc`: the proof wants ")
                to.words("The proof went ").not_yet(went_by);
                to.words(after);
                to.words(tried_again.in_words());
                to.words(what.in_words()).words(" fully determined");
                tried_again,
                true => "` equal, and `cc` takes numerals apart one `suc` at a time; `grind` tells them apart at once",
                went_by,
                }
                }
                }
                });
            );
            // (the steps come last: there may be many, and a long message is cut short where it is shown)
            BoundOnComputing::ALaterType => {
            BoundOnComputing::ConstructorsPutIn => {
            BoundOnComputing::FormsInBetween => {
            BoundOnComputing::KernelsLook => {
            BoundOnComputing::NormalForms => {
            BoundOnComputing::OneForm => {
            BoundOnComputing::Sides => {
            BoundOnComputing::StepsOfLaws => {
            Finding::EntryIsNoEquation {
            Finding::EquationsDoNotJoinTheSides { what } => {
            Finding::GoalIsNoEquation {
            Finding::MetABoundBeforeTheSidesWereJoined { what } => {
            Finding::NotDetermined { what, refusal } => {
            Finding::ProofIsIllTyped {
            Finding::ProofWantsSeveralInstancesOfAnEntry { entry, instances } => {
            Finding::WhatATermShowsDoesNotFit {
            if let more @ 1.. = self.taken_in_all.saturating_sub(self.taken.len()) {
            LawOfConstructors::Apart => "two constructors are apart",
            LawOfConstructors::EqualFields => "equal records have equal fields",
            LawOfConstructors::Injective => "a constructor is injective",
            let most = self.instances_at_most as u64;
            Needed::AnEntry | Needed::AnEntryWithNoInstance => "this entry",
            Needed::TheGoal => "the goal",
            NotConcluded::FieldDependsOnAnEarlierOne { from, field } => {
            NotConcluded::PathConstructor { from, data_type } => {
            NotConcluded::ProofIsNotWellTyped { from } => {
            NotConcluded::ProofTakesAnOpenEntry { from } => {
            self.fields.say(to, ". ", "");
            Taken::ByALaw { sides, .. } | Taken::Unnamed { sides } => to.clause(sides),
            Taken::Entry { entry } => to.quoted(entry),
            Taken::Field { field: term } | Taken::Instance { instance: term } => to.term(term),
            Taken::Hypothesis { name: None } => to.words("(a hypothesis)"),
            Taken::Hypothesis { name: Some(name) } => to.name(name),
            Taken::InstanceNotCopied { entry, sides } => {
            to.clause(not_concluded);
            to.list(&self.bounds_met, "; ", |to, met| {
            to.list(&self.more_instances_fitted, ", ", |to, entry| {
            to.list(&self.taken, ", ", |to, taken| {
            to.number(self.taken_in_all as u64)
            to.words(
            to.words(" (since ").words(law.in_words());
            to.words(" and `").clause(from).words("` holds)");
            to.words(" fitted, and the first ").number(most);
            to.words(" instances of ");
            to.words(" is no equation: no list, and no hypothesis that the text can name is a path with its ends determined");
            to.words(" were taken");
            to.words(". `cc` concluded nothing from `").clause(from);
            to.words(". At ").number(more as u64);
            to.words(". More than ").number(most);
            to.words(". Not all was computed: ");
            to.words(". The equations make the different literals `")
            to.words("` and `").term(&sides.right);
            to.words("constructor(s) or data type(s) it concluded nothing, or not of every field");
            to.words("if an index of the type fixes the field on which a later field's type depends, define by cases an `abbrev` that returns the later one, and take a path library's `ap` of it; else ");
            to.words(if met_none { "there" } else { "There" });
            to.words(if named == 0 { " " } else { " more " });
            to.words(match numbers {
            TriedAgain::NothingToLeaveOut => "",
            TriedAgain::NotSinceAnEntryWaits => {
            TriedAgain::NotSinceTheStepsWereSpent => {
            TriedAgain::WithoutEach => {
            TriedAgain::WithoutSome => {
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
            } => {
            } => {
            } => {
            } => {
            });
            });
            });
            });
        (before, " steps")
        /// as it is written, cut after 120 bytes
        /// as it is written, cut after 120 bytes
        /// as it is written, cut after 120 bytes
        /// as it is written, cut after 120 bytes
        /// as it is written, cut after 120 bytes
        /// by which steps that proof went
        /// of a goal that lies in a universe: the refusal of the path from `Unit` to it
        /// the field's two values
        /// the instance's two sides
        /// the instances that the proof takes
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        /// the two applications of constructors that the equations have joined
        /// the type is a function type
        /// what the term shows for the argument
        a_function: bool,
        argument: LeftOpen,
        entry: Quoted,
        entry: Quoted,
        entry: Quoted,
        entry: Quoted,
        entry: Quoted,
        field: ShownSides,
        for not_concluded in &self.not_concluded {
        from: ShownSides,
        from: ShownSides,
        from_the_unit: Option<HeldMessage>,
        goal: ShownTerm,
        if !met_none {
        if !self.more_instances_fitted.is_empty() {
        if fields.bound.is_some() || fields.above_type_0.is_some() || !fields.sealed.is_empty() {
        if let more @ 1.. = self.not_concluded_in_all.saturating_sub(named) {
        if let Some(TwoLiterals { sides, numbers }) = &self.literals {
        if let Taken::ByALaw { law, from, .. } = self {
        if self.not_concluded.iter().any(of_a_field) {
        if self.taken_in_all == 0 {
        instances: Vec<Taken>,
        its_type: ShownTerm,
        law: LawOfConstructors,
        let before = match self {
        let fields = &self.fields;
        let group = n / unit % 1000;
        let met_none = self.bounds_met.is_empty();
        let named = self.not_concluded.len();
        let nothing_from = |to: &mut Wording, from: &ShownSides| {
        let of_a_field = |it| matches!(it, &NotConcluded::FieldDependsOnAnEarlierOne { .. });
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        name: Option<NamedItem>,
        refusal: Box<KernelsRefusal>,
        shown: ShownTerm,
        sides: ShownSides,
        sides: ShownSides,
        to.advice();
        to.number(group / 10 % 10).number(group % 10);
        to.term(&self.left).words(" ≡ ").term(&self.right);
        to.term(&self.left).words("` to `").term(&self.right);
        to.words(",").number(group / 100);
        to.words(". `cc` uses each equation as it stands. It looks for what a listed entry leaves open, and for no other instance of a lemma (`rw` and `simp` do). After an equation has been used it computes again only where a part has been joined to a constructor's application, a numeral, a record value or, if it is applied, a λ. Where two applications of constructors have been joined it takes the constructor for injective, or the two for apart");
        to.words("`");
        to.words("`");
        to.words("`, by congruence, computation and the laws of constructors");
        to.words("list the missing equation with its arguments, or rewrite by `rw` or `simp`");
        to.words(if met_none { "; " } else { ". " });
        tried_again: TriedAgain,
        unit *= 1000;
        unit /= 1000;
        went_by: Box<NotYet>,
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
        }
        } else {
        };
        };
        };
    /// A bound of `BoundOnComputing` was met, and the goal's two sides are still apart. That is no finding that the equations do not join them.
    /// A clause that begins with its own full stop, or is empty.
    /// a constructor is injective: the fields of two applications of it are equal
    /// a field that is a path, of a hypothesis that is a record, or of such a field
    /// a hypothesis that is a path
    /// a hypothesis that is a path and has no name, as a refusal shows it
    /// A sentence that begins with the full stop of what stands before it.
    /// all the forms of terms that come of opening their definitions one at a time
    /// all the normal forms of terms
    /// An entry leaves an argument open, a term of the goal or of another equation shows what it should be, and that does not fit the argument. (No text is known to draw it.)
    /// an entry of the call's list
    /// an entry of the list
    /// An entry of the list is no equation: its type is no path whose two ends have one type.
    /// an entry that leaves something open, of which no term of the goal or of the other equations shows an instance
    /// an instance of an entry that leaves arguments open and cannot be copied
    /// an instance of an entry that leaves arguments open: a copy of the entry, with those written in
    /// As the elaborator's refusal calls it.
    /// at how many constructors or data types something was not concluded
    /// Between backticks; of one that a law has given, with the reason behind them.
    /// given by a law of constructors
    /// how many equations were taken; one that a law gave past those named may have no proof
    /// how many instances of one entry are taken at most
    /// how many times the call met it
    /// if the laws of constructors were broken off: the first two different native literals that the equations had joined
    /// It goes on from an opening backtick. (The bounds that were met are told early: the lists may be long, and a long message is cut short where it is shown.)
    /// not at all: an entry leaves an argument open
    /// not at all: the first proof spent the steps for that
    /// of their own, which `what` tells.
    /// putting the constructors that the equations give into the terms
    /// the bound: so many steps
    /// the bounds of `BoundOnComputing` that were met
    /// the declaration of their data type has a path constructor
    /// the entries of which more instances fitted than were taken, as they are written, each cut after 120 bytes
    /// The equations join the goal's two sides, and the kernel refuses each proof that was read off. Its first refusal is told. The error's place is the term that the kernel blames, or else the call.
    /// The equations that were taken do not join the goal's two sides, and no bound of `BoundOnComputing` was met. The look through the fields and the number of an entry's instances have bounds
    /// the fields of two equal record values, or pairs, are equal
    /// the first equations that were taken, 24 at most; not one that a law gave whose sides are too long to show whole
    /// the goal
    /// The goal is no path whose two ends have one type.
    /// the goal's left side
    /// the goal's right side
    /// The goal, or an entry of the list, is not determined yet. The elaborator's own refusal says which unknown is open.
    /// the kernel refused the proof that the two are equal
    /// the kernel's look at the terms into which constructors were put
    /// the normal forms of the sides of the goal and of the equations
    /// The proof takes several instances of an entry that leaves arguments open and cannot be copied, so it can be used at one place only.
    /// the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied
    /// the proof took no equation
    /// the reading of one form of a term or of a type
    /// the reading of the normal form of a type, after two such readings were thrown away
    /// the steps that the laws of constructors take
    /// the type of a field depends on an earlier field
    /// The words before the bound's figure, and after it.
    /// they are numbers: their outermost constructor has one field
    /// two constructors are apart: from an equation between them the goal follows
    /// what the look through the fields of the hypotheses that are records could not look into
    /// what was not concluded by the laws of constructors, and why: of the first 6, all but the fields whose values are too long to show whole
    /// without each in turn
    /// without some, until the steps for that were spent
    ALaterType,
    AnEntry,
    AnEntryWithNoInstance,
    Apart,
    ByALaw {
    ConstructorsPutIn,
    Entry {
    EntryIsNoEquation = "cc-entry-is-no-equation" in RewriteNeedsPath, EntryUnusable {
    EqualFields,
    EquationsDoNotJoinTheSides = "cc-equations-do-not-join-the-sides" in NoProofFound, NothingFound { what: Box<SidesApart> },
    Field { field: ShownTerm },
    FieldDependsOnAnEarlierOne {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    FormsInBetween,
    GoalIsNoEquation = "cc-goal-is-no-equation" in RewriteNeedsPath, NothingFound {
    Hypothesis {
    Injective,
    Instance { instance: ShownTerm },
    InstanceNotCopied {
    KernelsLook,
    let mut unit = 1;
    MetABoundBeforeTheSidesWereJoined = "cc-met-a-bound-before-the-sides-were-joined" in NoProofFound, BoundMet { what: Box<SidesApart> },
    NormalForms,
    NotDetermined = "cc-not-determined" in RewriteUndetermined, NotDeterminedYet { what: Needed, refusal: HeldMessage },
    NothingToLeaveOut,
    NotSinceAnEntryWaits,
    NotSinceTheStepsWereSpent,
    OneForm,
    PathConstructor { from: ShownSides, data_type: ShownTerm },
    ProofIsIllTyped = "cc-proof-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
    ProofIsNotWellTyped { from: ShownSides },
    ProofTakesAnOpenEntry { from: ShownSides },
    ProofWantsSeveralInstancesOfAnEntry = "cc-proof-wants-several-instances-of-an-entry" in RewriteUndetermined, EntryUnusable {
    pub bound: BoundOnComputing,
    pub bounds_met: Vec<MetSoOften>,
    pub fields: NotLookedInto,
    pub instances_at_most: usize,
    pub left: ShownTerm,
    pub left: ShownTerm,
    pub literals: Option<TwoLiterals>,
    pub more_instances_fitted: Vec<Quoted>,
    pub most: u64,
    pub not_concluded: Vec<NotConcluded>,
    pub not_concluded_in_all: usize,
    pub numbers: bool,
    pub right: ShownTerm,
    pub right: ShownTerm,
    pub sides: ShownSides,
    pub taken: Vec<Taken>,
    pub taken_in_all: usize,
    pub times: usize,
    pub(crate) fn in_words(&self) -> &'static str {
    pub(crate) fn in_words(&self) -> &'static str {
    pub(crate) fn in_words(&self) -> &'static str {
    pub(crate) fn what_was_left_out(&self) -> (&'static str, &'static str) {
    Sides,
    StepsOfLaws,
    TheGoal,
    to.number(n / unit);
    Unnamed { sides: ShownSides },
    WhatATermShowsDoesNotFit = "cc-what-a-term-shows-does-not-fit" in RewriteUndetermined, EntryUnusable {
    while n / unit >= 1000 {
    while unit > 1 {
    WithoutEach,
    WithoutSome,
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
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `cc` finds, as data and in words.
/// `n` with a comma between each three digits: 1,000,000.
/// A bound on what `cc` computes, and how often a call met it.
/// A call of `cc` that has left the goal's two sides apart: what it went by, and what it left out.
/// An equation that a call of `cc` took.
/// The two sides of an equation, said as `left ≡ right`.
/// Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.
/// Two literals of one type.
/// What `cc` computes only within a bound.
/// What `cc` concludes where two applications of constructors have been joined.
/// What `cc`'s own code finds.
/// What a call of `cc` needs determined.
/// Whether `cc` tried again without one or another of the equations of a proof that the kernel refused.
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
impl BoundOnComputing {
impl LawOfConstructors {
impl Needed {
impl TriedAgain {
impl Worded for Finding {
impl Worded for NotConcluded {
impl Worded for ShownSides {
impl Worded for SidesApart {
impl Worded for Taken {
pub enum BoundOnComputing {
pub enum Finding of a tactic {
pub enum LawOfConstructors {
pub enum Needed {
pub enum NotConcluded {
pub enum Taken {
pub enum TriedAgain {
pub struct MetSoOften {
pub struct ShownSides {
pub struct SidesApart {
pub struct TwoLiterals {
pub(crate) fn in_threes(to: &mut Wording, n: u64) {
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
}
}
}
}
}
}
