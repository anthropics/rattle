// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `grind` finds, as data and in words.

use super::*;
use antt_elab::matter::any_tactic::Recurs;

antt_elab::shaped! {
/// What `grind`'s own code finds. `tactic`: `grind`, or `grind_qf`, which runs the same code on facts alone.
pub enum Finding of a tactic {
    /// It stopped at a limit of its own.
    CountMet = "grind-count-met" in TacticRefused, BoundMet {
        tactic: NamedItem,
        count: Count,
        /// the call's `steps n` or `fits n` has lowered the limit
        lowered: bool,
        /// with `Splits`: what was met is how deep a split stands in cases and binders, not how many were made
        too_deep: bool,
        /// values at which the goal fails by the facts that it had used
        so_far: Option<Box<FailsAt>>,
        not_taken: Box<NotTaken>,
        /// with `Nesting`: a function in which it nests, if one is known
        recurs: Option<Box<Recurs>>,
    },
    /// The kernel has checked that the hypotheses hold, and the goal fails, at closed values for all the variables: these, among others.
    GoalFails = "grind-goal-fails" in NoProofFound, NothingFound {
        at: Box<FailsAt>,
        /// variables that the text can't write, such as the result of a recursive call: only their types are known
        unnamed: Vec<ShownTerm>,
    },
    /// The goal is not determined yet. The elaborator's own refusal says which unknown is open.
    GoalIsNotDetermined = "grind-goal-is-not-determined" in CannotInfer, NotDeterminedYet { tactic: NamedItem, refusal: HeldMessage },
    /// The call does not have the theorems of the `nat` extension, from which the tactic builds its proofs.
    NoKit = "grind-has-no-kit" in TacticRefused, CallIllFormed {
        tactic: NamedItem,
        /// the `use` line that brings them
        add: Box<antt_elab::message::Import>,
    },
    /// The mark `←` stands on an entry.
    MarkOnAnEntry = "grind-mark-on-an-entry" in TacticRefused, EntryUnusable { tactic: NamedItem, entry: Quoted },
    /// The list of `grind_qf` names a lemma, which it takes at no term.
    LemmaInTheList = "grind-qf-lemma-in-the-list" in TacticRefused, EntryUnusable { entry: Quoted },
    /// The goal does not follow from the facts alone: it fails at these values, if nothing more is known of the terms that are named.
    NotFromTheFacts = "grind-qf-not-from-the-facts" in NoProofFound, NothingFound {
        /// terms that it read as unknowns
        terms: Vec<ShownTerm>,
        /// pairs of terms of a recursive type, of which only induction tells whether they are equal
        equations: Vec<TermAt>,
        at: Box<FailsAt>,
    },
    /// No proof was found, and something in sight is outside the fragment that `grind_qf` decides: the goal may hold.
    BeyondTheFragment = "grind-qf-beyond-the-fragment" in TacticRefused, NothingFound {
        /// statements that bind a variable or equate what is not plain data, and terms that hold code, have a dependent type or were too slow to read
        parts: Vec<ShownTerm>,
        /// how many more it met
        more: usize,
        /// values at which the goal fails by the other facts
        at: Box<FailsAt>,
    },
    /// It found no proof. Any values that it shows may not respect what it did not look into: no counterexample.
    NotLookedInto = "grind-not-looked-into" in NoProofFound, NothingFound {
        /// terms whose meaning no listed lemma gives
        terms: Vec<ShownTerm>,
        /// pairs of terms of which it did not settle whether they are equal
        equations: Vec<TermAt>,
        /// a hypothesis speaks of all values of a variable, and was taken at some
        a_general_fact: bool,
        /// lemmas that the list names, of which it had taken no instance when it stopped
        fit_nothing: Vec<Quoted>,
        /// others that it names, of which it had applied no instance
        never_applied: Vec<Quoted>,
        not_taken: Box<NotTaken>,
        at: Box<FailsAt>,
    },
    /// The kernel refuses the proof that was written: a step rewrites what a type beside it depends on, or takes a term at another type.
    ProofIsIllTyped = "grind-proof-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt { tactic: NamedItem, refusal: Box<KernelsRefusal> },
    /// It met a form of which it can build no proof.
    OutsideTheFragment = "grind-outside-the-fragment" in TacticRefused, NothingFound {
        tactic: NamedItem,
        met: Outside,
        /// the call is `grind_qf`'s, or was made as one to its end
        facts_alone: bool,
    },
}
}

antt_elab::shaped! {
/// Values at which the goal fails.
pub struct FailsAt {
    /// which found them
    pub tactic: NamedItem,
    /// the part of the goal that was to be proved; none where it is too long to show
    pub part: Option<ShownTerm>,
    pub values: Vec<TermAt>,
    /// how many more terms have a value
    pub more: usize,
    /// that part, if the call cannot build it from its fields, and the values are not checked
    pub shut: Option<Shut>,
}
}

antt_elab::shaped! {
/// What had no instance in the first search.
pub struct NotTaken {
    /// the first few hypotheses, or fields of such, that it read as lemmas
    pub hypotheses: Vec<Quoted>,
}
}

antt_elab::shaped! {
/// A term and the value that it is taken to have; or the two sides of an equation.
pub struct TermAt {
    pub term: ShownTerm,
    pub value: ShownTerm,
}
}

antt_elab::shaped! {
/// A count of `grind`'s.
pub enum Count {
    /// the steps that the call may take
    Steps { most: u64 },
    /// case splits
    Splits,
    /// the cases of `-`, `min`, `max`, `%` and `≢` inside the arithmetic
    Cases,
    /// terms in sight
    Terms,
    /// instances of lemmas
    Instances,
    /// the ways in which one lemma's key fits the terms in sight
    Ways,
    /// how far from the text, or from the goal, a lemma is taken
    Reach,
    /// the times that a lemma's key is held against a term
    Matches,
    /// comparisons of terms that differ only in code that is not looked into, and attempts to prove premises as goals of their own
    Comparisons,
    /// the work of the solver for numbers
    Arithmetic,
    /// how deep a statement is taken apart
    Depth,
    /// the types that are read to see whether they are statements
    Types,
    /// the parts of one statement
    Parts,
    /// the pairs of parts that are gone through in two values that are to be equal
    Pairs,
    /// the terms split on in one case, past which no term of a recursive type is split on
    Unrolled,
    /// the arguments of a function that is read as a lemma
    Arguments,
    /// records and pairs opened
    Records,
    /// the size of a term that is written into the proof
    Size,
    /// the steps for computing the goal and the hypotheses at trial values
    Check,
    /// how deep a computation nests
    Nesting,
}
}

antt_elab::shaped! {
/// A form that is outside what `grind` builds proofs of.
pub enum Outside {
    /// a function of a dimension, of a cofibration or of a face's proof
    GoalOverTheInterval,
    /// a field of the goal that is a value, where no value that was tried proves the later fields
    ValueToBeFound,
    /// a data type with indices or path constructors
    DataType,
    /// an equation under a function or record type that binds a variable
    UnderABinder,
    /// a term whose type or parts it cannot work out
    TypeNotTold,
    /// a chain of equations that changes type more than once
    TypeChangesTwice,
}
}

impl Worded for FailsAt {
    fn word(&self, to: &mut Wording) {
        to.words("the goal fails");
        if let Some(part) = &self.part {
            let goes_on = if self.values.is_empty() { "`" } else { "`," };
            to.words(", where it asks for `").term(part).words(goes_on);
        }
        for (i, TermAt { term, value }) in self.values.iter().enumerate() {
            to.words(if i == 0 { " at `" } else { ", `" })
                .term(term)
                .words("` = `")
                .term(value)
                .words("`");
        }
        if self.more > 0 {
            to.words(", and ")
                .number(self.more as u64)
                .words(" more terms");
        }
        if let Some(shut) = &self.shut {
            to.clause(shut);
        }
    }
}

impl Count {
    pub(crate) fn word<'w>(
        &self,
        to: &'w mut Wording,
        (tactic, too_deep): (&NamedItem, bool),
        recurs: Option<&Recurs>,
    ) -> &'w mut Wording {
        match self {
            Count::Steps { most } => to
                .number(*most)
                .words(" steps (`steps n` at the end of a call of `")
                .name(tactic)
                .words("` sets it, up to 12800000)"),
            Count::Splits if !too_deep => to.words("case splits"),
            Count::Splits => {
                to.words("depth for a case split (each case and each binder around it counts)")
            }
            Count::Cases => {
                to.words("cases inside the arithmetic (`-`, `min`, `max`, `%` and `≢` make them)")
            }
            Count::Terms => to.words("terms"),
            Count::Instances => to.words("instances of lemmas"),
            Count::Ways => to.words("ways to fit one lemma to the terms in sight"),
            Count::Reach => to.words("distance from the text at which lemmas are taken"),
            Count::Matches => to.words("matches of lemmas against terms"),
            Count::Comparisons => to.words("comparisons of terms and attempts to prove premises"),
            Count::Arithmetic => to.words("work on numbers"),
            Count::Depth => to.words("depth in a statement"),
            Count::Types => to.words("types looked through for statements"),
            Count::Parts => to.words("parts in one statement"),
            Count::Pairs => to.words("parts compared in values that are to be equal"),
            Count::Unrolled => to.words("splits in one case, past which no list or tree is split"),
            Count::Arguments => to.words("arguments of a lemma"),
            Count::Records => to.words("records and pairs opened"),
            Count::Size => to.words("term size"),
            Count::Check => {
                to.words("steps for computing the goal and the hypotheses at trial values")
            }
            Count::Nesting => {
                to.words("depth in what it computes");
                if let Some(it) = recurs {
                    to.words(", in `").name(&it.function).words("`");
                }
                to.words(" (no option changes that)")
            }
        }
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
