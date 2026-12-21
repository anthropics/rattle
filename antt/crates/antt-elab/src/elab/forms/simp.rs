// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `simp` finds, as data and in words.

pub mod reify;

use super::*;

antt_elab::shaped! {
/// What the code of this file finds: what `search` finds, what `search` and `simp` find alike of an entry of their lists, what `simp` finds of its list, that what it is to rewrite is not
/// determined, that its rounds go on for ever, that they have rewritten nothing, and that the kernel refuses what they give. Whose call it was: [`antt_elab::matter::ByATactic::tactic`]. (What `simp` and `rw` find alike by this file's `closed`: [`super::Finding`].)
pub enum Finding of a tactic {
    /// `simp` rewrote nothing: at each place where an equation could be applied, the kernel refused what would be rewritten. The first such refusal is told. The error's place is the term that the kernel
    /// blames, or else the call.
    AppliesOnlyWhereTheKernelRefuses = "simp-applies-only-where-the-kernel-refuses" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        /// the equations, each once
        could_apply: Vec<Entry>,
        rewrites: Rewritten,
        refusal: Box<KernelsRefusal>,
        line: Box<RefusedLine>,
    },
    /// `simp`: the type of an entry of the list ends in a path over a line of types that varies, and `simp` rewrites by a path whose two ends lie in one type. The error's place is the list.
    EntryLiesOverALineThatVaries = "simp-entry-lies-over-a-line-that-varies" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `simp`: the type of an entry of the list ends in a path type that does not show both its ends. The error's place is the list.
    EntryShowsNotBothEnds = "simp-entry-shows-not-both-ends" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `search`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    GoalIsNotDetermined = "search-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `assumption`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    AssumptionWaits = "assumption-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `assumption`: no listed term, no hypothesis and no field of one has the type of a part of the goal.
    NotAtHand = "assumption-not-at-hand" in NoProofFound, NothingFound {
        /// that part, under the variables that the goal binds around it
        left: ShownTerm,
        /// the next such parts, likewise
        also_left: Vec<ShownTerm>,
        /// whether more were found than are named
        and_more: bool,
        /// what the walk over the fields could not look into
        fields: NotLookedInto,
        /// the first part, if the call cannot build it from its fields
        shut: Option<Box<Shut>>,
    },
    /// `reify`: the goal, or the type of a variable that it names, is not determined yet. The elaborator's own refusal says which unknown is open.
    ReifyWaits = "reify-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `reify`: an entry of the list is no bare name of a constructor whose one field is a number, or the second such of one type. The error's place is the entry.
    NoConstructorForAtoms = "reify-no-constructor-for-atoms" in TacticRefused, EntryUnusable { entry: Quoted },
    /// `reify`: the goal is no record of data and of paths that tell each of them.
    OutsideWhatReifyTakes = "reify-goal-is-outside-its-fragment" in TacticRefused, CallIllFormed { why: Box<reify::Outside> },
    /// `reify`: the clauses of two constructors read a part of a path's right end, and neither is the more special.
    TwoClausesRead = "reify-two-clauses-read-a-term" in TacticRefused, CallIllFormed {
        both: Vec<NamedItem>,
        /// that part, unless it stands under a binder that it names
        term: Option<ShownTerm>,
    },
    /// `reify`: with what was found, the two ends of a path are not equal.
    PathDoesNotHold = "reify-path-does-not-hold" in NoProofFound, NothingFound { path: ShownTerm },
    /// `reify`: no clause reads a part of a path's right end, and it cannot be an atom.
    NothingReads = "reify-nothing-reads-a-term" in NoProofFound, NothingFound {
        term: ShownTerm,
        /// the type of expressions of which the list names no constructor; `None`: the values are given, and do not hold the term
        no_atoms_of: Option<ShownTerm>,
        /// the constructors whose clauses are not used
        not_used: Vec<NamedItem>,
        /// a constructor whose clause hands an expression to no evaluator that unfolds here
        not_evaluated: Option<NamedItem>,
        /// a look-up of atoms names a field of the goal, and is not stuck on it
        look_up_is_shut: bool,
    },
    /// `hlevel`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    LevelIsNotDetermined = "hlevel-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `hlevel`: the goal is no `IsProp T`, `IsSet T`, `Discrete T` or path, and no entry of the list ends as it does.
    GoalSaysNoLevel = "hlevel-goal-says-no-level" in TacticRefused, CallIllFormed { goal: ShownTerm },
    /// `hlevel`: no hypothesis, no entry of the list and no rule proves a part of the goal.
    NoEvidence = "hlevel-no-evidence" in NoProofFound, NothingFound {
        /// the statement that is left, under the variables that the goal binds around it
        left: ShownTerm,
        /// a rule has a premise on other terms than its goal's, and that was not at hand
        a_way_was_cut: bool,
        /// that rule, if it is an entry of the list; else it is a hypothesis
        at: Option<Box<Entry>>,
        /// `left` speaks, as it is written, of a data type that is declared with an index or a path constructor
        of_no_plain_type: bool,
    },
    /// `simp`: its rounds go on for ever, or are taken to (spec §4.13, "What goes on for ever"), by the equations that `how` names.
    GoesOnForEver = "simp-goes-on-for-ever" in RewriteUndetermined, EntryUnusable { how: Box<ForEver> },
    /// `simp`: the kernel refuses what a round of rewriting gives. The error's place is the term that the kernel blames, or else the call.
    KernelRefusesARound = "simp-kernel-refuses-a-round" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        /// the equations that were applied in the round, each once
        by: Vec<Entry>,
        gives: Gives,
        refusal: Box<KernelsRefusal>,
        line: Box<RefusedLine>,
    },
    /// `simp`: no entry of the list is an equation: none has a type that ends in a path, or in a pair of converse functions. The error's place is the list.
    ListHasNoEquation = "simp-list-has-no-equation" in RewriteNeedsPath, CallIllFormed,
    /// `search`: the mark `←` stands on an entry whose type ends in no path. The error's place is the entry, or the name of the set that brought it. (No word shows the entry.)
    MarkOnWhatEndsInNoPath = "search-mark-on-what-ends-in-no-path" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `simp`: the mark `←` stands on an entry in whose type it reads no path and no pair of converse functions. The error's place is the entry, or the name of the set that brought it.
    MarkOnNoEquation = "simp-mark-on-no-equation" in RewriteNeedsPath, EntryUnusable {
        entry: Box<Entry>,
        /// none, if the type has levels of the entry's own
        its_type: Option<ShownTerm>,
    },
    /// `simp` rewrote nothing, though parts of what it was to rewrite look like instances of equations of the list: each such equation is told with why it was not applied.
    NoEquationApplies = "simp-no-equation-applies" in RewriteNoOccurrence, NothingFound { none: Box<NoneApplied> },
    /// `simp` rewrote nothing: no part of what it was to rewrite looks like an instance of an equation of the list.
    NoInstance = "simp-no-instance" in RewriteNoOccurrence, NothingFound { looked: Box<LookedIn> },
    /// `search` found no proof, and met no bound: a deeper search would find nothing either.
    NoProof = "search-no-proof" in NoProofFound, NothingFound { searched: Box<Searched> },
    /// `search` found no proof, and not every way was tried: it stopped at a bound.
    NoProofWithinItsBounds = "search-no-proof-within-its-bounds" in NoProofFound, BoundMet { met: Met, searched: Box<Searched> },
    /// `simp`: the side of an entry of the list that is to be found is a bare variable, one of the arguments that the entry leaves open, which everything fits: `simp` would apply it to its own result for
    /// ever. Two sorts of entry are passed over for it, and this is found of the first such only if the list then holds no equation: one with no mark `←` that `simp` may also fill an argument with, and one
    /// whose type ends in a pair of converse functions. Of any other it is found at once. The error's place is the list. Which side is to be found is not kept but as the mark in `entry.written`. (`rw` finds the
    /// like of its one equation: `rw-side-to-find-is-a-bare-variable`.)
    SideToFindIsABareVariable = "simp-side-to-find-is-a-bare-variable" in RewriteUndetermined, EntryUnusable { entry: Box<Entry>, entry_is: EntryIs },
    /// `simp`: what it is to rewrite is not determined yet. The elaborator's own refusal says which unknown is open.
    WhatItRewritesIsNotDetermined = "simp-what-it-rewrites-is-not-determined" in RewriteUndetermined, NotDeterminedYet { rewrites: Rewritten, refusal: HeldMessage },
}
}

antt_elab::shaped! {
/// What a round of `simp` gives.
pub enum Gives {
    /// a function from a proof of what is left to a proof of what stood, or back: a round of lemmas that end in `A ↔ B`
    AFunction,
    /// a line of types from what stood to what is left
    ALineOfTypes,
}
}

antt_elab::shaped! {
/// A line of types, or a function, that the kernel refused.
pub struct RefusedLine {
    /// its binder; none where it is shown whole
    pub beneath: Option<BinderOfALine>,
    /// its body, beneath the binder; or the whole of it
    pub shown: ShownTerm,
}
}

antt_elab::shaped! {
/// The binder of a [`RefusedLine`].
pub struct BinderOfALine {
    /// the name by which it is shown
    pub name: NamedItem,
    pub a_dimension: bool,
}
}

impl RefusedLine {
    /// Its binder after `over`, if it has one, and then what is shown.
    pub(crate) fn word(&self, over: &'static str, to: &mut Wording) {
        if let Some(binder) = &self.beneath {
            to.words(over);
            match binder.a_dimension {
                true => to.words("`(").name(&binder.name).words(" : 𝕀)`"),
                false => to.words("`").name(&binder.name).words("`"),
            };
        }
        to.words(": `").term(&self.shown).words("`");
    }
}

antt_elab::shaped! {
/// What an entry is whose side that is to be found is a bare variable ([`Finding::SideToFindIsABareVariable`]): what to do instead goes by it.
pub enum EntryIs {
    /// the bare name of a constructor, of a path
    AConstructor,
    /// the bare name of a definition, or any other term
    ADefinitionOrATerm,
    /// a lemma whose type ends in a pair of converse functions, `(A → B) × (B → A)`
    ConverseFunctions,
}
}

antt_elab::shaped! {
/// An entry of a tactic's list, or a member of a set that the list names. (Its place in the text is not kept. The tactics hold an entry's text and not its place once the list is read; and
/// a refusal that is about one entry stands at that entry.)
pub struct Entry {
    /// The entry as messages write it: its text in the list, with its mark, cut after 60 bytes. Of a set's member, which is written nowhere in the call: as the call could write it.
    pub written: Quoted,
    /// The declaration that the entry names, with its whole name and its module, if the entry is the bare name of a definition or of a constructor. `None` of any other term: an application, a
    /// variable, a `where`-bound function. It is spelled by the last part of its name, and whether a text can write that where the call stands is not asked: so `is_out_of_reach()` is never set.
    /// Go by `whole()`. The item may be private to another module, so a text that writes its whole name need not be admitted.
    pub item: Option<NamedItem>,
    /// The set that brought the entry, as its name is written in the list, cut after 60 bytes. `None` of an entry that the list writes itself, whether or not a set of the list holds it too.
    /// (A refusal that is made while the list is being read goes by what was read so far: there an entry has the set that brought it, though the list writes it further on. So it has in what `simp` finds of its
    /// list, since `simp` goes by the first mention of a name.)
    pub brought_by: Option<Quoted>,
}
}

antt_elab::shaped! {
/// The bound for which `search` did not try every way.
pub enum Met {
    /// a branch came to be as many lemmas deep as the call lets it ([`Searched::depth`]), with lemmas still to try
    Depth,
    /// the call's count was spent ([`Searched::fits`])
    Count {
        /// Where a search kept unknowns: what each way of closing a premise that holds one takes of the count. A lemma that fits takes 1.
        a_way_takes: Option<u32>,
    },
    /// neither `depth` nor `fits`: one of the later searches, the walk over the fields or a tactic that `search` asks broke off or was cut short ([`Searched::passes`] says which), or was left to a part's parts, or the call's `parts n` left a record whole
    OfALaterSearch,
    /// `grind`, which the call asked, ran on in one computation and was broken off
    ByGrind,
}
}

antt_elab::shaped! {
/// What `search` had come to when it found no proof.
pub struct Searched {
    pub goal: ShownTerm,
    /// how many lemmas deep a branch may go, in each of the searches: the call's `depth n`, or the default
    pub depth: u32,
    /// how many lemmas may fit, in each of the searches: the call's `fits n`, or the default
    pub fits: u32,
    /// the call has a list
    pub has_a_list: bool,
    /// The rules that fit the goal as it stands. A premise of each was left unproved; or, under a bound of 0, none was applied.
    pub fitting: Vec<Fitting>,
    /// those were sought, which the run for advice does
    pub sought_what_fits: bool,
    /// If none fits: the lemmas of the list that take arguments and end in the relation in which the goal ends, if they are at most three. (Not of a path.)
    pub end_alike: Vec<Entry>,
    /// the lemmas that the searches took only at listed terms, since such a term fits an argument of a record type (`omega` and `grind` get them whole)
    pub at_listed_terms: Vec<Entry>,
    /// of a goal that is itself a record or a pair: the fields of which no search found a proof, each looked for by itself
    pub fields_left_unproved: Vec<NamedItem>,
    /// the goal as it is shown shows a stuck eliminator as the call that the author wrote, where a tactic sees no call
    pub shows_a_call_that_was_read: bool,
    /// some lemma of the list is a bare name, so that one could give it its arguments
    pub lists_a_bare_name: bool,
    /// the goal, or the part of it that was left, is written as a function type, whose binders the searches have entered
    pub entered_the_goal: bool,
    /// the goal, or the part of it that was left, if the call cannot build it from its fields
    pub shut: Option<Shut>,
    /// what was tried after the first search, in the order in which it was tried
    pub passes: Vec<Pass>,
}
}

antt_elab::shaped! {
/// A rule that fits the goal of a `search`.
pub enum Fitting {
    /// a hypothesis that is a function
    Hypothesis { shown: ShownTerm },
    /// a lemma of the list or of one of its sets
    Lemma {
        entry: Entry,
        /// The lemma as a term where the call stands. `None` of a constructor, which is told as the list writes it and not as the function that it is taken for.
        shown: Option<ShownTerm>,
    },
    /// the constructor of the goal's own type, a record or a pair
    TheGoalsConstructor,
    /// the congruence of the constructor at both ends of the goal, a path
    TheConstructorsCongruence,
    /// the goal rewritten by the list's equations
    Rewriting,
}
}

antt_elab::shaped! {
/// How a search that may take only so many steps ended, if it found no proof.
pub enum Ended {
    /// it found nothing
    FoundNothing,
    /// it broke off after so many steps
    BrokeOff { after: u64 },
}
}

antt_elab::shaped! {
/// One thing that `search` tried after its first search had found nothing (spec §4.13, "`search`"), with what it came to. Each is tried only where it can add something, so a refusal lists few.
pub enum Pass {
    /// `grind`, asked because the list holds `omega`'s set
    Grind {
        /// its refusal, whole, with its own matter
        refusal: HeldMessage,
        /// the kernel has checked the values at which it says that the goal fails
        checked: bool,
    },
    /// a search in which a rule may keep an unknown: an argument that the goal does not show
    WithUnknowns,
    /// `omega`, asked at the call's own goal, since the list holds its set
    Omega { came_to: ByOmega },
    /// a search with the fields of the hypotheses and of the listed terms that are records
    WithFields {
        /// how many fields there are. With none, no search was made.
        tried: usize,
        /// It broke off after so many steps; or the search with fields and unknowns did.
        broke_off_after: Option<u64>,
        /// the first field that is a function and is not itself listed: such a one is no rule
        a_function: Option<ShownTerm>,
        not_looked_into: NotLookedInto,
    },
    /// a search with the matcher's second reading, which goes under binders; it takes no field
    UnderBinders { ended: Ended },
    /// a search with the fields and with unknowns. (If it broke off, [`Pass::WithFields`] says so.)
    WithFieldsAndUnknowns,
    /// a search in which a record or a pair is proved by its fields
    BuildingRecords { ended: Ended },
    /// a search with what the listed lemmas of one premise yield, run forward from the hypotheses, the listed terms and the fields
    Forward {
        /// how many facts they yielded
        yielded: usize,
        /// `None`: they yielded nothing, and no search was made
        ended: Option<Ended>,
        /// the walk that ran them forward stopped before it had run them all
        walk_stopped_at: Option<WalkStoppedAt>,
    },
    /// a fact that a lemma yielded forward was left out, since one look at it took too many steps
    AFactLeftOut {
        /// the first such lemma
        lemma: Entry,
    },
    /// a search in which each premise that shows an argument which the goal does not show is looked to in its turn
    EveryPremise { ended: Ended },
    /// a search in which a path between two applications of one constructor is proved by its arguments' paths
    Congruence { ended: Ended },
    /// a search in which a goal that nothing else proves is rewritten by the list's equations
    Rewriting {
        ended: Ended,
        /// the first few of the list's equations, each once
        equations: Vec<Entry>,
        /// how many more there are
        more_equations: usize,
        /// rewritings that were stopped, each kind once
        stopped: Vec<RewritingStopped>,
        /// the first few premises for want of which an equation that fits was not applied
        wanted: Vec<Wanted>,
        /// how many more there are
        more_wanted: usize,
        /// what the call's own goal was rewritten to
        rewritten_to: Option<ShownTerm>,
    },
    /// congruence closure, asked at the call's own goal
    Closure { came_to: ByTheClosure },
    /// a search for a proof of an empty type, from which any goal follows: made where something in reach is one or ends in one
    AnEmptyType { ended: Ended },
    /// each part of the goal, a record or a pair, searched for by itself, as the call's own goal is
    ItsParts { came_to: OfItsParts },
}
}

antt_elab::shaped! {
/// What came of searching for each part of a goal by itself, if that gave no proof.
pub enum OfItsParts {
    /// No proof was found of a part: the first such. Of its searches only this much is kept; `search` written at that part tells the rest.
    Left {
        /// the fields that lead from a proof of the goal to the part, from the outside in
        path: Vec<NamedItem>,
        /// the part's type
        part: ShownTerm,
        /// the bound that the part's searches met, if they met one
        met: Option<Met>,
        /// what `omega` came to at the part, if it was asked
        by_omega: Option<ByOmega>,
        /// what congruence closure came to at the part, if it was asked
        by_the_closure: Option<ByTheClosure>,
    },
    /// the steps that the parts may take together were spent
    BrokeOff {
        /// how many steps that is
        after: u64,
        /// the part that was not begun, by the fields that lead to it
        before: Vec<NamedItem>,
    },
}
}

antt_elab::shaped! {
/// What `omega` came to when `search` asked it.
pub enum ByOmega {
    /// the goal is none that it reads
    GoalIsNotRead,
    /// It found no proof. Its refusal, whole: with its own matter, an `omega::Finding`. The sentence quotes what it found, and not its advice.
    Refused { refusal: HeldMessage },
    /// it was given up after so many steps, which is what `search` gives it
    GivenUp { after: u64 },
    /// one computation in it ran on, so it was broken off
    RanToTheCeiling,
}
}

antt_elab::shaped! {
/// What congruence closure came to when `search` asked it.
pub enum ByTheClosure {
    /// The goal is no path between terms of one type, or something in it is open, or there is no equation. (No word says so.)
    NothingToGoBy,
    /// the goal's two sides are apart at the end
    DoesNotJoinTheSides {
        /// its small share of computing has left something out, so that `cc` would compute more, or the laws of constructors were broken off
        cut_short: bool,
    },
    /// the equations join the goal's sides, and the kernel takes no proof that is read off
    NoProofIsWellTyped,
}
}

antt_elab::shaped! {
/// Where the walk that runs lemmas forward stopped.
pub enum WalkStoppedAt {
    /// at the call's depth
    Depth,
    /// at its count of facts
    Count,
    /// at its count of steps
    Steps,
}
}

antt_elab::shaped! {
/// Where a `simp` that rewrote nothing has looked.
pub struct LookedIn {
    pub rewrites: Rewritten,
    /// the goal, or the hypothesis's type
    pub whole: ShownTerm,
    pub of_iff: OfIff,
}
}

antt_elab::shaped! {
/// How many of a list's equations end in `A ↔ B`. Those are tried at fewer places than the others.
pub enum OfIff {
    /// none does
    NoEquation,
    /// some do, and some do not
    SomeEquations,
    /// all do
    EveryEquation,
}
}

antt_elab::shaped! {
/// What a `simp` found where equations of its list may fit, and none was applied.
pub struct NoneApplied {
    pub looked: LookedIn,
    /// In the order in which they were met; never empty. An entry can stand here more than once: with another reason, or where it gives several equations.
    pub not_applied: Vec<NotApplied>,
    /// A definition or an axiom that the list names has fitted nothing as a lemma, and cannot be opened where the call stands either: the refusal to open it. (Told here only where an argument was not supplied. Else it is the call's refusal.)
    pub besides: Option<HeldMessage>,
}
}

antt_elab::shaped! {
/// An equation of the list that may fit a part, and was not applied.
pub struct NotApplied {
    pub entry: Entry,
    pub why: WhyNot,
}
}

antt_elab::shaped! {
/// Why an equation was not applied at a part that it may fit.
pub enum WhyNot {
    /// it would leave the part as it is written
    WouldLeaveItAsWritten,
    /// it permutes or repeats its variables, and would not make the term smaller
    WouldNotMakeItSmaller,
    /// the match does not settle one of its arguments (most often a side condition), and nothing supplies that argument
    ArgumentNotSupplied {
        /// the argument's type; `None` if that mentions a variable which is bound inside what is rewritten
        of_type: Option<ShownTerm>,
        /// the bounds that cut a search for it short, each once
        cut_short_by: Vec<BoundMet>,
        /// a numeral stood where the equation has a constructor, which `simp` does not read so
        at_a_numeral: bool,
        /// a field of a hypothesis that has the argument's type
        a_field_has_it: Option<FieldToList>,
    },
    /// neither the part nor a listed record shows one of its level parameters
    LevelNotShown,
    /// of a congruence: the part does not show one of its arguments
    ArgumentOfACongruenceNotShown,
    /// of a congruence: applied to what the part beneath it becomes, it is ill typed
    CongruenceDoesNotTakeTheResult,
    /// what stands at the part for one of its arguments could not be confirmed to have that argument's type
    ArgumentNotOfItsType,
    /// with the arguments that the list settled for it the instance is ill typed
    IllTypedAsSettled {
        /// the listed terms that settled them, as they are written, each once; perhaps none
        by: Vec<Quoted>,
    },
}
}

antt_elab::shaped! {
/// A field of a hypothesis that is a pair or a record, or of such a field. `simp` takes no hypothesis apart, but the list can name the field.
pub struct FieldToList {
    pub field: ShownTerm,
    /// how the list can write it
    pub written: Quoted,
}
}

antt_elab::shaped! {
/// The bound that cut short a search for the proof of a side condition, of `simp`'s or of `rw`'s.
pub enum BoundMet {
    /// a branch came to be `most` deep, with more still to try
    Depth { most: u32 },
    /// `most` had fitted
    Count { most: u32 },
}
}

antt_elab::shaped! {
/// How the rounds of a rewriting go on for ever (spec §4.13, "What goes on for ever"). The first two are seen: a round begins with the goal that an earlier round began with. The other two are rules of thumb: the rounds are stopped
/// without proof that they would never end.
pub enum ForEver {
    /// the equations undo one another
    UndoOneAnother {
        /// The entries whose equations were applied since the earlier round, in the order in which they were applied, each text once. There may be one only: an entry can give several equations. Of two entries whose texts are cut
        /// to the same 60 bytes only the first is here.
        entries: Vec<Entry>,
    },
    /// one equation does it alone: what it rewrites a term to computes back to that term
    ComputesBack { entry: Entry },
    /// the equation has rewritten a term to one that contains that same term, and then that copy too, `rounds` rounds in a row
    PutsItsOwnTermBack { entry: Entry, rounds: usize },
    /// what the equation rewrites a term to holds an instance of the side that it rewrites, whatever its arguments are, and it has been applied to its own result `rounds` rounds in a row
    FitsItsOwnResult { entry: Entry, rounds: usize },
}
}

antt_elab::shaped! {
/// Why the rewriting of a goal of `search`'s was stopped, and the goal left as it stood.
pub enum RewritingStopped {
    /// it had made as many rounds as one rewriting may make
    AfterItsRounds { rounds: usize },
    /// it would never end, or is taken not to
    WouldNeverEnd { why: ForEver },
}
}

antt_elab::shaped! {
/// An equation of the list fits a part of a goal, and was not applied there for want of a premise.
pub struct Wanted {
    pub equation: Entry,
    /// the goal that it fits a part of, if that is not the call's own: one that the search came to
    pub fits_a_part_of: Option<ShownTerm>,
    /// the premise of which no proof was found
    pub premise: ShownTerm,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        let entries = |to: &mut Wording, entries: &[Entry]| {
            to.list(entries, ", ", |to, entry| {
                to.words("`").quoted(&entry.written).words("`");
            });
        };
        match self {
            // (in this and the next, the kernel's reason comes first: every surface cuts a long message at its end, and the line can be long)
            Finding::AppliesOnlyWhereTheKernelRefuses {
                could_apply,
                rewrites,
                refusal,
                line,
            } => {
                to.words("`simp` could apply ");
                entries(to, could_apply);
                to.words(" in ").words(rewrites.in_words());
                to.words(" only where the kernel refuses what is rewritten (as it does where the type of something beside the place depends on the place): ");
                refusal.sentence(to);
                refusal.whose_and_then(to);
                to.words("The line of types that the kernel refused");
                line.word(", beneath ", to);
            }
            Finding::KernelRefusesARound {
                by,
                gives,
                refusal,
                line,
            } => {
                let (what, it, over) = match gives {
                    Gives::AFunction => (
                        "function, from a proof of what is left to a proof of what stood (or back, for `simp L at h`),",
                        "The function",
                        ", of ",
                    ),
                    Gives::ALineOfTypes => ("line of types", "The line", ", beneath "),
                };
                to.words("`simp`: the kernel refuses the ").words(what);
                to.words(" that rewriting by ");
                entries(to, by);
                to.words(" gives: ");
                refusal.sentence(to);
                refusal.whose_and_then(to);
                to.words(it);
                line.word(over, to);
            }
            Finding::EntryLiesOverALineThatVaries { entry } => {
                to.words("`simp` needs homogeneous paths `a ≡ b` (both ends in one type), and the entry `");
                to.quoted(&entry.written).words("` ends in a path over a line of types that varies: transport with `coe`/`com` and a line of types that you write yourself");
            }
            Finding::EntryShowsNotBothEnds { entry } => {
                to.words("`simp`: the entry `").quoted(&entry.written);
                to.words("` does not end in a path `a ≡ b` with both its ends");
            }
            Finding::GoalIsNotDetermined { refusal } => {
                to.words("`search`: ").held(refusal).words(
                    ". `search` needs the goal fully determined before it looks for a proof",
                );
            }
            Finding::LevelIsNotDetermined { refusal } => {
                to.words("`hlevel`: ")
                    .held(refusal)
                    .words(". `hlevel` needs the goal fully determined");
            }
            Finding::GoalSaysNoLevel { goal } => {
                to.words("`hlevel` proves `IsProp T`, `IsSet T`, `Discrete T`, `Dec (a ≡ b)`, a path, or a statement in which an entry of its list ends. The goal is `")
                    .term(goal)
                    .words("`");
            }
            Finding::AssumptionWaits { refusal } => {
                to.words("`assumption`: ")
                    .held(refusal)
                    .words(". `assumption` needs the goal fully determined");
            }
            Finding::ReifyWaits { refusal } => {
                to.words("`reify`: ")
                    .held(refusal)
                    .words(". `reify` waits until that is known");
            }
            Finding::NoConstructorForAtoms { entry } => {
                to.words("`reify`: `")
                    .quoted(entry)
                    .words("` is no name of a constructor for atoms, which has one field, a number; or its type has one in the list already");
            }
            Finding::OutsideWhatReifyTakes { why } => {
                to.words("`reify`: ").clause(&**why);
                to.words(". It proves a record of expressions, perhaps a list of values, and paths `run … e ≡ t`, one for each expression");
            }
            Finding::PathDoesNotHold { path } => {
                to.words("`reify`: `").term(path);
                to.words("` does not hold by `refl` with what was found");
                (to.advice_that_may_not_bear()).words("prove that path apart");
            }
            Finding::TwoClausesRead { both, term } => {
                to.words("`reify`: the evaluator's clauses for `");
                to.name(&both[0]).words("` and `").name(&both[1]);
                match term {
                    Some(term) => to.words("` both read `").term(term).words("`"),
                    None => to.words("` both read a part of the goal"),
                };
                to.words(", and neither is a special case of the other");
                to.advice_that_may_not_bear()
                    .words("keep the operations from unfolding here, or write the expression");
            }
            Finding::NothingReads {
                term,
                no_atoms_of,
                not_used,
                not_evaluated,
                look_up_is_shut,
            } => {
                to.words("`reify`: no clause of the evaluator reads `")
                    .term(term);
                match no_atoms_of {
                    None => to.words(
                        "`, and it is not among the values that could be read off for atoms",
                    ),
                    Some(ty) => (to
                        .words("`, and the list names no constructor of `")
                        .term(ty))
                    .words("` for atoms"),
                };
                for (n, constructor) in not_used.iter().enumerate() {
                    to.words(if n == 0 { reify::NOT_USED[0] } else { ", `" });
                    to.name(constructor).words("`");
                }
                if !not_used.is_empty() {
                    to.words(reify::NOT_USED[1]);
                }
                if *look_up_is_shut {
                    to.words(". The clause for atoms names a field of the goal, but is no look-up in it that computes here");
                    (to.advice_that_may_not_bear())
                        .words("the clause has to be the look-up alone; if it is, name the look-up in the `unfolding` line");
                } else if let Some(constructor) = not_evaluated {
                    to.words(". The clause for `").name(constructor);
                    to.words("` hands an expression to no evaluator that unfolds here");
                    (to.advice_that_may_not_bear())
                        .words("name that evaluator in the `unfolding` line");
                }
            }
            Finding::NotAtHand {
                left,
                also_left,
                and_more,
                fields,
                shut,
            } => {
                to.words("`assumption`: nothing at hand has the type `");
                to.term(left).words("`");
                for part in also_left {
                    to.words(", nor `").term(part).words("`");
                }
                if *and_more {
                    to.words(", nor that of some further part");
                }
                if let Some(shut) = shut {
                    to.clause(&**shut);
                }
                fields.say(to, ". ", "");
                to.advice_that_may_not_bear()
                    .words(match also_left.is_empty() {
                        true => "list a term of that type",
                        false => "list a term of each type",
                    })
                    .words(", with its arguments and levels written; to apply lemmas, or to prove a record whose later fields depend on earlier ones, call `search`");
            }
            Finding::NoEvidence {
                left,
                a_way_was_cut,
                at,
                of_no_plain_type,
            } => {
                to.words("`hlevel`: nothing proves `").term(left).words("`");
                if *of_no_plain_type {
                    to.words(
                        ". It takes no data type apart whose declaration has an index or a path constructor",
                    );
                }
                if *a_way_was_cut {
                    to.words(". Not every way was tried: ");
                    match at {
                        Some(entry) => to.words("`").quoted(&entry.written).words("`"),
                        None => to.words("a hypothesis"),
                    };
                    to.words(" has a premise on other terms than its goal's. That might lead on for ever, so the premise must be at hand: state it as a lemma, and list it");
                }
                // (what is left is to be read first)
                to.advice_that_may_not_bear().words(
                    "list a lemma or a term that proves what is left, `hlevel (lemma)`, or bind a hypothesis that does",
                );
            }
            Finding::GoesOnForEver { how } => {
                // (two of the clauses begin with the tactic's name themselves)
                if let ForEver::PutsItsOwnTermBack { .. } | ForEver::FitsItsOwnResult { .. } = **how
                {
                    to.words("`simp`: ");
                }
                to.clause(&**how);
            }
            Finding::ListHasNoEquation => {
                to.words("`simp` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`, or in a pair of converse functions `(A → B) × (B → A)`");
            }
            Finding::MarkOnWhatEndsInNoPath { .. } => {
                to.words("`←` turns an equation round, and the type of this entry ends in no path `a ≡ b`. `search` applies a lemma as it is stated; the mark counts only where it rewrites a goal by the list's equations");
            }
            Finding::MarkOnNoEquation { its_type, .. } => {
                to.words("`←` turns an equation round, and `simp` finds none in this entry's type");
                if let Some(its_type) = its_type {
                    to.words(", `").term(its_type).words("`");
                }
                to.words(". If the type hides one, state it as `a ≡ b` or `A ↔ B`, or name what hides it in an `unfolding` line; else leave the mark out");
            }
            Finding::NoEquationApplies { none } => none.word(to),
            Finding::NoInstance { looked } => {
                let whole = looked.rewrites.in_words();
                to.words("`simp` found no instance of an equation of the list ");
                if let OfIff::EveryEquation = looked.of_iff {
                    to.words("where it is tried in ").words(whole).words(" `");
                    to.term(&looked.whole).words("`");
                } else {
                    to.words("in ").words(whole).words(" `").term(&looked.whole);
                    to.words("`. `simp` looks at what that computes to: a term that the print shows may have computed away");
                }
                looked.where_an_iff_is_tried(to);
