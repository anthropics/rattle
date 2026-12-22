












                            "a chain of equations that changes type more than once"
                            "a field that is a value, and found no value for it at which it proves the later fields"
                            "an equation under a function or record type that binds a variable"
                            .quoted(lemma)
                            .words("`");
                        ""
                        ", `"
                        ", and more: "
                        ", nor "
                        ", whether `"
                        ". It knows nothing more about `"
                        ". Parts outside that: "
                        ". Up to there it found no term at which to take `",
                        "every instance of a hypothesis that holds for all values of a variable",
                        "whether `"
                        .clause(&**at);
                        .name(tactic)
                        .quoted(lemma)
                        .term(part)
                        .term(term)
                        .term(term)
                        .term(value)
                        .words("` for what is left");
                        .words("` is `")
                        .words("` was not used so far: list it with the arguments that you mean, or list another lemma; to apply it backward from the goal, try `search` with it");
                        .words("`")
                        .words("`");
                        .words("`");
                        .words("`");
                        0 => " as it is posed here, where nothing but the type is known of `",
                        _ => ", `",
                        fit_nothing,
                        Outside::DataType => "a data type with indices or path constructors",
                        Outside::GoalOverTheInterval => "a function of a dimension or of a face",
                        Outside::TypeChangesTwice => {
                        Outside::TypeNotTold => "a term whose type or parts it cannot work out",
                        Outside::UnderABinder => {
                        Outside::ValueToBeFound => {
                        to.words(if i == 0 { first } else { ", `" })
                        }
                        }
                        }
                    "list a hypothesis at its arguments, write the step by hand, or call `grind`",
                    "prove a part of the goal as a lemma of its own, with fewer hypotheses in reach",
                    (
                    (false, _) => ". It did not look into ",
                    (false, false) => "list a lemma about the terms that it did not look into",
                    (false, false) if *a_general_fact => "list a lemma about the terms that it did not look into, or the instance that you need, `grind (h a)`",
                    (false, true) => "list the instance that you need, `grind (h a)`",
                    (never_applied, ". Up to there it did not apply `"),
                    (to.advice().words("write that step by hand, and call `"))
                    (true, _) => "check the values shown by hand: change the goal if they break it, or list a lemma that rules them out",
                    (true, _) if !values => "list a lemma or a constructor that proves it, or write the proof by hand",
                    (true, false) => "",
                    (true, true) => ", and could not check its values",
                    ),
                    );
                    .name(tactic)
                    .name(tactic)
                    .name(tactic)
                    .number(*more as u64);
                    .quoted(entry)
                    .quoted(entry)
                    .term(term)
                    .term(term)
                    .term(value)
                    .words(
                    .words(" builds no proof here: it met ")
                    .words(" L)` for a value and two fields after it");
                    .words(" L, ")
                    .words("` for each other field: `(v, ")
                    .words("` is `")
                    .words("` is a lemma with variables");
                    .words("` with an equation in reach, or a clause for each case of a variable; or bind an equation that is not needed as `_`");
                    .words("`");
                    .words("`");
                    .words("`");
                    .words("list it at its arguments, or call `grind`, which looks for them");
                    .words("take a step yourself and call it on the rest: `rw e ")
                    .words(match met {
                    false => "change the statement, or bring in a hypothesis that rules out the values shown",
                    for (i, lemma) in lemmas.iter().enumerate() {
                    return;
                    return;
                    to.advice()
                    to.clause(&**it);
                    to.term(term).words("`");
                    to.words(" (lowered by this call's `steps n` or `fits n`)");
                    to.words(" of `").term(part).words("`");
                    to.words(" of `").term(part).words("`");
                    to.words(", in `").name(&it.function).words("`");
                    to.words(", so these may not break the goal: ")
                    to.words(". As far as they tell, ").clause(&**at);
                    to.words(". By the facts that it had used, ").clause(&**at);
                    to.words(". By the other facts alone, ").clause(&**at);
                    to.words(". It does not settle whether `")
                    to.words(": a premise was not proved, or the conclusion said nothing new");
                    to.words("if a hypothesis is needed at a variable that the goal binds, try `grind_qf` with only facts in its list; otherwise ");
                    to.words(if i == 0 && terms.is_empty() {
                    to.words(if i == 0 {
                    to.words(if i == 0 { ". Outside that: `" } else { ", `" })
                    to.words(if i == 0 { "`" } else { ", `" })
                    to.words(if parts.is_empty() {
                    to.words(if terms.is_empty() && equations.is_empty() {
                    to.words(match i {
                    true => "change the statement, or bring in a hypothesis that makes it hold",
                    }
                    } else {
                    } else {
                    } else {
                    } else {
                    })
                    })
                    })
                    })
                    });
                    });
                (to.words("write each value, and call `").name(tactic))
                );
                );
                .name(tactic)
                .number(*most)
                .number(self.more as u64)
                .term(term)
                .term(value)
                .words(" more terms");
                .words(" steps (`steps n` at the end of a call of `")
                .words("` = `")
                .words("` sets it, up to 12800000)"),
                .words("`");
                ];
                a_general_fact,
                at,
                at,
                count,
                count.word(to, (tactic, *too_deep), recurs.as_deref());
                equations,
                equations,
                facts_alone,
                fit_nothing,
                for (i, part) in parts.iter().enumerate() {
                for (i, term) in terms.iter().enumerate() {
                for (i, term) in terms.iter().enumerate() {
                for (i, term) in unnamed.iter().enumerate() {
                for (i, TermAt { term, value }) in equations.iter().enumerate() {
                for (lemmas, first) in unused {
                for TermAt { term, value } in equations {
                if !at.values.is_empty() {
                if !at.values.is_empty() {
                if !facts_alone {
                if !never_applied.is_empty() {
                if *a_general_fact {
                if *lowered {
                if *more > 0 {
                if let (false, Some(part)) = (values, &at.part) {
                if let (true, Some(part)) = (at.values.is_empty(), &at.part) {
                if let Some(at) = so_far {
                if let Some(it) = recurs {
                if let Some(it) = recurs {
                if let Some(lemma) = fit_nothing.first().or(never_applied.first()) {
                if values {
                let nothing = terms.is_empty() && equations.is_empty() && !a_general_fact;
                let Outside::ValueToBeFound = met else {
                let unused = [
                let values = !at.values.is_empty();
                lowered,
                met,
                never_applied,
                not_taken: _,
                not_taken: _,
                omega::has_no_kit(ticked(to, tactic), add);
                recurs,
                refusal.sentence(to);
                refusal.whose_and_then(to);
                so_far,
                tactic,
                tactic,
                terms,
                terms,
                ticked(to, &at.tactic).words(": the goal does not follow");
                ticked(to, tactic)
                ticked(to, tactic).words(" stopped at its own limit of ");
                ticked(to, tactic).words(" takes an equation either way round, so its list has no use for the mark in `")
                ticked(to, tactic).words(": ").held(refusal);
                ticked(to, tactic).words(": the proof that it wrote is not well typed: ");
                to.advice()
                to.advice()
                to.advice().words(
                to.advice().words(
                to.advice().words("list the fact that is missing, such as a lemma at its arguments; or call `grind`, which looks for one");
                to.advice().words("take the mark off");
                to.advice().words(match (nothing, terms.is_empty() && equations.is_empty()) {
                to.advice().words(match at.values.is_empty() {
                to.advice();
                to.words(" (no option changes that)")
                to.words(" from the facts alone");
                to.words(", so the goal may hold");
                to.words(". That says nothing against the goal: a step rewrites what a type beside it depends on, or takes a term at another type");
                to.words(". The hypotheses hold, and ").clause(&**at);
                to.words("`grind_qf` finds no proof");
                to.words("`grind_qf` finds no proof, but the goal may hold: it decides only first-order, simply typed facts and goals, and leaves a slow value far down in a list unread");
                to.words("`grind_qf` takes facts alone, and `")
                to.words("`grind` found no proof");
                to.words("cases inside the arithmetic (`-`, `min`, `max`, `%` and `≢` make them)")
                to.words("depth for a case split (each case and each binder around it counts)")
                to.words("depth in what it computes");
                to.words("steps for computing the goal and the hypotheses at trial values")
                to.words(match (nothing, values) {
                too_deep,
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
                });
                });
                });
                };
            Count::Arguments => to.words("arguments of a lemma"),
            Count::Arithmetic => to.words("work on numbers"),
            Count::Cases => {
            Count::Check => {
            Count::Comparisons => to.words("comparisons of terms and attempts to prove premises"),
            Count::Depth => to.words("depth in a statement"),
            Count::Instances => to.words("instances of lemmas"),
            Count::Matches => to.words("matches of lemmas against terms"),
            Count::Nesting => {
            Count::Pairs => to.words("parts compared in values that are to be equal"),
            Count::Parts => to.words("parts in one statement"),
            Count::Reach => to.words("distance from the text at which lemmas are taken"),
            Count::Records => to.words("records and pairs opened"),
            Count::Size => to.words("term size"),
            Count::Splits => {
            Count::Splits if !too_deep => to.words("case splits"),
            Count::Steps { most } => to
            Count::Terms => to.words("terms"),
            Count::Types => to.words("types looked through for statements"),
            Count::Unrolled => to.words("splits in one case, past which no list or tree is split"),
            Count::Ways => to.words("ways to fit one lemma to the terms in sight"),
            Finding::BeyondTheFragment { parts, more, at } => {
            Finding::CountMet {
            Finding::GoalFails { at, unnamed } => {
            Finding::GoalIsNotDetermined { tactic, refusal } => {
            Finding::LemmaInTheList { entry } => {
            Finding::MarkOnAnEntry { tactic, entry } => {
            Finding::NoKit { tactic, add } => {
            Finding::NotFromTheFacts {
            Finding::NotLookedInto {
            Finding::OutsideTheFragment {
            Finding::ProofIsIllTyped { tactic, refusal } => {
            let goes_on = if self.values.is_empty() { "`" } else { "`," };
            to.clause(shut);
            to.words(", and ")
            to.words(", where it asks for `").term(part).words(goes_on);
            to.words(if i == 0 { " at `" } else { ", `" })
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
        &self,
        (tactic, too_deep): (&NamedItem, bool),
        /// a hypothesis speaks of all values of a variable, and was taken at some
        /// how many more it met
        /// lemmas that the list names, of which it had taken no instance when it stopped
        /// others that it names, of which it had applied no instance
        /// pairs of terms of a recursive type, of which only induction tells whether they are equal
        /// pairs of terms of which it did not settle whether they are equal
        /// statements that bind a variable or equate what is not plain data, and terms that hold code, have a dependent type or were too slow to read
        /// terms that it read as unknowns
        /// terms whose meaning no listed lemma gives
        /// the `use` line that brings them
        /// the call is `grind_qf`'s, or was made as one to its end
        /// the call's `steps n` or `fits n` has lowered the limit
        /// values at which the goal fails by the facts that it had used
        /// values at which the goal fails by the other facts
        /// variables that the text can't write, such as the result of a recursive call: only their types are known
        /// with `Nesting`: a function in which it nests, if one is known
        /// with `Splits`: what was met is how deep a split stands in cases and binders, not how many were made
        a_general_fact: bool,
        add: Box<antt_elab::message::Import>,
        at: Box<FailsAt>,
        at: Box<FailsAt>,
        at: Box<FailsAt>,
        at: Box<FailsAt>,
        by.and_then(|it| it.as_a::<Finding>()),
        count: Count,
        equations: Vec<TermAt>,
        equations: Vec<TermAt>,
        facts_alone: bool,
        fit_nothing: Vec<Quoted>,
        for (i, TermAt { term, value }) in self.values.iter().enumerate() {
        if let Some(part) = &self.part {
        if let Some(shut) = &self.shut {
        if self.more > 0 {
        lowered: bool,
        match self {
        match self {
        met: Outside,
        more: usize,
        never_applied: Vec<Quoted>,
        not_taken: Box<NotTaken>,
        not_taken: Box<NotTaken>,
        parts: Vec<ShownTerm>,
        recurs: Option<&Recurs>,
        recurs: Option<Box<Recurs>>,
        so_far: Option<Box<FailsAt>>,
        Some(Finding::NotLookedInto { at, .. } | Finding::CountMet { so_far: Some(at), .. }) if at.shut.is_some()
        tactic: NamedItem,
        tactic: NamedItem,
        tactic: NamedItem,
        terms: Vec<ShownTerm>,
        terms: Vec<ShownTerm>,
        to.words("the goal fails");
        to: &'w mut Wording,
        too_deep: bool,
        unnamed: Vec<ShownTerm>,
        }
        }
        }
        }
        }
        }
    )
    ) -> &'w mut Wording {
    /// a chain of equations that changes type more than once
    /// a data type with indices or path constructors
    /// a field of the goal that is a value, where no value that was tried proves the later fields
    /// a function of a dimension, of a cofibration or of a face's proof
    /// a term whose type or parts it cannot work out
    /// an equation under a function or record type that binds a variable
    /// case splits
    /// comparisons of terms that differ only in code that is not looked into, and attempts to prove premises as goals of their own
    /// how deep a computation nests
    /// how deep a statement is taken apart
    /// how far from the text, or from the goal, a lemma is taken
    /// how many more terms have a value
    /// instances of lemmas
    /// It found no proof. Any values that it shows may not respect what it did not look into: no counterexample.
    /// It met a form of which it can build no proof.
    /// It stopped at a limit of its own.
    /// No proof was found, and something in sight is outside the fragment that `grind_qf` decides: the goal may hold.
    /// records and pairs opened
    /// terms in sight
    /// that part, if the call cannot build it from its fields, and the values are not checked
    /// the arguments of a function that is read as a lemma
    /// The call does not have the theorems of the `nat` extension, from which the tactic builds its proofs.
    /// the cases of `-`, `min`, `max`, `%` and `≢` inside the arithmetic
    /// the first few hypotheses, or fields of such, that it read as lemmas
    /// The goal does not follow from the facts alone: it fails at these values, if nothing more is known of the terms that are named.
    /// The goal is not determined yet. The elaborator's own refusal says which unknown is open.
    /// The kernel has checked that the hypotheses hold, and the goal fails, at closed values for all the variables: these, among others.
    /// The kernel refuses the proof that was written: a step rewrites what a type beside it depends on, or takes a term at another type.
    /// The list of `grind_qf` names a lemma, which it takes at no term.
    /// The mark `←` stands on an entry.
    /// the pairs of parts that are gone through in two values that are to be equal
    /// the part of the goal that was to be proved; none where it is too long to show
    /// the parts of one statement
    /// the size of a term that is written into the proof
    /// the steps for computing the goal and the hypotheses at trial values
    /// the steps that the call may take
    /// the terms split on in one case, past which no term of a recursive type is split on
    /// the times that a lemma's key is held against a term
    /// the types that are read to see whether they are statements
    /// the ways in which one lemma's key fits the terms in sight
    /// the work of the solver for numbers
    /// which found them
    Arguments,
    Arithmetic,
    BeyondTheFragment = "grind-qf-beyond-the-fragment" in TacticRefused, NothingFound {
    Cases,
    Check,
    Comparisons,
    CountMet = "grind-count-met" in TacticRefused, BoundMet {
    DataType,
    Depth,
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    GoalFails = "grind-goal-fails" in NoProofFound, NothingFound {
    GoalIsNotDetermined = "grind-goal-is-not-determined" in CannotInfer, NotDeterminedYet { tactic: NamedItem, refusal: HeldMessage },
    GoalOverTheInterval,
    Instances,
    LemmaInTheList = "grind-qf-lemma-in-the-list" in TacticRefused, EntryUnusable { entry: Quoted },
    let by = refusal.message().matter().and_then(|it| it.by_a_tactic());
    MarkOnAnEntry = "grind-mark-on-an-entry" in TacticRefused, EntryUnusable { tactic: NamedItem, entry: Quoted },
    matches!(
    Matches,
    Nesting,
    NoKit = "grind-has-no-kit" in TacticRefused, CallIllFormed {
    NotFromTheFacts = "grind-qf-not-from-the-facts" in NoProofFound, NothingFound {
    NotLookedInto = "grind-not-looked-into" in NoProofFound, NothingFound {
    OutsideTheFragment = "grind-outside-the-fragment" in TacticRefused, NothingFound {
    Pairs,
    Parts,
    ProofIsIllTyped = "grind-proof-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt { tactic: NamedItem, refusal: Box<KernelsRefusal> },
    pub hypotheses: Vec<Quoted>,
    pub more: usize,
    pub part: Option<ShownTerm>,
    pub shut: Option<Shut>,
    pub tactic: NamedItem,
    pub term: ShownTerm,
    pub value: ShownTerm,
    pub values: Vec<TermAt>,
    pub(crate) fn word<'w>(
    Reach,
    Records,
    Size,
    Splits,
    Steps { most: u64 },
    Terms,
    to.words("`").name(tactic).words("`")
    TypeChangesTwice,
    TypeNotTold,
    Types,
    UnderABinder,
    Unrolled,
    ValueToBeFound,
    Ways,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `grind` finds, as data and in words.
/// A count of `grind`'s.
/// A form that is outside what `grind` builds proofs of.
/// A term and the value that it is taken to have; or the two sides of an equation.
/// Values at which the goal fails.
/// What `grind`'s own code finds. `tactic`: `grind`, or `grind_qf`, which runs the same code on facts alone.
/// What had no instance in the first search.
/// Whether `refusal` is `grind`'s, and has [`FailsAt::shut`].
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
impl Count {
impl Worded for FailsAt {
impl Worded for Finding {
pub enum Count {
pub enum Finding of a tactic {
pub enum Outside {
pub struct FailsAt {
pub struct NotTaken {
pub struct TermAt {
pub(crate) fn tells_of_a_private_field(refusal: &HeldMessage) -> bool {
pub(crate) fn ticked<'w>(to: &'w mut Wording, tactic: &NamedItem) -> &'w mut Wording {
use antt_elab::matter::any_tactic::Recurs;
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
