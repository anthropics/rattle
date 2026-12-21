// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clauses that a refusal quotes after its own sentence (`elab::error::Legend`): why the solver answered "different", what each metavariable that the sentence shows stands for,
//! which variables it shows that the text cannot name, which definitions stand by their signatures alone. No kind's home: a finding of any kind may hold a [`Reason`] as a field.

use super::{MetaName, NamedItem, NotYet, Quoted, ShownLevel, Worded, Wording};
use crate::message::Place;

shaped! {
/// The clauses of a reason, in the order in which they are said. None of them is empty. The first opens with a dash, and each further one is joined by a semicolon, so that they read
/// as one passage (`Legend::then`).
pub struct Reason(pub Vec<Clause>);
}

shaped! {
/// One clause of a reason.
pub enum Clause {
    /// why the solver answered "different": a fact that no later information can change (`Elab::because`)
    WhyDifferent { why: Box<Solvers> },
    /// what the metavariables that the sentence shows stand for, and where each written `_` whose value it shows got that value (`Elab::whose_blanks`). ALL of them: the words stop
    /// at four and at three, and say how many more there are.
    WhatIsShown { shown: Vec<Shown>, decided: Vec<Decided> },
    /// the variables that the sentence's terms show and that the text cannot name where the refusal stands
    NotInScope { variables: Vec<Unnamed> },
    /// the definitions behind the refusal's terms that were admitted without their bodies, since they or their `mutual` blocks have holes: a hint that may not bear. `refused`: the body of one of them was refused
    StandBySignature {
        definitions: Vec<NamedItem>,
        refused: bool,
    },
    /// The definitions that do not unfold where the refusal was made, with what to do about each sort of them: up to four hints that may not bear, one of them on proofs that `omega` found (`Elab::shut_among`). They are
    /// those among the refusal's terms; or, where its terms were not written out, those that the declaration's text has mentioned so far.
    DoNotUnfold {
        /// those that this module may unfold, in the order in which they are told. Two that read alike (one name from two modules) are told once, and both are here
        may_be_unfolded: Vec<Shut>,
        /// the same by their whole names, in the order in which they were met: what a trial run adds to the `unfolding` line
        a_trial_unfolds: Vec<NamedItem>,
        /// the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration
        in_a_body: bool,
        /// operations of native extensions, which nobody can mark, by their modules
        native: Vec<OfAModule>,
        /// which laws to rewrite those by, if there are any
        laws: Option<NativeLaws>,
        /// those that this module may not unfold, by the modules that declare them
        barred: Vec<OfAModule>,
    },
    /// The definition that a type, or a value, waits on, which a computation has come to: a hint that may not bear (`Elab::waits_on`).
    WaitsOn {
        /// what waits on it
        of: Waits,
        definition: NamedItem,
        remedy: Remedy,
        /// this module may unfold it, so a trial run can try
        a_trial_unfolds_it: bool,
    },
    /// a stuck constant among the refusal's terms that an `unfold … in` stands for: a hint that may not bear.
    ConstantOfAForm {
        /// the constant, or the `let` by which the terms show it
        named: NamedItem,
        by_a_let: bool,
        /// the definitions that must unfold for it to compute where the refusal was made, which a trial run adds to the `unfolding` line
        waits_for: Vec<NamedItem>,
    },
    /// Another module's `abbrev` that has an `unfolding` line and does not unfold where the refusal was made, though this module may unfold all that it waits for: a hint that may not bear.
    AbbreviationWithALine {
        named: NamedItem,
        /// the definitions that must unfold for it to unfold there, which a trial run adds to the `unfolding` line
        waits_for: Vec<NamedItem>,
        /// one of those is named through this module, so the name serves only if the module passes it on as `unfoldable`
        passed_on_by: Option<NamedItem>,
        /// the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration
        in_a_body: bool,
    },
    /// What the kinds of the two types of a mismatch suggest: a hint that may not bear (`Elab::what_the_two_types_suggest`).
    OfTheseKinds { kinds: Kinds },
    /// The first argument in which the two types of a mismatch differ is, in the expected one, an implicit argument that an earlier text has decided: a hint that may not bear.
    DecidedEarlier {
        implicit: StandsFor,
        /// that text, abridged
        by: Quoted,
        /// that argument is an end of a path
        an_end: bool,
        /// that text is headed by the bare name of a constructor of a block around: its whole path
        whole: Option<Quoted>,
    },
    /// a clause that is not converted yet
    InWords { said: NotYet },
}
}

shaped! {
/// The kinds of the type that a term has and of the one that is expected of it ([`Clause::OfTheseKinds`]).
pub enum Kinds {
    /// An order between native numbers is expected; or an equation with a variable, where it or the term's own has an operation on them at an end; or `⊥`, of a term that proves an order or such an equation.
    AFactAboutNumbers {
        /// the term proves an equation, and none is expected
        an_equation_for_none: bool,
    },
    /// a function type is expected, and the term's type is none
    NoFunctionForAFunction,
    /// the term has a function type, and none is expected
    AFunctionForNone,
    /// one of the two is a path type, and the other the prelude's `Id`
    APathAndAnId,
    /// a path type is expected, and the term's type is no extension type
    NoProofForAnEquation,
    /// the term has a path type, and no extension type is expected
    AProofOfAnEquationForNone,
    /// as printed, the two are of one data type, not a built-in one, and first differ at an index where an operation on native numbers has a variable in it
    ArithmeticInAnIndex,
}
}

shaped! {
/// What waits on a definition ([`Clause::WaitsOn`]).
pub enum Waits {
    /// a type, which was wanted in head form
    AType,
    /// a value, which was wanted in head form
    AValue,
}
}

shaped! {
/// A definition that does not unfold here and that this module may unfold.
pub struct Shut {
    pub named: NamedItem,
    /// the functions of its abstract `mutual` block, itself among them, if it is one of several: the block unfolds as a whole
    pub block: Vec<NamedItem>,
}
}

shaped! {
/// Definitions of one module.
pub struct OfAModule {
    pub module: NamedItem,
    pub definitions: Vec<NamedItem>,
}
}

shaped! {
/// By which laws to rewrite what a native operation does not compute (`report::native_laws`).
pub enum NativeLaws {
    /// the set `unary_clauses` has clauses of one of the operations
    UnaryClauses,
    /// one of the operations is the native numbers', and the set has clauses of none
    OfTheNumbers,
    /// those that the operation's own module states
    OfItsModule,
}
}

shaped! {
/// What to do about one definition that does not unfold.
pub enum Remedy {
    /// name it on an `unfolding` line, or in a signature write `unfold … in`
    Unfold { in_a_body: bool },
    /// use a lemma: this module may not unfold it
    ALemma,
    /// rewrite by a native operation's laws
    Native { laws: NativeLaws },
    /// antt found no name for this file to unfold it by
    NoNameToUnfoldItBy,
    /// it can be unfolded by the name given only if that module passes it on as `unfoldable`
    IfPassedOn { by: NamedItem },
}
}

shaped! {
/// Why the solver answered "different" (spec §5.3 steps 4 to 6).
pub enum Solvers {
    /// The value of `subject` would have to mention `variable`, which it cannot see.
    OutOfScope {
        subject: Who,
        variable: NamedItem,
        /// the metavariables whose scopes narrowed the subject's by pruning: its value enters theirs
        seen_also_by: Vec<Who>,
        /// two of its uses, at different arguments, had to be equal, so it cannot use the arguments where they differed
        intersected: bool,
        /// where to write a term by hand, if one without the variable is meant
        edit: Option<Edit>,
    },
    /// The value of `subject` would have to contain itself.
    Occurs { subject: Who },
    /// The kernel refuses the only candidate for `subject`.
    CandidateRefused { subject: Who, said: NotYet },
    /// The only candidate for `subject`, a path, differs on a face from what the path's type states there.
    OffItsBoundary { subject: Who },
    /// Two universe levels have no common solution.
    Levels { one: ShownLevel, other: ShownLevel, stand_for: Vec<LevelShown> },
    /// What was found for `subject` lies in another universe than the one that is wanted.
    Universe {
        subject: Who,
        /// it is a family of types, and the universe is that of its values
        family: bool,
        wants: ShownLevel,
        has: ShownLevel,
        stand_for: Vec<LevelShown>,
    },
    /// What was found for `subject` lies in no universe.
    NoUniverse { subject: Who, family: bool, found: Sortless, hint: NotYet },
}
}

shaped! {
/// What lies in no universe.
pub enum Sortless {
    /// a pretype
    Pretype,
    /// `𝕀`
    Interval,
    /// `𝔽`
    Cofibrations,
    /// a proof sort `[φ]`
    Proofs,
}
}

shaped! {
/// A metavariable that a reason is about.
pub struct Who {
    pub stands_for: StandsFor,
    pub shown_as: MetaName,
    /// where it was introduced
    pub at: Place,
}
}

shaped! {
/// Where to write by hand what a metavariable stands for.
pub enum Edit {
    /// `{binder = …}` at that `head`
    Implicit { binder: NamedItem, head: NamedItem },
    /// `{field = …}` at that constructor
    Field { field: NamedItem, constructor: NamedItem },
    /// the term for that `_`
    Blank,
}
}

shaped! {
/// What a metavariable stands for.
pub struct StandsFor {
    /// It is what is left of that one after pruning, refining or splitting: "a part of …". Only where a sentence's metavariables are listed ([`Shown::Introduced`]): a reason
    /// of the solver's ([`Who`]) describes such a remainder by the words that were kept when it was made ([`Origin::InWords`]), and never sets this.
    pub a_part: bool,
    pub of: Origin,
}
}

shaped! {
/// Where a metavariable came from (`meta::Origin`).
pub enum Origin {
    /// a hole
    Hole,
    /// a written `_`
    Blank,
    /// a term whose type antt has not confirmed; `written`: the term, abridged, if it stands in a text
    TermThatWaits { written: Option<Quoted> },
    /// an omitted implicit argument
    Implicit { binder: NamedItem, head: NamedItem },
    /// a `where`-bound function
    WhereBound { function: NamedItem },
    /// a part of what a function or a `mutual` block was compiled to, kept as a definition of its own; `of`: the function in hand when it was made
    Compiled { of: NamedItem },
    /// an omitted implicit field of a constructor
    Field { field: NamedItem, constructor: NamedItem },
    /// one field of a record-typed metavariable that was split
    Component { field: NamedItem, of: NotYet },
    /// put into words when the metavariable was made
    InWords { said: NotYet },
}
}

shaped! {
/// A level metavariable that a sentence shows.
pub struct LevelShown {
    pub shown_as: MetaName,
    /// it has been solved since, to a compound level, and a text that is printed as recorded still writes it
    pub solved_to: Option<ShownLevel>,
    pub stands_for: NotYet,
    /// where it was introduced
    pub at: Place,
}
}

shaped! {
/// A metavariable that a sentence shows.
pub enum Shown {
    /// a `_` that the author wrote
    Blank { shown_as: MetaName, at: Place },
    /// a hole
    Hole { shown_as: MetaName, at: Place },
    /// what the elaborator introduced
    Introduced { shown_as: MetaName, stands_for: StandsFor, at: Place },
    /// a level
    Level { level: LevelShown },
}
}

shaped! {
/// A written `_` whose value is part of what the sentence shows.
pub struct Decided {
    pub blank: Place,
    /// the text at whose check it was given its value, where that is known
    pub when: Option<Stretch>,
}
}

shaped! {
/// A stretch of the text, which antt writes `3:1–3:20`.
pub struct Stretch {
    /// the whole of it
    pub whole: Place,
    /// its end, one past its last character; none for a host's ticket, which is one place
    pub end: Option<Place>,
}
}

shaped! {
/// A variable that a term shows and that the text cannot name.
pub enum Unnamed {
    /// what a nested action `(← t)` of a `do` statement gave
    GivenByAnAction { shown_as: NamedItem, action: Quoted, to_name_it: NotYet },
    /// a function whose clause is being read, which a nearer binder of its spelling hides
    HiddenFunction { shown_as: NamedItem, function: NamedItem },
    /// An induction hypothesis that no pattern has named, where antt could not show the recursive call in its place. `field`: the field whose hypothesis it is; none for the record of
    /// hypotheses by which a recursion goes more than one constructor down. `can_be_named`: a pattern can name it, `(y → hy)`, as in a case of an `elim` expression.
    InductionHypothesis { shown_as: NamedItem, field: Option<NamedItem>, can_be_named: bool },
    /// the open place of a section, `(◌⊕ b)`, for which the text has no binder
    PlaceOfASection { shown_as: NamedItem },
    /// a variable that a front end binds around its user's text, and for which no name can be written there
    NotLent { shown_as: NamedItem },
    /// what the text binds as `_`, at `at`
    BoundAsABlank { shown_as: NamedItem, at: Place },
    /// a field for which `..` stands in the record's pattern at `at`
    LeftToARest { shown_as: NamedItem, at: Place },
    /// An argument of a function defined by clauses, the `argument`-th counting from 1 and including implicit ones, that the clauses match on. It is shown where the match has not reached it yet;
    /// the clauses write patterns in its place, so the text has no name for it.
    MatchedByTheClauses { shown_as: NamedItem, argument: u32 },
    /// A variable that is shown under a name other than its own; `written`: the name as the text writes it elsewhere, for example further out, in the clause around a `where` block. No pattern passes it over.
    /// `hidden_by_a_nearer`: a nearer binder of that spelling, which the text can write, hides it here; this is checked, not assumed.
    WrittenElsewhere { shown_as: NamedItem, written: NamedItem, hidden_by_a_nearer: bool },
    /// a dimension for which the text has no binder
    Dimension { shown_as: NamedItem },
    /// any other
    Variable { shown_as: NamedItem },
}
}

impl Worded for Reason {
    fn word(&self, to: &mut Wording) {
        for (k, clause) in self.0.iter().enumerate() {
            clause.word_at(to, k == 0);
        }
    }
}

impl Reason {
    /// Says it after a clause of the finding's own that stands where a reason's first clause would: each clause is joined by a semicolon, the first too.
    pub(super) fn word_on(&self, to: &mut Wording) {
        for clause in &self.0 {
            clause.word_at(to, false);
        }
    }

    /// It begins with the solver's own reason.
    pub(super) fn begins_with_the_solvers(&self) -> bool {
        matches!(self.0.first(), Some(Clause::WhyDifferent { .. }))
    }

    /// The solver's reason, if it comes first and is that a solution lies in another universe; and the other clauses.
    pub(super) fn of_a_universe(&self) -> Option<(&Solvers, Reason)> {
        match self.0.split_first()? {
            (Clause::WhyDifferent { why }, rest) if matches!(**why, Solvers::Universe { .. }) => {
                Some((why, Reason(rest.to_vec())))
            }
            _ => None,
        }
    }

    /// If this is the solver's reason that the levels `left` and `right` cannot be made equal, either way round, and nothing more: what the level metavariables in the two stand for, which
    /// is all that it says beyond naming them. For a finding whose sentence has just shown the two, and says them once (`clauses::PairThatWaited::said_once`); what is given goes to
    /// [`where_the_levels`].
    pub(super) fn of_these_levels_alone(
        &self,
        left: &ShownLevel,
        right: &ShownLevel,
    ) -> Option<&[LevelShown]> {
        let [Clause::WhyDifferent { why }] = &self.0[..] else {
            return None;
        };
        match &**why {
            Solvers::Levels {
                one,
                other,
                stand_for,
            } if (one, other) == (left, right) || (one, other) == (right, left) => Some(stand_for),
            _ => None,
        }
    }
}

/// What `clauses` say, as parts: `Legend`'s text. No clause sets advice apart: `done`'s second value is none.
pub(crate) fn in_words(clauses: &[Clause]) -> crate::message::Parts {
    let mut to = Wording::default();
    for (k, clause) in clauses.iter().enumerate() {
        clause.word_at(&mut to, k == 0);
    }
    let (found, advice, _) = to.done();
    assert!(advice.is_none(), "a reason has set advice apart");
    let mut parts = crate::message::Parts::default();
    for part in found {
        parts.push(part);
    }
    parts
}

/// " — ", or "; " for a clause that is not the first.
fn open(to: &mut Wording, first: bool) {
    to.words(if first { " — " } else { "; " });
}

fn ticked(to: &mut Wording, item: &NamedItem) {
    to.words("`").name(item).words("`");
}

impl Clause {
    fn word_at(&self, to: &mut Wording, first: bool) {
        match self {
            Clause::WhyDifferent { why } => {
                open(to, first);
                to.clause(&**why);
            }
            Clause::WhatIsShown { shown, decided } => {
                let mut first = first;
                if !shown.is_empty() {
                    open(to, first);
                    to.words("here ");
                    first = false;
                    to.list(&shown[..shown.len().min(4)], ", ", |to, one| {
                        to.clause(one);
                    });
                    if shown.len() > 4 {
                        to.words(", and ")
                            .number(shown.len() as u64 - 4)
                            .words(" more");
                    }
                }
                // (those of the first three whose value came from one text are told together)
                let mut by_text: Vec<(&Stretch, Vec<Place>)> = Vec::new();
                for one in decided.iter().take(3) {
                    let Some(when) = &one.when else {
                        continue;
                    };
                    match by_text.iter_mut().find(|(text, _)| *text == when) {
                        Some((_, blanks)) => blanks.push(one.blank),
                        None => by_text.push((when, vec![one.blank])),
                    }
                }
                if by_text.is_empty() && decided.len() <= 3 {
                    return;
                }
                open(to, first);
                to.list(&by_text, "; ", |to, (when, blanks)| {
                    to.words("the `_` at ");
                    let (last, rest) = blanks.split_last().expect("made with one");
                    if !rest.is_empty() {
                        to.list(rest, ", ", |to, at| {
                            to.place(*at);
                        });
                        to.words(" and ");
                    }
                    to.place(*last);
                    to.words(match rest.is_empty() {
                        true => " was given its value when the text at ",
                        false => " were given their values when the text at ",
                    });
                    to.clause(*when).words(" was checked");
                });
                if decided.len() > 3 {
                    if !by_text.is_empty() {
                        to.words("; ");
                    }
                    to.words("and ")
                        .number(decided.len() as u64 - 3)
                        .words(" more `_`");
                }
            }
            Clause::NotInScope { variables } => {
                let mut first = first;
                let mut open = |to: &mut Wording| {
                    // (within the clause each sentence has its own dash: only the first gives way to the semicolon)
                    open(to, first);
                    first = true;
                };
                for one in variables {
                    if let Unnamed::GivenByAnAction {
                        shown_as,
                        action,
                        to_name_it,
                    } = one
                    {
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is what the nested action `")
                            .quoted(action)
                            .words("` gave, which has no name in the text: to give it one, ")
                            .not_yet(to_name_it);
                    }
                }
                for one in variables {
                    if let Unnamed::HiddenFunction { shown_as, function } = one {
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is the function ");
                        ticked(to, function);
                        to.words(", which a nearer ");
                        ticked(to, function);
                        to.words(" hides here, so what is shown does not paste back as it stands: give the nearer one another name");
                    }
                }
                for one in variables {
                    if let Unnamed::InductionHypothesis {
                        shown_as,
                        field,
                        can_be_named,
                    } = one
                    {
                        open(to);
                        ticked(to, shown_as);
                        match (field, can_be_named) {
                            (Some(field), true) => {
                                to.words(" is the induction hypothesis of ");
                                ticked(to, field);
                                to.words(", which no pattern names, so what is shown does not paste back as it stands: name it first, `(")
                                    .name(field)
                                    .words(" → ")
                                    .name(shown_as)
                                    .words(")`");
                            }
                            (Some(field), false) => {
                                to.words(" is what the recursive call on ");
                                ticked(to, field);
                                to.words(" gives, and has no name in the text, so what is shown does not paste back as it stands: write the call in its place");
                            }
                            (None, _) => {
                                to.words(" holds what the recursion gives at the smaller parts of its argument, and has no name in the text, so what is shown does not paste back as it stands: write the recursive call for what is read out of it");
                            }
                        }
                    }
                }
                for one in variables {
                    if let Unnamed::WrittenElsewhere {
                        shown_as,
                        written,
                        hidden_by_a_nearer,
                    } = one
                    {
                        // (It opens as its siblings do. What follows is a statement: the clause stands in the finding, where nothing is told to the author to do.)
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is not in scope here, so what is shown does not paste back as it stands: it is ");
                        match hidden_by_a_nearer {
                            true => {
                                to.words("the variable that the text writes ");
                                ticked(to, written);
                                to.words(" further out, and a nearer ");
                                ticked(to, written);
                                to.words(" hides it; once the nearer one has another name, it can be written");
                            }
                            false => {
                                to.words("a variable that the text writes ");
                                ticked(to, written);
                                to.words(" elsewhere, and it cannot be named here");
                            }
                        }
                    }
                }
                let places: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::PlaceOfASection { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if !places.is_empty() {
                    open(to);
                    to.list(&places, ", ", |to, item| ticked(to, item));
                    to.words(match places.len() {
                        1 => " stands for the open place of a section, which has no name in the text, so what is shown does not paste back as it stands: to name it, write the section as a λ",
                        _ => " stand for open places of sections, which have no names in the text, so what is shown does not paste back as it stands: to name one, write its section as a λ",
                    });
                }
                let around: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::NotLent { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if !around.is_empty() {
                    open(to);
                    to.list(&around, ", ", |to, item| ticked(to, item));
                    to.words(match around.len() {
                        1 => " is not in scope here, so what is shown does not paste back as it stands: it is bound around this text, and no name for it can be written here",
                        _ => " are not in scope here, so what is shown does not paste back as it stands: they are bound around this text, and no name for them can be written here",
                    });
                }
                let blanks: Vec<(&NamedItem, Place)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::BoundAsABlank { shown_as, at } => Some((shown_as, *at)),
                        _ => None,
                    })
                    .collect();
                if let Some((last, rest)) = blanks.split_last() {
                    open(to);
                    to.list(&blanks, ", ", |to, (item, _)| ticked(to, item));
                    to.words(match rest.is_empty() {
                        true => " is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at ",
                        false => " are not in scope here, so what is shown does not paste back as it stands: the text binds them as `_`, at ",
                    });
                    if !rest.is_empty() {
                        to.list(rest, ", ", |to, (_, at)| {
                            to.place(*at);
                        });
                        to.words(" and ");
                    }
                    to.place(last.1);
                    to.words(match rest.is_empty() {
                        true => "; write a name there first",
                        false => "; write names there first",
                    });
                }
                let left_out: Vec<(&NamedItem, Place)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::LeftToARest { shown_as, at } => Some((shown_as, *at)),
                        _ => None,
                    })
                    .collect();
                if let Some((_, at)) = left_out.first() {
                    open(to);
                    to.list(&left_out, ", ", |to, (item, _)| ticked(to, item));
                    to.words(match left_out.len() {
                        1 => " is not in scope here, so what is shown does not paste back as it stands: it is a field that `..` leaves out of the pattern at ",
                        _ => " are not in scope here, so what is shown does not paste back as it stands: they are fields that a `..` leaves out, the first of the pattern at ",
                    });
                    to.place(*at).words(
                        "; name such a field there first, or, if it is private, bind a name for the whole record",
                    );
                }
                let matched: Vec<(&NamedItem, u32)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::MatchedByTheClauses { shown_as, argument } => {
                            Some((shown_as, *argument))
                        }
                        _ => None,
                    })
                    .collect();
                if !matched.is_empty() {
                    open(to);
                    to.list(&matched, "; ", |to, (item, argument)| {
                        ticked(to, item);
                        to.words(" stands for argument ")
                            .number(u64::from(*argument))
                            .words(", which the clauses match");
                    });
                    to.words(match matched.len() {
                        1 => ": it has no name in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in its place",
                        _ => ": they have no names in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in the place of each",
                    });
                }
                let dimensions: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::Dimension { shown_as } => Some(shown_as),
