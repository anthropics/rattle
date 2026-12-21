// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `CannotInfer`: something stands where its type, or what it stands for, cannot be read off what is known there.

use super::clauses::{BinderSort, FirstOpen, Open, Undetermined};
use super::matches::{Asked, Call, Of, SkeletonPlace, Valued};
use super::reason::Reason;
use super::{DeclaredSyntax, MetaName, NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in CannotInfer {
    /// Whether a face of a type agrees with the earlier faces where they overlap rests on a comparison that still waits when the last face has been read.
    AgreementOfFacesWaits = "agreement-of-faces-waits" {
        /// what the comparison waits for; none: antt knows of nothing
        waits_for: Option<Box<Undetermined>>,
    },
    /// A name comes by an import whose arguments a host's `let` lists, and these are too few, or their check waits.
    ArgumentsOfAnImportAreNotThere = "arguments-of-an-import-are-not-there",
    /// A bare hole stands where a type is synthesized.
    BareHoleWhereNoTypeIsKnown = "bare-hole-where-no-type-is-known",
    /// `_` stands where a dimension, a cofibration or a proof is wanted.
    BlankForABinderSort = "blank-for-a-binder-sort" { wanted: BinderSort },
    /// `_` stands where a dimension is read.
    BlankForADimension = "blank-for-a-dimension",
    /// `_` stands where a type is synthesized.
    BlankWhereNoTypeIsKnown = "blank-where-no-type-is-known",
    /// A constructor that does not state its own type here is checked against a type that is not determined yet.
    ConstructorAtAnOpenType = "constructor-at-an-open-type" {
        constructor: NamedItem,
        why: StatesNoType,
        undetermined: Box<Undetermined>,
        /// how each of those that share the name is written so that it alone is meant; none, if the name is not shared
        each: Vec<NamedItem>,
    },
    /// A constructor that cannot state its own type stands where none is expected: several data types declare it, or its data type has parameters, levels or indices.
    ConstructorNeedsItsType = "constructor-needs-its-type" {
        constructor: NamedItem,
        /// as in [`Finding::ConstructorAtAnOpenType`]
        each: Vec<NamedItem>,
    },
    /// A dimension variable stands where a term's type is synthesized.
    DimensionWhereATermIsRead = "dimension-where-a-term-is-read",
    /// `[ ]` stands where a type is read.
    EmptySystemAsAType = "empty-system-as-a-type",
    /// An implicit binder `{x}` of a λ stands where no implicit position of the signature is open: antt has bound it already, or the signature has none there.
    ImplicitBinderAnswersNothing = "implicit-binder-answers-nothing" { written: NamedItem },
    /// A blank stands in a written level at a place where antt infers none.
    LevelLeftBlank = "level-left-blank",
    /// `(r → h)` in a case of an `elim [ … ]` names the hypothesis of a field, and the field's type does not decide an implicit argument that the `elim` opens: `h` is a call of the `elim`'s own
    /// function, with a blank at every such argument (the matches specification, 12.2, 12.4).
    MatchBlankOfAHypothesisUndecided = "match-blank-of-a-hypothesis-undecided" {
        of: Box<Of>,
        /// the name, as the call that the text lists for it
        call: Box<Call>,
        /// which argument of the `elim`'s function, from 1, the implicit ones counted: the first of those that the `elim` opens whose blank is still open
        argument: u32,
        /// the field, with its type
        field: Box<Valued>,
        /// the type that the `elim` gives what it matches on, with the blanks in it
        wanted: ShownTerm,
    },
    /// An `elim` has a motive for each type of a `mutual` block, and the name in a case's pattern stands for constructors of two of them (the matches specification, 12.1).
    MatchConstructorOfTwoTypes = "match-constructor-of-two-types" {
        of: Box<Of>,
        /// the two constructors, as a pattern can write each
        constructors: Vec<NamedItem>,
        /// their data types, in the same order
        data_types: Vec<NamedItem>,
    },
    /// An `elim` with no written motive stands where no type is expected of it (the matches specification, 12.2, 12.3).
    MatchNoExpectedType = "match-no-expected-type" {
        of: Box<Of>,
    },
    /// The match has to look into a type or a value that is still a metavariable or a hole, and nothing is left that could decide it (the matches specification, 2.11, 16.5).
    MatchNeedsWhatIsStillOpen = "match-needs-what-is-still-open" {
        of: Box<Of>,
        /// the metavariable or the hole that it needs; none where it is a level's, or is not found
        open: Option<Box<WaitedFor>>,
        /// the level metavariable that it needs, where it is one
        level: Option<Box<WaitedForALevel>>,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Box<Asked>,
        /// what the match has to look into
        values: Vec<Valued>,
        /// In an `elim` expression, where `values` holds the form's own function type, which nobody wrote: the part of the written text that the match has to look into. None in a function by clauses, and
        /// where it is not found.
        in_an_elim: Option<Box<LooksInto>>,
    },
    /// An implicit binder `{y}` of a λ stands at a run of the signature's implicit positions, and names none of them, nor any further on.
    NamesNoImplicitOfTheSignature = "names-no-implicit-of-the-signature" {
        written: NamedItem,
        /// the implicit positions of the run that begins here
        here: Vec<NamedItem>,
    },
    /// A form that states no type of its own stands where none is known.
    NoTypeIsKnownHere = "no-type-is-known-here" { of: CheckedOnly },
    /// Something in the term that an `open` line of a `where` block opens is not determined by that term, which is read once, where the line stands.
    NotDeterminedByTheOpenedValue = "not-determined-by-the-opened-value" { open: Box<FirstOpen> },
    /// Something in the body of a `where`-bound function is not determined by the `where` block itself. The function is made a definition of its own before the right-hand side that
    /// uses it is read.
    NotDeterminedByTheWhereBlock = "not-determined-by-the-where-block" {
        function: NamedItem,
        open: Box<FirstOpen>,
        /// the first comparisons that wait for it
        tried: Vec<NotYet>,
    },
    /// A numeral is checked against a type that is not determined yet.
    NumeralAtAnOpenType = "numeral-at-an-open-type" {
        digits: Quoted,
        /// the innermost variable that the text can name whose type is the same undetermined one
        variable: Option<NamedItem>,
        undetermined: Box<Undetermined>,
    },
    /// The value of an `open` line in a `where` block is of one record in one branch of a disjunction, and of another in another.
    OpenOfTwoRecords = "open-of-two-records",
    /// A path constructor stands short of its fields or dimensions where no type is expected, and has no function type to state.
    PathConstructorShortOfItsDimensions = "path-constructor-short-of-its-dimensions" {
        constructor: NamedItem,
        dimensions: usize,
        /// its explicit fields
        explicit_fields: usize,
        /// the explicit arguments that are written
        written: usize,
    },
    /// A record's pattern binds at a type that is not determined yet.
    PatternOfARecordAtAnOpenType = "pattern-of-a-record-at-an-open-type" { undetermined: Box<Undetermined> },
    /// A quoted text is checked against a type that is not determined yet.
    QuotedTextAtAnOpenType = "quoted-text-at-an-open-type" {
        /// the text, with its quotation marks
        written: Quoted,
        /// the innermost variable that the text can name whose type is the same undetermined one
        variable: Option<NamedItem>,
        undetermined: Box<Undetermined>,
    },
    /// A section of a constructor stands where no type is expected, and the constructor has no function form to state one by.
    SectionOfAConstructorStatesNoType = "section-of-a-constructor-states-no-type" {
        constructor: NamedItem,
        why: SectionStatesNoType,
    },
    /// A constructor that several data types declare is checked against a type that is not determined yet.
    SharedConstructorAtAnOpenType = "shared-constructor-at-an-open-type" {
        constructor: NamedItem,
        undetermined: Box<Undetermined>,
        /// as in [`Finding::ConstructorAtAnOpenType`]
        each: Vec<NamedItem>,
    },
    /// A tactic's name stands by itself where a term is read. (antt's scope checker refuses this itself; another front end can build it.)
    TacticAsATerm = "tactic-as-a-term" { tactic: NamedItem },
    /// A call that is only ever checked stands where nothing supplies a type, and has as many arguments as the tactic's one way of being called without a word.
    TacticAtItsFullArityHasNoGoal = "tactic-at-its-full-arity-has-no-goal" {
        tactic: NamedItem,
        takes: usize,
    },
    /// A call that is only ever checked stands where nothing supplies a type; it gives an option, which ends it, and has fewer arguments than the longest way of calling the tactic without a word.
    TacticCallEndedByAnOptionHasNoGoal = "tactic-call-ended-by-an-option-has-no-goal" {
        tactic: NamedItem,
        /// those that the call gives, in the order written
        options: Vec<GivenOption>,
        took: usize,
        /// what follows the name in that longest way
        longest: DeclaredSyntax,
    },
    /// A call that is only ever checked stands where nothing supplies a type, and could have taken fewer of the items after it.
    TacticThatCouldTakeFewerHasNoGoal = "tactic-that-could-take-fewer-has-no-goal" {
        tactic: NamedItem,
        took: usize,
        /// what follows the name in the longest way of calling the tactic without a word that takes fewer: empty, if that takes nothing. antt's own message does not show it
        shorter: DeclaredSyntax,
    },
    /// A call that is only ever checked stands where nothing supplies a type, and could have taken more of the items after it, and no fewer: so it is not given too many.
    TacticThatCouldTakeMoreHasNoGoal = "tactic-that-could-take-more-has-no-goal" {
        tactic: NamedItem,
        took: usize,
    },
    /// A call that is only ever checked stands where nothing supplies a type, and has no argument.
    TacticWithNoArgumentHasNoGoal = "tactic-with-no-argument-has-no-goal" { tactic: NamedItem },
    /// Whether what a `tcoe` moves has the type at which the line begins is not determined yet.
    TcoeMayBeginElsewhere = "tcoe-may-begin-elsewhere" {
        actual: ShownTerm,
        /// where the line begins, at the indices of what is moved
        expected: ShownTerm,
        reason: Reason,
    },
    /// A tuple pattern binds at a type that is not determined yet, and something may still decide it.
    TuplePatternAtAnOpenType = "tuple-pattern-at-an-open-type" { undetermined: Box<Undetermined> },
    /// A check that waited has been made, and the term that it gave occurs in its own type.
    TypeDependsOnTheTermItself = "type-depends-on-the-term-itself",
    /// The kernel is to be asked about a term in the middle of a declaration, and the term mentions something that is not determined yet. A tactic's finding often holds this refusal.
    TermForTheKernelMentionsSomethingOpen = "term-for-the-kernel-mentions-something-open" {
        /// what the term is
        what: Box<NotYet>,
        mentions: Box<Mentioned>,
    },
    /// The type of a `where`-bound function mentions something that is not determined where the type stands. The function is lifted over the variables of `outer`, the
    /// definition whose `where` block it stands in, before its body is read.
    TypeOfAWhereFunctionMentionsSomethingOpen = "type-of-a-where-function-mentions-something-open" {
        function: NamedItem,
        outer: NamedItem,
        mentions: Box<FirstOpen>,
        decided_by: Box<NotYet>,
    },
    /// An `unfold … in` is made a constant of its own, and its type, what it mentions of its context or what follows `in` is not determined.
    UnfoldInMentionsSomethingOpen = "unfold-in-mentions-something-open" { mentions: FirstOpen, decided_by: NotYet },
    /// A term stands where a type is read, and its own type is a metavariable: whether it is a type is not determined yet.
    WhetherItIsAType = "whether-it-is-a-type" { term: ShownTerm, sort: Box<Open> },
}
}

shaped! {
/// The first thing that a term mentions and that is not determined yet.
pub enum Mentioned {
    /// a term whose check waits
    ATermThatWaits { undetermined: Undetermined },
    /// a hole
    AHole { which: Open },
    /// any other metavariable
    AMetavariable { which: Open, decided_by: NotYet },
    /// A level.
    ALevel {
        which: FirstOpen,
        /// the metavariable that the level belongs to, if any: a type that was refined, or a hole
        a_part_of: Option<Open>,
        decided_by: NotYet,
    },
}
}

shaped! {
/// Why a constructor states no type of its own where it stands.
pub enum StatesNoType {
    /// several data types declare it
    SeveralDeclareIt,
    /// it is not applied to exactly its fields and dimensions
    NotExactlyApplied,
}
}

shaped! {
/// Why a section of a constructor states no type of its own.
pub enum SectionStatesNoType {
    /// several data types in scope have a constructor of this name
    SeveralDeclareIt,
    /// it is a path constructor
    PathConstructor,
}
}

shaped! {
/// A form that has no rule of synthesis, or none as it is written.
pub enum CheckedOnly {
    /// `unfold … in`
    Unfold,
    /// `0` or `1`
    Endpoint,
    /// a numeral
    Numeral,
    /// a quoted text
    QuotedText,
    /// a λ
    Lambda,
    /// `record {}`
    EmptyRecord,
    /// a tuple
    Tuple,
    /// `record { … }` with fields
    RecordValue,
    /// `elim` without its scrutinee or its motive
    Elim,
    /// a system
    System,
    /// `hcom`
    Hcom,
    /// `vin`
    Vin,
}
}

impl Worded for CheckedOnly {
    fn word(&self, to: &mut Wording) {
        match self {
            CheckedOnly::Unfold => to
                .words("no type is known for this `unfold … in`, and it needs one: it is checked against the type that is expected where it stands, never inferred")
                .advice()
                .words("use it where a type is known (a definition's body, an argument, under a typed `let`)"),
            CheckedOnly::Endpoint => to
                .words("`0` and `1` are the interval's endpoints where a dimension is expected and numerals where the expected type is known, and here neither is")
                .advice()
                .words("for a numeral, use it as an argument or a definition's body, or under a typed `let`"),
            CheckedOnly::Numeral => to
                .words("a numeral takes its meaning from the type expected where it stands, and none is known here")
                .advice()
                .words("use it as an argument or a definition's body, or under a typed `let`"),
            CheckedOnly::QuotedText => to
                .words("a quoted text takes its meaning from the type expected where it stands, and none is known here")
                .advice()
                .words("use it as an argument or a definition's body, or under a typed `let`"),
            CheckedOnly::Lambda => to
                .words("a λ needs a type here: it can state its own only if each binder is a name with a type, `λ (x : A). …`, and neither a binder nor the body is a dimension, a cofibration or a proof of one")
                .advice()
                .words("use a typed `let`, or give the enclosing definition a signature"),
            CheckedOnly::EmptyRecord => to
                .words("`record {}` is the record type with no field and also its one value, and nothing here says which is meant")
                .advice()
                .words("use a typed `let`"),
            CheckedOnly::Tuple | CheckedOnly::RecordValue => to
                .words("a tuple or record literal needs a type here")
                .advice()
                .words("use a typed `let`"),
            CheckedOnly::Elim => to
                .words("`elim` needs its type here — it is checked against the type expected, and inferred only if its scrutinee and its motive are written, `elim e as P [ … ]`")
                .advice()
                .words("use it where a type is known (a definition body, an argument, under a typed `let`)"),
            CheckedOnly::System | CheckedOnly::Hcom => to
                .words("a system or `hcom` is checked against a type, which nothing here supplies")
                .advice()
                .words("give the enclosing definition a signature or use a typed `let`"),
            CheckedOnly::Vin => to
                .words("`vin` is checked against a V type, which nothing here supplies")
                .advice()
                .words("give the enclosing definition a signature"),
        };
    }
}

/// What a literal at an open type advises beside what decides the type, up to what to do with the literal itself.
fn or_a_type_for_the_variable(to: &mut Wording, variable: &Option<NamedItem>) {
    if let Some(x) = variable {
        to.words("write a type for `")
            .name(x)
            .words("`, whose type is this same undetermined one (`λ (")
            .name(x)
            .words(" : …). …` where a λ binds it, or `let ")
            .name(x)
            .words(" : … = ")
            .name(x)
            .words(" in …`), or ");
    }
}

shaped! {
/// An option as a call of a tactic gives it: `depth 7`.
pub struct GivenOption {
    pub word: DeclaredSyntax,
    pub number: u64,
}
}

impl Worded for GivenOption {
    fn word(&self, to: &mut Wording) {
        to.declared(&self.word).words(" ").number(self.number);
    }
}

/// How the five refusals of a call that has no goal begin.
fn has_no_goal(to: &mut Wording, tactic: &NamedItem) {
    to.words("`").name(tactic).words(
        "` can only be checked against a known type, and nothing at this position supplies one",
    );
}

/// Where a call has no type to be checked against.
const WHERE_A_CALL_HAS_NONE: &str =
    " (as the head of an application, or as the value of a `let` with no type, it has none)";

/// The advice to bind a call that has arguments in a typed `let`.
fn bind_it(to: &mut Wording, tactic: &NamedItem) {
    to.words("bind it with a typed `let x : T = ")
        .name(tactic)
        .words(" … in …`");
}

shaped! {
/// The level metavariable that a match needs to know.
pub struct WaitedForALevel {
    pub shown_as: MetaName,
    /// what decides it: what to write
    pub decided_by: NotYet,
    /// whose it is, and where it was introduced: the clause after the sentence
    pub reason: Reason,
}
}

shaped! {
/// What of its text an `elim` expression that waits has to look into.
pub enum LooksInto {
    /// the type that is expected of an `elim [ … ]` with no scrutinee: it is stuck on what is open
    TheExpectedType,
    /// the type of what is matched on, the scrutinee or a part of it: it is stuck on what is open
    TheTypeOfWhatIsMatched,
    /// something else that is stuck on what is open, such as an index
    WhatIsOpen,
    /// the type of an argument of the form's own function, the first that names what is open: of what is matched on, or of an implicit argument that the form opens before it
    TheTypeOfAnArgument { ty: ShownTerm },
}
}

shaped! {
/// The metavariable or the hole that a match needs to know.
pub struct WaitedFor {
    /// it, with what decides it, and, if it stands in for a term that waits for its type, what that waits for
    pub undetermined: Undetermined,
    /// whose it is, and where it was introduced: the clause after the sentence
    pub reason: Reason,
}
}

/// Opens the advice on a constructor whose name is shared, if `each` has the ways to write one alone.
fn behind_its_type(to: &mut Wording, each: &[NamedItem]) {
    if !each.is_empty() {
        to.advice()
            .words("write it with its data type in front, `")
            .list(each, "` or `", |to, it| _ = to.name(it))
            .words("`, and its arguments after; or ");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AgreementOfFacesWaits { waits_for } => {
                to.words("whether this face agrees with the type's earlier faces where they overlap cannot be decided yet");
                if let Some(open) = waits_for {
                    to.words(": that waits for ");
                    open.which(to);
                    open.decides(to);
                }
            }
            Finding::BareHoleWhereNoTypeIsKnown => {
                to.words("nothing here says what type this hole has")
                    .advice()
                    .words("write `{! e !}` with a candidate term `e`, whose type becomes the goal, or put the hole where a type is expected: bind it by a typed `let`, `let x : A = ? in t`");
            }
            Finding::BlankForABinderSort { .. } => {
                to.words("`_` cannot stand for a dimension, a cofibration or a proof, which are never inferred")
                    .advice()
                    .words("write it");
            }
            Finding::BlankForADimension => {
                to.words("`_` cannot stand for a dimension, which is never inferred")
                    .advice()
                    .words("write `0`, `1` or an interval variable");
            }
            Finding::BlankWhereNoTypeIsKnown => {
                to.words("nothing here says what type this `_` has: it can stand only where a type is expected of it (an argument, a checked position)");
            }
            Finding::ConstructorAtAnOpenType {
                constructor,
                why,
                undetermined,
                each,
            } => {
                to.words("constructor `")
                    .name(constructor)
                    .words("` takes its type from the type expected here (")
                    .words(match why {
                        StatesNoType::SeveralDeclareIt => "several data types declare it",
                        StatesNoType::NotExactlyApplied => {
                            "it is not applied to exactly its fields and dimensions here, so it does not stand for an element of its data type"
                        }
                    })
                    .words("), which is not yet determined");
                undetermined.which_it_is(to);
