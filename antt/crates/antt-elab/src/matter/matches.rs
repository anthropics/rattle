










                && (name.as_ref()).is_some_and(|name| name.spelled() == variable.spelled())
                *name = None;
                parts: parts.len() as u32,
            && let SkeletonHolds::Decided { .. } = place.holds
            ..self.clone()
            holds: SkeletonHolds::Variable { name },
            if let SkeletonHolds::Variable { name } = &mut place.holds
            implicit: None,
            next += 1;
            None => SkeletonHolds::Tuple {
            owed += self.places[next].holds.parts() as usize;
            owed -= 1;
            place.holds = SkeletonHolds::Variable { name: Some(name) };
            reason,
            return;
            return;
            Some(labels) => SkeletonHolds::Record { labels },
            {
            }
            },
        &mut self,
        (k < self.arguments).then(|| self.places.get(at)).flatten()
        /// among all that the constructor declares, its implicit fields counted, and then its dimensions; from 1
        /// every clause writes a constructor there, and at an earlier argument too, which is matched first; else: some clause writes none there
        /// has not one element or that this has not yet been sought.
        /// how a pattern writes that field
        /// The argument's type has one element, so what the call writes there converts with the variable. Sought in the second run of a refused declaration (the matches specification, 18.2): `false` means either that it
        /// the call
        /// the constructor
        /// the place
        /// why it would have to be
        blanked
        Box::new(ComparedAt {
        call: Call,
        closed_by: ClosedBy,
        constructor: NamedItem,
        field: u32,
        for place in &mut blanked.places {
        if let Some(place) = self.places.get_mut(at)
        in_every_clause: bool,
        labels: Option<Vec<NamedItem>>,
        let (mut owed, mut next) = (1_usize, at);
        let at = (0..k).fold(0, |at, _| self.after(at));
        let at = (0..k).fold(0, |at, _| self.after(at));
        let components = parts.into_iter().map(|name| SkeletonPlace {
        let holds_it = |place: &SkeletonPlace| matches!(&place.holds, SkeletonHolds::Variable { name: Some(name) } if name.spelled() == variable.spelled());
        let k = n.checked_sub(1)?;
        let mut blanked = self.clone();
        let Some(at) = self.places.iter().position(holds_it) else {
        let Some(k) = n.checked_sub(1).filter(|k| *k < self.arguments) else {
        next
        one_element: bool,
        parts: Vec<Option<NamedItem>>,
        place: PatPlace,
        self.places.splice(at + 1..at + 1, components);
        self.places[at].holds = match labels {
        variable: &NamedItem,
        while owed > 0 && next < self.places.len() {
        written: WrittenAs,
        {
        }
        }
        }
        })
        });
        };
        };
        };
    "clause-binds-too-few-dimensions",
    "implicit-named-again",
    "match-argument-at-a-pretype-depends-on-what-is-matched-on",
    "match-argument-of-a-call-is-at-no-record-type",
    "match-blank-of-a-hypothesis-undecided",
    "match-call-beside-a-dimension-or-an-argument-at-a-pretype",
    "match-call-changes-an-argument-that-the-recursion-keeps",
    "match-call-lacks-the-constructor-of-the-pattern",
    "match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps",
    "match-call-too-deep-for-its-type",
    "match-clause-covers-nothing",
    "match-clause-does-not-hold-by-computation",
    "match-clauses-differ-in-their-number-of-patterns",
    "match-constructor-arity",
    "match-constructor-of-two-types",
    "match-constructor-pattern-at-a-decided-value",
    "match-elim-with-no-cases-is-missing-a-case",
    "match-equation-changes-the-type-of-an-argument-at-a-pretype",
    "match-equation-of-a-call-fails",
    "match-equation-sides-are-the-same",
    "match-equation-solves-a-field-by-what-stands-after-it",
    "match-equation-solves-a-variable-by-what-stands-after-it",
    "match-equation-solves-across-a-dimension-with-faces",
    "match-face-not-met",
    "match-goal-has-no-argument-to-match-on",
    "match-goal-is-a-pretype",
    "match-goal-is-no-function",
    "match-hypothesis-named-in-a-clause",
    "match-hypothesis-of-no-recursive-field",
    "match-hypothesis-on-a-nested-pattern",
    "match-hypothesis-where-no-motive-is-written",
    "match-implicit-field-named-out-of-order",
    "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
    "match-internal-derived-definition-wanting",
    "match-internal-first-stop-asked-for-with-none",
    "match-internal-no-witness-found",
    "match-internal-rejected-by-the-kernel",
    "match-internal-state-breaks-an-invariant",
    "match-internal-statement-and-term-differ-at-a-clauses-body",
    "match-internal-statement-and-tree-differ-on-a-case",
    "match-internal-value-ill-typed-at-a-judgment",
    "match-internal-witness-differs-from-its-value",
    "match-internal-witness-names-what-it-avoids",
    "match-missing-case",
    "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
    "match-mutual-function-has-no-argument-to-recurse-on",
    "match-mutual-functions-differ-in-level-arguments",
    "match-mutual-functions-differ-in-parameters",
    "match-mutual-functions-differ-in-the-kind-of-a-parameter",
    "match-mutual-functions-recurse-on-unrelated-types",
    "match-name-bound-twice",
    "match-needs-derived-definitions-that-were-not-admitted",
    "match-needs-what-is-still-open",
    "match-no-case-for-a-constructor-under-a-written-motive",
    "match-no-choice-of-arguments-serves-the-calls",
    "match-no-expected-type",
    "match-no-step-solves-the-equation",
    "match-no-such-implicit-field",
    "match-not-exact-split",
    "match-not-structural",
    "match-on-no-data-type",
    "match-overlap",
    "match-parameter-depends-on-what-the-recursion-generalizes",
    "match-pattern-at-a-dimension",
    "match-pattern-at-a-pretype",
    "match-proof-among-the-arguments",
    "match-records-pattern-at-no-record",
    "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
    "match-side-of-an-equation-at-a-record-type-may-become-a-variable",
    "match-solving-an-equation-leaves-behind-what-depends-on-it",
    "match-split-inside-a-cube",
    "match-tuple-pattern-at-no-record",
    "match-type-of-an-equation-depends-on-what-it-solves",
    "match-unreachable-clause",
    "match-wrong-constructor",
    "mutual-functions-in-different-universes",
    "pattern-at-no-function-type",
    "tuple-pattern-of-another-length",
    ) {
    /// `f p̄` as it stood where the premise failed
    /// `ind y` (the matches specification, 11.6)
    /// `rec y` (the matches specification, 11.7)
    /// `Y.ap_c`
    /// `Y.Below`
    /// `Y.no_confusion`
    /// `Y.rec_below`
    /// a call that counts writes something other than the argument's own variable at this place
    /// a clause's body is read (the matches specification, 9.7)
    /// a coercion
    /// a component of a tuple pattern, from 1
    /// a component of one
    /// a composition
    /// a conversion (the matches specification, 2.4)
    /// a cube: dimensions with their faces
    /// a cubical subtype
    /// a cycle at no live variable (the matches specification, 7.4)
    /// a data type
    /// a declaration is read (the matches specification, 19.5)
    /// a declared record
    /// a definition that does not unfold here: it computes where that is unfolded; the finding's `reason` says what to do about it
    /// a definition that stands by its signature alone, since it, or its `mutual` block, has holes: it computes once they are filled
    /// a dimension
    /// a dimension argument of the declared type
    /// a field of a constructor pattern
    /// a field of a constructor, from 1
    /// a field of a record's pattern, whose label is not its place
    /// a function type
    /// a function's clauses
    /// a goal that is an extension type, for whose dimensions the clauses write patterns
    /// a head constructor on each side, at a type with path constructors (the matches specification, 14.7)
    /// a leaf (the matches specification, 9.7)
    /// a live variable of the match
    /// a live variable; no name where no pattern names it
    /// a path constructor
    /// a path constructor's case
    /// a path or extension type
    /// a pattern at an indirect slot (the matches specification, 4.7)
    /// a point constructor
    /// a record type with no name: a `×` type
    /// a record's field, by its name
    /// a recursion on it would have to be the function's first match, and is not
    /// a recursive field, bare or applied
    /// a split (the matches specification, 5.1)
    /// a split after a cube (the matches specification, 14.4)
    /// A split put `c Δc` there (the matches specification, 5.1): so many of the places that follow are its fields. In a missing case it may be a definition marked `pattern`, and those places its arguments. `constructor` is spelled as a PATTERN at that place of the text writes it: `(x)`, `D.c`. `operator`: its name is an
    /// a state is carried through a substitution (the matches specification, 7.9)
    /// a term is built (the matches specification, 19.6)
    /// a universe
    /// a variable
    /// a variable that is bound outside the match: it computes at other values of that variable
    /// an `elim` expression
    /// an `elim` expression. SPELLED ONLY: it has no whole name here, since a `where` function is no item of its module, and whether the function is one is not known where a refusal is
    /// an absurd split (the matches specification, 4.8)
    /// an absurd subtree (the matches specification, 14.6)
    /// An argument of that case, as `case` names it, whose type has no constructor that fits there: `elim y [ ]` will do for the clause's body. None: an absurd split was tried of each variable
    /// an equation
    /// an index is read down (the matches specification, 11.5)
    /// an index of the type of the argument that is recursed on names it
    /// an induction hypothesis, or the record of the hypotheses at every smaller part
    /// an invariant of the state (the matches specification, 3.9)
    /// an opening at a tuple pattern (the matches specification, 8.1)
    /// an opening put a record there that takes no tuple pattern: one of the places that follow for each label
    /// an opening put a tuple there (the matches specification, 8.1): so many of the places that follow are its components
    /// another former
    /// anything else
    /// as the message's terms show it; none where nothing can name it
    /// at an implicit argument or field, its binder's name: it is written `{x = …}`
    /// Binder (the matches specification, 7.6)
    /// every pair of arguments between which it gets smaller
    /// every slot's value has its slot's type
    /// Field (the matches specification, 7.5)
    /// For a case missing from a clause or case whose whole body is `elim y [ ]`: the index in `case.places` of the pattern for `y`. None if no place is `y`'s.
    /// from 1, as a reader counts
    /// functions declared together (the matches specification, 11.9)
    /// Heads (the matches specification, 7.7)
    /// how a call is served (the matches specification, 11.8)
    /// how many arguments there are, the implicit ones counted (a missing case of an `elim` can leave out the implicit binders that the form opens)
    /// if the function that is called never calls the caller: the cut that puts it first
    /// in a block of functions the recursion generalizes all that stands before the argument that is recursed on (the matches specification, 11.9)
    /// in braces, by its name: it is an implicit field
    /// in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4)
    /// it calls another function of the block than that one
    /// it is not the variable that is matched on at that point, and its type supports no recursion deeper than one constructor
    /// its argument is a proper part of the pattern
    /// its argument is the pattern again
    /// its type
    /// its type is no data type
    /// its type is no data type, or is stuck
    /// made.
    /// neither
    /// neither is the expected one
    /// no clause of the function writes a constructor there
    /// no cube with a face is crossed (the matches specification, 14.4)
    /// no value names a variable that has left
    /// none at a cube, and where the crate told no more of the entry than its variable
    /// none of these is seen at its head
    /// none: it is stuck
    /// of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known
    /// On what it hangs. Sought in the second run of a refused declaration (the matches specification, 18.2): none until then, and none where nothing was found.
    /// One element (the matches specification, 7.1)
    /// one head constructor on both sides, of an indexed family, which is not invertible (the matches specification, 7.3)
    /// operator's that is sure to be read in operator form there.
    /// out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2)
    /// Puts a tuple of variables, or a record of them with `labels`, under the names `parts` (none: no name), at the place that holds the variable `variable`. Nothing, where no place holds it.
    /// Record (the matches specification, 7.2)
    /// Refute (the matches specification, 7.4)
    /// Spelled only, as [`Skeleton::head`] is.
    /// T
    /// that `case` can name, and none is admitted.
    /// the `elim` expression (the matches specification, section 12)
    /// the argument of the function in whose clause the call stands, from 1, the implicit ones counted
    /// the argument of the function that is called, counted likewise
    /// the call
    /// the call as it is written
    /// the choice of a column (the matches specification, 4.5)
    /// the clause's left-hand side; of an `elim` expression, the case's pattern
    /// The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by
    /// the context is a well-typed telescope, and the goal a type over it
    /// the entry
    /// The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it.
    /// the equation's type lives before the solved variable (the matches specification, 7.5, 7.6)
    /// the equations decided it: a clause writes a blank there
    /// the face check (the matches specification, 14.5)
    /// the function in whose clause it stands
    /// the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4)
    /// The function, as a clause that stands where its clauses stand writes it before its arguments: `f`, `◌+◌`, and `(x)` where the bare word would be read as a part of an operator's name. None at
    /// the functions that can be declared first: none of them calls one of `then`. In both lists functions that call each other stand together, after the others that they call.
    /// the goal is a Kan type (the matches specification, 15.4)
    /// the goal's own boundary
    /// the head form of a type (the matches specification, 2.2)
    /// the head form of a value (the matches specification, 2.3)
    /// the head form of its type: a `×` type, or a declared record
    /// the head form of the type that an `elim [ … ]` is checked against (the matches specification, 12.2)
    /// the host that declared the type asked for no derived definitions
    /// the index position that it descends from, from 1
    /// the index position, from 1
    /// the initial state (the matches specification, 3.8)
    /// the lowering (the matches specification, section 9)
    /// The n-th argument, from 1, is shown under `name`, where the equations have decided its value: a clause that writes a name there writes the name still. Nothing, where it holds anything else.
    /// the name by which the refusal's terms show it
    /// the other functions
    /// the other side lives before the solved variable (the matches specification, 7.5, 7.6)
    /// the parameters live before the reach (the matches specification, 11.5)
    /// the parameters of the type of the argument that is recursed on
    /// the part
    /// the place
    /// The place of the n-th argument, from 1, as all the data here count.
    /// The places IN PREORDER: each argument, and after a place that has parts, its parts, each again followed by its own.
    /// The position after the place at `at` and all that stands beneath it.
    /// the premise
    /// The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes.
    /// the rule
    /// the rule that asked
    /// the rule's guard (the matches specification, 7.0)
    /// The same with `_` where it holds the variable `variable`: for an advice, which is printed before the sentence that says what a name that antt has made up stands for.
    /// The same with this reason.
    /// the search for recursion nodes (the matches specification, 11.3)
    /// the side of the constructor's declared type
    /// the side of the type that is matched on
    /// the sides convert (the matches specification, 7.10)
    /// the solution of Field or Binder
    /// the sort of an entry's type (the matches specification, 15.1)
    /// the state's order is the order in which the term binds
    /// the statement of a clause
    /// the statement of a clause (the matches specification, section 13)
    /// the text at the span gives one, and its surroundings demand the other
    /// the two sides are one variable, or one component of one: deletion, which is not taken (the matches specification, 7.10)
    /// the two values
    /// the type
    /// the type at which they were compared; none where two types were
    /// the type has a path constructor
    /// the type has an index
    /// the type of an argument at a pretype
    /// the type of what a step leaves out
    /// the type of what stays lives before the variable in hand (the matches specification, 15.2)
    /// the type of what the step leaves out lives before the solved variable (the matches specification, 6.3)
    /// the type stands in a `mutual` block
    /// the value
    /// the value
    /// the value and its copy at fresh variables
    /// the variable
    /// the variable that it was to live before
    /// the way down from that argument, through its pattern; empty: the argument itself
    /// the way down from that index, through constructors and records
    /// the whole clause, or the whole case
    /// the witness (the matches specification, 17.2)
    /// their signatures alone. Empty at any other comparison.
    /// u, the side of the type that is matched on
    /// v, the side of the constructor's declared target
    /// what a node generalizes (the matches specification, 11.5)
    /// what it is a hypothesis of
    /// what kind of entry it is
    /// what stands there
    /// what the call does there
    /// where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand
    /// Where the call gets smaller there: another call that neither does so nor passes its pattern again, so that no recursion there serves both. Sought in the second run of a refused declaration.
    /// where the call is written
    /// where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7)
    /// Where the text has a variable and the match has taken its value apart (an opening in the equations, 8.2): that variable, as the text names it.
    /// where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none
    /// Whether it is that argument whole, which the signature declares. Otherwise it is a part of it: a field of a constructor pattern, a component of a tuple.
    /// Whether the entry's name is one that a clause of the text writes at that place. Otherwise it is the signature's or a declaration's name for it, or is made up.
    /// Whether the function's name is an operator's that is sure to be read in operator form there: `a + b`.
    /// whether the type or the value was asked about
    /// which argument of the function, from 1, the implicit ones counted
    /// which argument, from 1, the implicit ones counted
    /// which argument, from 1, the implicit ones counted
    /// Which form of text the match is. Section 18.2 of the matches specification calls this field `form`, a name that the JSON keeps for itself ([`super::may_name_a_field`]).
    /// why it may compute further, as far as its head says
    /// why it was passed over
    /// why not
    /// why that function cannot recurse on it, if it cannot
    /// why that function cannot recurse on it, if it cannot
    /// without braces: which, from 1, among the explicit fields and then the dimensions
    AbsurdSplit,
    AbsurdSubtree,
    ADefinitionWithHoles { definition: NamedItem },
    AnOuterVariable { variable: NamedItem },
    Ap { constructor: Box<NamedItem> },
    Argument,
    ASealedDefinition { definition: NamedItem },
    Below,
    Binder,
    Block,
    Body,
    Call {
    Call,
    Carrying,
    Case,
    Clauses,
    Coercion,
    Column,
    Component,
    Composite,
    Con {
    Con { constructor: NamedItem, field: u32 },
    Con { constructor: NamedItem, parts: u32, operator: bool },
    Con,
    Constructor { constructor: Box<NamedItem> },
    Conversion,
    Cube,
    CycleAtNoLiveVariable,
    Data,
    Decided { value: ShownTerm },
    Declared,
    DeclaredRecord,
    Demanded { expected: ShownTerm, actual: ShownTerm },
    Descends,
    Dimension { name: Option<NamedItem> },
    EitherWay { one: ShownTerm, other: ShownTerm },
    Emission,
    EntrySort,
    Equation,
    Ext,
    Face,
    Field { field: NamedItem },
    Field { field: Option<ShownTerm> },
    Field { name: NamedItem },
    Field,
    Former,
    Goal,
    Goal,
    GoalHead,
    GoalSort,
    Guard,
    hangs_on, in_the_case, stuck, the_sides_are_one, what_it_hangs_on, where_it_arose,
    Heads,
    HeadsAtAnIndexedFamily,
    HeadsAtPathConstructors,
    Host,
    Hypothesis,
    Hypothesis,
    Ind,
    Index { place: TargetPlace },
    Index,
    Index,
    IndirectSlot,
    InsideACube,
    Invariant,
    Leaf,
    LeftOut,
    LeftOut,
    LocalElim,
    LocalElim,
    Lowering,
    Mutual,
    Mutual,
    Named { name: NamedItem },
    NamesWhatHasLeft,
    Neither,
    NoBelow {
    NoBelow { closed_by: ClosedBy },
    NoConfusion,
    NoConstructor,
    NoDataType,
    NoHeadForm,
    Nth { nth: u32 },
    OneElement,
    Opening { path: Vec<NamedItem> },
    Opening,
    Order,
    Other,
    OtherSide,
    Parameters,
    Parameters,
    PathCon,
    PathConstructor,
    Pi,
    pub argument: u32,
    pub argument: u32,
    pub argument: u32,
    pub arguments: u32,
    pub asked: Asked,
    pub asked_of: TypeOrValue,
    pub at: HeadKind,
    pub at: Span,
    pub at: Span,
    pub bar: Bar,
    pub barred_by: Option<Box<Call>>,
    pub before: Entry,
    pub by: MayComputeBy,
    pub call: Call,
    pub callee: Option<NamedItem>,
    pub caller: NamedItem,
    pub candidate: Entry,
    pub case: Skeleton,
    pub compared: ComparedAt,
    pub descends: Vec<Across>,
    pub does: Descent,
    pub empty: Option<NamedItem>,
    pub entry: Entry,
    pub first: Vec<NamedItem>,
    pub fn argument(&self, n: u32) -> Option<&SkeletonPlace> {
    pub from: u32,
    pub from_barred: Option<Bar>,
    pub hangs_on: Option<HangsOn>,
    pub head: Option<NamedItem>,
    pub holds: SkeletonHolds,
    pub implicit: Option<NamedItem>,
    pub index: u32,
    pub index: u32,
    pub kind: EntryKind,
    pub label: Skeleton,
    pub name: Option<NamedItem>,
    pub named_in_the_text: bool,
    pub number: u32,
    pub of_a_sibling: bool,
    pub operator: bool,
    pub part_of: Option<NamedItem>,
    pub parted: Option<Box<Cut>>,
    pub path: Option<Vec<TargetStep>>,
    pub path: Vec<PatStep>,
    pub path: Vec<TargetStep>,
    pub place: PatPlace,
    pub places: Vec<SkeletonPlace>,
    pub premise: Premise,
    pub reason: Reason,
    pub rule: Rule,
    pub scrutinee: ShownTerm,
    pub shown_as: NamedItem,
    pub sides: Sides,
    pub split: Option<u32>,
    pub stands: Option<Stands>,
    pub target: ShownTerm,
    pub term: ShownTerm,
    pub then: Vec<NamedItem>,
    pub to: u32,
    pub to_barred: Option<Bar>,
    pub ty: Option<ShownTerm>,
    pub ty: Option<ShownTerm>,
    pub ty: ShownTerm,
    pub ty: ShownTerm,
    pub typed_over_before: bool,
    pub value: ShownTerm,
    pub variable: Entry,
    pub what: HypothesisOf,
    pub whole: bool,
    pub why: PassedWhy,
    pub written: Quoted,
    pub written_as: Form,
    pub(crate) fn after(&self, at: usize) -> usize {
    pub(crate) fn because(&self, reason: Reason) -> Box<ComparedAt> {
    pub(crate) fn has_a_tuple_for(
    pub(crate) fn shows_the_decided_argument_as(&mut self, n: u32, name: NamedItem) {
    pub(crate) fn with_a_blank_for(&self, variable: &NamedItem) -> Skeleton {
    Reach,
    Rec,
    RecBelow,
    RecNode,
    Record { labels: Vec<NamedItem> },
    Record,
    Record,
    Record,
    Refute,
    Repeats,
    Root,
    Scrutinee,
    Search,
    SidesAreOne,
    SidesConvert,
    Slots,
    Solution,
    SomethingElse,
    Split,
    Statement,
    Statement,
    Stays,
    Stays,
    Stuck,
    Subtype,
    Target,
    Telescope,
    Tuple { component: u32 },
    Tuple { parts: u32 },
    Type,
    Type,
    TypeHead,
    Universe,
    Value,
    ValueHead,
    Variable { name: Option<NamedItem> },
    Variable,
    Variable,
    Wall,
    Witness,
    }
    }
    }
    }
    }
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`CODES`], the list of the codes. The findings themselves lie in their kinds' homes, beside this file; most have `of` for their first field.
//! A field's name is promised as a code is (18.3, rule C, 4). A field may be added. A form's name, the name of a variant of one of the small enums here, may still change, with a notice: it is
//! not promised as a code is (docs/elaborator/codes/README.md).
//! What the refusals of a match share (the matches specification, 18.2 and 18.3): the structs and the small enums that ride on their findings, the words that those have in common, and
/// A call in a `mutual` block, with where it gets smaller.
/// A call of the function in a clause's body.
/// A case that no clause covers (the matches specification, 4.8), as the clause that is to be written for it.
/// A clause, or a case of an `elim` expression.
/// A derived definition of a data type (the matches specification, 9.6).
/// A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.
/// A label as a clause's left-hand side (the matches specification, 3.5, 4.8). It is FLAT: a pattern nests as deep as its author likes, and no type here nests with it, so that every walk over one is a loop.
/// A part of a side of an equation that may compute further.
/// A place in a constructor's declared target (the matches specification, 3.6).
/// A place in the patterns (the matches specification, 11.1): an argument of the function, and a path down through its pattern.
/// A premise of a rule, by what it asks.
/// A rule of the specification, by the step's name.
/// A side of an [`Equation`].
/// A step of a [`PatPlace`].
/// A step of a [`TargetPlace`].
/// A value with its type.
/// A variable at a record type that an equation has solved whole.
/// A variable on which the function might have recursed, and was passed over (the matches specification, 11.3).
/// An argument at which some clause of a function of a `mutual` block writes a constructor, and on which it cannot recurse.
/// An argument's place in a [`Skeleton`].
/// An entry of the state.
/// An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).
/// Every code under which the compiler of matches tells a refusal: so that no test picks them out of a home by a prefix. Those that do not begin `match-` stood before this compiler, for the same
/// facts. Not listed: the elaborator's findings on the labels of a record's pattern, which the compiler makes as they are, with nothing of the match in them.
/// For whom a witness was wanted (the matches specification, 17.3).
/// How a `mutual` block can be cut in two, going by the calls that its clauses write.
/// How a pattern writes a field of a constructor.
/// Of which match a refusal is: every finding's first field, boxed. Whether a refusal is a match's is asked of [`super::Matter::of_a_match`], and never of a code's first letters.
/// stands (the matches specification, 11.9.1).
/// The head form of a type.
/// The head form of a value.
/// The invariants of a state (the matches specification, 3.9).
/// The kind of a face that is no earlier constructor's value (the matches specification, 14.1).
/// The last entry after `before` that a value or a type depends on, so that it does not live before `before` ([`NotBefore`]).
/// The three forms of text that are a match (the matches specification, sections 4, 12, 13).
/// The two sides of a [`ComparedAt`].
/// What a [`Hypothesis`] is one of.
/// What a call does at a place of the patterns (the matches specification, 11.2).
/// What a call does at a place.
/// What a cube came from (the matches specification, 14.1).
/// What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).
/// What is near an equation that no step solves.
/// What is told where a type or a value was to depend on nothing from a certain variable on (to "live before" it), and does depend on something there (the matches specification, section 6).
/// What kind of entry it is.
/// What stands at a place of a [`Skeleton`].
/// Where a call in a `mutual` block gets smaller: what it passes at an argument of the function that it calls is a proper part of the pattern at an argument of the function in whose clause it
/// Where an entry of the state stands in the patterns of the function's clauses (the matches specification, 11.1).
/// Where an equation arose.
/// Whether the type or the value was asked about.
/// Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).
/// Why a declaration's shape has no such derived definition (the matches specification, 18.6).
/// Why a function of a `mutual` block cannot recurse on one of its arguments, whatever the block's calls do (the matches specification, 11.9.2).
/// Why a recursion generalizes from the argument from which it does (the matches specification, 11.5).
/// Why a stuck value may compute further: what stands at its head.
/// Why it was passed over.
];
impl ComparedAt {
impl Skeleton {
pub const CODES: &[&str] = &[
pub enum Arose {
pub enum Bar {
pub enum Client {
pub enum ClosedBy {
pub enum CubeOrigin {
pub enum Derived {
pub enum Descent {
pub enum EntryKind {
pub enum FaceKind {
pub enum Form {
pub enum HeadKind {
pub enum HypothesisOf {
pub enum Invariant {
pub enum MayComputeBy {
pub enum Near {
pub enum PassedWhy {
pub enum PatStep {
pub enum Premise {
pub enum ReachStart {
pub enum Rule {
pub enum Side {
pub enum Sides {
pub enum SkeletonHolds {
pub enum TargetStep {
pub enum TypeOrValue {
pub enum ValueKind {
pub enum WrittenAs {
pub struct Across {
pub struct Asked {
pub struct Barred {
pub struct Call {
pub struct Clause {
pub struct Column {
pub struct ComparedAt {
pub struct Cut {
pub struct Entry {
pub struct Equation {
pub struct FreePart {
pub struct HangsOn {
pub struct Hypothesis {
pub struct Missing {
pub struct NotBefore {
pub struct Of {
pub struct Passed {
pub struct PatPlace {
pub struct Pulls {
pub struct Skeleton {
pub struct SkeletonPlace {
pub struct SolvedWhole {
pub struct Stands {
pub struct TargetPlace {
pub struct Valued {
pub(super) use super::matches_words::{
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
use crate::span::Span;
use super::reason::Reason;
use super::{NamedItem, Quoted, ShownTerm};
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
};
