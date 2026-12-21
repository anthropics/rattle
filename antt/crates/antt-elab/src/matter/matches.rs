// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the refusals of a match share (the matches specification, 18.2 and 18.3): the structs and the small enums that ride on their findings, the words that those have in common, and
//! [`CODES`], the list of the codes. The findings themselves lie in their kinds' homes, beside this file; most have `of` for their first field.
//!
//! A field's name is promised as a code is (18.3, rule C, 4). A field may be added. A form's name, the name of a variant of one of the small enums here, may still change, with a notice: it is
//! not promised as a code is (docs/elaborator/codes/README.md).

use super::reason::Reason;
use super::{NamedItem, Quoted, ShownTerm};
use crate::span::Span;

pub(super) use super::matches_words::{
    hangs_on, in_the_case, stuck, the_sides_are_one, what_it_hangs_on, where_it_arose,
};

shaped! {
/// Of which match a refusal is: every finding's first field, boxed. Whether a refusal is a match's is asked of [`super::Matter::of_a_match`], and never of a code's first letters.
pub struct Of {
    /// `f p̄` as it stood where the premise failed
    pub label: Skeleton,
    /// Which form of text the match is. Section 18.2 of the matches specification calls this field `form`, a name that the JSON keeps for itself ([`super::may_name_a_field`]).
    pub written_as: Form,
}
}
shaped! {
/// The three forms of text that are a match (the matches specification, sections 4, 12, 13).
pub enum Form {
    /// a function's clauses
    Clauses,
    /// an `elim` expression
    LocalElim,
    /// the statement of a clause
    Statement,
}
}
shaped! {
/// A label as a clause's left-hand side (the matches specification, 3.5, 4.8). It is FLAT: a pattern nests as deep as its author likes, and no type here nests with it, so that every walk over one is a loop.
pub struct Skeleton {
    /// The function, as a clause that stands where its clauses stand writes it before its arguments: `f`, `◌+◌`, and `(x)` where the bare word would be read as a part of an operator's name. None at
    /// an `elim` expression. SPELLED ONLY: it has no whole name here, since a `where` function is no item of its module, and whether the function is one is not known where a refusal is
    /// made.
    pub head: Option<NamedItem>,
    /// Whether the function's name is an operator's that is sure to be read in operator form there: `a + b`.
    pub operator: bool,
    /// how many arguments there are, the implicit ones counted (a missing case of an `elim` can leave out the implicit binders that the form opens)
    pub arguments: u32,
    /// The places IN PREORDER: each argument, and after a place that has parts, its parts, each again followed by its own.
    pub places: Vec<SkeletonPlace>,
}
}
shaped! {
/// A case that no clause covers (the matches specification, 4.8), as the clause that is to be written for it.
pub struct Missing {
    /// the clause's left-hand side; of an `elim` expression, the case's pattern
    pub case: Skeleton,
    /// An argument of that case, as `case` names it, whose type has no constructor that fits there: `elim y [ ]` will do for the clause's body. None: an absurd split was tried of each variable
    /// that `case` can name, and none is admitted.
    pub empty: Option<NamedItem>,
    /// For a case missing from a clause or case whose whole body is `elim y [ ]`: the index in `case.places` of the pattern for `y`. None if no place is `y`'s.
    pub split: Option<u32>,
}
}
shaped! {
/// An argument's place in a [`Skeleton`].
pub struct SkeletonPlace {
    /// at an implicit argument or field, its binder's name: it is written `{x = …}`
    pub implicit: Option<NamedItem>,
    /// what stands there
    pub holds: SkeletonHolds,
}
}
shaped! {
/// What stands at a place of a [`Skeleton`].
pub enum SkeletonHolds {
    /// a live variable; no name where no pattern names it
    Variable { name: Option<NamedItem> },
    /// A split put `c Δc` there (the matches specification, 5.1): so many of the places that follow are its fields. In a missing case it may be a definition marked `pattern`, and those places its arguments. `constructor` is spelled as a PATTERN at that place of the text writes it: `(x)`, `D.c`. `operator`: its name is an
    /// operator's that is sure to be read in operator form there.
    Con { constructor: NamedItem, parts: u32, operator: bool },
    /// an opening put a tuple there (the matches specification, 8.1): so many of the places that follow are its components
    Tuple { parts: u32 },
    /// an opening put a record there that takes no tuple pattern: one of the places that follow for each label
    Record { labels: Vec<NamedItem> },
    /// a dimension
    Dimension { name: Option<NamedItem> },
    /// the equations decided it: a clause writes a blank there
    Decided { value: ShownTerm },
}
}
shaped! {
/// What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).
pub struct ComparedAt {
    /// the two values
    pub sides: Sides,
    /// the type at which they were compared; none where two types were
    pub ty: Option<ShownTerm>,
    /// The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by
    /// their signatures alone. Empty at any other comparison.
    pub reason: Reason,
}
}
shaped! {
/// The two sides of a [`ComparedAt`].
pub enum Sides {
    /// the text at the span gives one, and its surroundings demand the other
    Demanded { expected: ShownTerm, actual: ShownTerm },
    /// neither is the expected one
    EitherWay { one: ShownTerm, other: ShownTerm },
}
}
shaped! {
/// An entry of the state.
pub struct Entry {
    /// as the message's terms show it; none where nothing can name it
    pub name: Option<NamedItem>,
    /// none at a cube, and where the crate told no more of the entry than its variable
    pub ty: Option<ShownTerm>,
    /// what kind of entry it is
    pub kind: EntryKind,
    /// where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand
    pub stands: Option<Stands>,
}
}
shaped! {
/// Where an entry of the state stands in the patterns of the function's clauses (the matches specification, 11.1).
pub struct Stands {
    /// which argument of the function, from 1, the implicit ones counted
    pub argument: u32,
    /// Whether it is that argument whole, which the signature declares. Otherwise it is a part of it: a field of a constructor pattern, a component of a tuple.
    pub whole: bool,
    /// Whether the entry's name is one that a clause of the text writes at that place. Otherwise it is the signature's or a declaration's name for it, or is made up.
    pub named_in_the_text: bool,
    /// Where the text has a variable and the match has taken its value apart (an opening in the equations, 8.2): that variable, as the text names it.
    pub part_of: Option<NamedItem>,
}
}
shaped! {
/// What kind of entry it is.
pub enum EntryKind {
    /// a variable
    Variable,
    /// an induction hypothesis, or the record of the hypotheses at every smaller part
    Hypothesis,
    /// an equation
    Equation,
    /// a cube: dimensions with their faces
    Cube,
}
}
shaped! {
/// A value with its type.
pub struct Valued {
    /// the value
    pub value: ShownTerm,
    /// its type
    pub ty: ShownTerm,
}
}
shaped! {
/// A call of the function in a clause's body.
pub struct Call {
    /// the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4)
    /// Spelled only, as [`Skeleton::head`] is.
    pub callee: Option<NamedItem>,
    /// where the call is written
    pub at: Span,
    /// the call as it is written
    pub written: Quoted,
}
}
shaped! {
/// A clause, or a case of an `elim` expression.
pub struct Clause {
    /// the whole clause, or the whole case
    pub at: Span,
    /// from 1, as a reader counts
    pub number: u32,
}
}
shaped! {
/// An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).
pub struct Equation {
    /// T
    pub ty: ShownTerm,
    /// v, the side of the constructor's declared target
    pub target: ShownTerm,
    /// u, the side of the type that is matched on
    pub scrutinee: ShownTerm,
    /// the index position that it descends from, from 1
    pub index: u32,
    /// where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none
    pub path: Option<Vec<TargetStep>>,
}
}
shaped! {
/// A place in a constructor's declared target (the matches specification, 3.6).
pub struct TargetPlace {
    /// the index position, from 1
    pub index: u32,
    /// the way down from that index, through constructors and records
    pub path: Vec<TargetStep>,
}
}
shaped! {
/// A step of a [`TargetPlace`].
pub enum TargetStep {
    /// a field of a constructor, from 1
    Con { constructor: NamedItem, field: u32 },
    /// a record's field, by its name
    Field { name: NamedItem },
}
}
shaped! {
/// A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.
pub struct Hypothesis {
    /// the name by which the refusal's terms show it
    pub shown_as: NamedItem,
    /// what it is a hypothesis of
    pub what: HypothesisOf,
}
}
shaped! {
/// What a [`Hypothesis`] is one of.
pub enum HypothesisOf {
    /// of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known
    Field { field: Option<ShownTerm> },
    /// The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes.
    Record,
}
}
shaped! {
/// A place in the patterns (the matches specification, 11.1): an argument of the function, and a path down through its pattern.
pub struct PatPlace {
    /// which argument, from 1, the implicit ones counted
    pub argument: u32,
    /// the way down from that argument, through its pattern; empty: the argument itself
    pub path: Vec<PatStep>,
}
}
shaped! {
/// A step of a [`PatPlace`].
pub enum PatStep {
    /// a field of a constructor pattern
    Con {
        /// the constructor
        constructor: NamedItem,
        /// among all that the constructor declares, its implicit fields counted, and then its dimensions; from 1
        field: u32,
        /// how a pattern writes that field
        written: WrittenAs,
    },
    /// a component of a tuple pattern, from 1
    Tuple { component: u32 },
    /// a field of a record's pattern, whose label is not its place
    Field { field: NamedItem },
}
}
shaped! {
/// How a pattern writes a field of a constructor.
pub enum WrittenAs {
    /// without braces: which, from 1, among the explicit fields and then the dimensions
    Nth { nth: u32 },
    /// in braces, by its name: it is an implicit field
    Named { name: NamedItem },
}
}
shaped! {
/// What is told where a type or a value was to depend on nothing from a certain variable on (to "live before" it), and does depend on something there (the matches specification, section 6).
pub struct NotBefore {
    /// whether the type or the value was asked about
    pub asked_of: TypeOrValue,
    /// the value and its copy at fresh variables
    pub compared: ComparedAt,
    /// the variable that it was to live before
    pub before: Entry,
    /// the rule that asked
    pub asked: Asked,
    /// On what it hangs. Sought in the second run of a refused declaration (the matches specification, 18.2): none until then, and none where nothing was found.
    pub hangs_on: Option<HangsOn>,
}
}
shaped! {
/// The last entry after `before` that a value or a type depends on, so that it does not live before `before` ([`NotBefore`]).
pub struct HangsOn {
    /// the entry
    pub entry: Entry,
    /// The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it.
    pub typed_over_before: bool,
}
}
shaped! {
/// Whether the type or the value was asked about.
pub enum TypeOrValue {
    /// the type
    Type,
    /// the value
    Value,
}
}
shaped! {
/// Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).
pub struct Asked {
    /// the rule
    pub rule: Rule,
    /// the premise
    pub premise: Premise,
}
}
shaped! {
/// A rule of the specification, by the step's name.
pub enum Rule {
    /// the initial state (the matches specification, 3.8)
    Root,
    /// the choice of a column (the matches specification, 4.5)
    Column,
    /// a pattern at an indirect slot (the matches specification, 4.7)
    IndirectSlot,
    /// a split (the matches specification, 5.1)
    Split,
    /// an absurd split (the matches specification, 4.8)
    AbsurdSplit,
    /// an opening at a tuple pattern (the matches specification, 8.1)
    Opening,
    /// One element (the matches specification, 7.1)
    OneElement,
    /// Record (the matches specification, 7.2)
    Record,
    /// Refute (the matches specification, 7.4)
    Refute,
    /// Field (the matches specification, 7.5)
    Field,
    /// Binder (the matches specification, 7.6)
    Binder,
    /// Heads (the matches specification, 7.7)
    Heads,
    /// a leaf (the matches specification, 9.7)
    Leaf,
    /// the lowering (the matches specification, section 9)
    Lowering,
    /// the search for recursion nodes (the matches specification, 11.3)
    Search,
    /// what a node generalizes (the matches specification, 11.5)
    Reach,
    /// `ind y` (the matches specification, 11.6)
    Ind,
    /// `rec y` (the matches specification, 11.7)
    Rec,
    /// how a call is served (the matches specification, 11.8)
    Call,
    /// functions declared together (the matches specification, 11.9)
    Mutual,
    /// the `elim` expression (the matches specification, section 12)
    LocalElim,
    /// the statement of a clause (the matches specification, section 13)
    Statement,
    /// a split after a cube (the matches specification, 14.4)
    InsideACube,
    /// the face check (the matches specification, 14.5)
    Face,
    /// an absurd subtree (the matches specification, 14.6)
    AbsurdSubtree,
}
}
shaped! {
/// A premise of a rule, by what it asks.
pub enum Premise {
    /// the rule's guard (the matches specification, 7.0)
    Guard,
    /// the head form of a type (the matches specification, 2.2)
    TypeHead,
    /// the head form of the type that an `elim [ … ]` is checked against (the matches specification, 12.2)
    GoalHead,
    /// the head form of a value (the matches specification, 2.3)
    ValueHead,
    /// the goal is a Kan type (the matches specification, 15.4)
    GoalSort,
    /// the sort of an entry's type (the matches specification, 15.1)
    EntrySort,
    /// no cube with a face is crossed (the matches specification, 14.4)
    Wall,
    /// the type of what stays lives before the variable in hand (the matches specification, 15.2)
    Stays,
    /// the type of what the step leaves out lives before the solved variable (the matches specification, 6.3)
    LeftOut,
    /// the equation's type lives before the solved variable (the matches specification, 7.5, 7.6)
    Type,
    /// the other side lives before the solved variable (the matches specification, 7.5, 7.6)
    OtherSide,
    /// the parameters live before the reach (the matches specification, 11.5)
    Parameters,
    /// an index is read down (the matches specification, 11.5)
    Index,
    /// a conversion (the matches specification, 2.4)
    Conversion,
    /// the witness (the matches specification, 17.2)
    Witness,
    /// a declaration is read (the matches specification, 19.5)
    Declared,
    /// a state is carried through a substitution (the matches specification, 7.9)
    Carrying,
    /// a term is built (the matches specification, 19.6)
    Emission,
    /// a clause's body is read (the matches specification, 9.7)
    Body,
    /// an invariant of the state (the matches specification, 3.9)
    Invariant,
}
}
shaped! {
/// Where an equation arose.
pub enum Arose {
    /// in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4)
    Case,
    /// where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7)
    RecNode,
    /// out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2)
    Opening { path: Vec<NamedItem> },
}
}
shaped! {
/// A side of an [`Equation`].
pub enum Side {
    /// the side of the constructor's declared type
    Target,
    /// the side of the type that is matched on
    Scrutinee,
}
}
shaped! {
/// A part of a side of an equation that may compute further.
pub struct FreePart {
    /// the part
    pub term: ShownTerm,
    /// why it may compute further, as far as its head says
    pub by: MayComputeBy,
