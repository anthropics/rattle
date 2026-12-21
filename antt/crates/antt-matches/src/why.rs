// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals as data (section 18): [`Why`], [`Failed`], and the small enums that ride on them.
//!
//! A match ends in one of four ways (18.1): admitted, refused, could not tell, internal; and no code
//! turns one into another. A refusal is made in two stages (18.2). The first is here: a [`Failed`],
//! made where the premise fails, whose fields are values with their types, declared things, spans
//! and small enums. It holds no `String`, and nothing here formats a sentence. The second stage, the
//! owned finding with its code and its words, is made outside this crate by one function, `owned`,
//! an exhaustive `match` on [`Why`] and on the enums nested in it.
//!
//! **One variant for each premise that can fail** (18.3). A variant is drawn from what was in hand,
//! not from what its sentence will print. Where 18.3's tables have an owned type, the variant here
//! has its twin: a `Term` is a value, a `Valued` a [`Typed`], a `Name` a declared thing or a binder,
//! a `Place` a span, a `Compared` a [`Differs`], a `Skeleton` a [`Label`].

use crate::judge::{Differs, Formed, Head, NotBefore};
use crate::sem::{
    Ask, Asked, Client, ClosedBy, Derived, FaceKind, Sem, Side, Stage, TypeHead, Typed, Types,
    ValueHead,
};
use crate::state::{CubeOrigin, Equation, Label, Nodes, Slot, TargetPlace};
use crate::stop::Stop;
use crate::text::{Call, CallId, ClauseId, FieldLabel, FunctionId, PatPlace, PatVar};

/// The first stage of a refusal (18.2): why, the label `f p̄` as it stood, the span of text, and a
/// clone of the context where it failed. It is boxed. `H` is the implementation's [`Sem::Here`].
pub struct Failed<T: Types, H>(Box<Whole<T, H>>);

/// What a [`Failed`] holds: 18.2's four, the live binders ([`Failed::among`]), where they stand
/// in the patterns ([`Failed::placed`]), which of them are hypotheses ([`Failed::with_hypotheses`]), which the proofs of
/// index equations ([`Failed::with_equations`]), and the nodes above ([`Failed::beneath`]).
type Whole<T, H> = (
    (Why<T>, Label<T>, <T as Types>::At, H),
    Option<Vec<<T as Types>::Var>>,
    Vec<Placed<T>>,
    Vec<Hypothesis<T>>,
    Vec<(<T as Types>::Var, <T as Types>::V)>,
    Option<Nodes<T>>,
);

/// A live binder with the pattern place at which it stands (11.1).
pub type Placed<T> = (<T as Types>::Var, PatPlace<T>);

/// A live binder that is a hypothesis, with what it is one of ([`Failed::with_hypotheses`]).
pub type Hypothesis<T> = (<T as Types>::Var, HypothesisOf<T>);

/// What a hypothesis is one of.
pub enum HypothesisOf<T: Types> {
    /// `h_z` of an `ind` node (11.6): of the field z, with the pattern place at which z stood, if at one. What stands there now,
    /// the refusal's label says.
    Field(Option<PatPlace<T>>),
    /// H, the `Below` argument of a `rec` node (11.7): the record of the hypotheses at every smaller part.
    Below,
}

impl<T: Types> Clone for HypothesisOf<T> {
    fn clone(&self) -> Self {
        match self {
            HypothesisOf::Field(place) => HypothesisOf::Field(place.clone()),
            HypothesisOf::Below => HypothesisOf::Below,
        }
    }
}

/// A [`Failed`] at an implementation's types.
pub type FailedOf<S> = Failed<<S as Sem>::T, <S as Sem>::Here>;

impl<T: Types, H> Failed<T, H> {
    /// Made where the premise fails.
    pub fn new(why: Why<T>, label: Label<T>, at: T::At, here: H) -> Failed<T, H> {
        Failed(Box::new((
            (why, label, at, here),
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
        )))
    }

    /// The refusal, with Δ's binders as they stood ([`crate::state::State::live`]). An implementation's
    /// context may hold more than `Γ ; Δ`: a binder that has left Δ, or the old binder of an entry that
    /// was bound again, under the same name. With this list `owned` prints in `Γ ; Δ` alone, so that the
    /// author's `z` is not shown as `z'`. For the words only.
    pub fn among(mut self, live: Vec<T::Var>) -> Failed<T, H> {
        self.0.1 = Some(live);
        self
    }

    /// What [`Failed::among`] was given; none where the refusal was made with no state in hand.
    pub fn live(&self) -> Option<&[T::Var]> {
        self.0.1.as_deref()
    }

    /// The refusal, with the pattern place of each live binder that stands at one
    /// ([`crate::state::State::places`]). By it `owned` says which argument of the function a variable is, or of
    /// which argument's pattern it is a part, and finds the name that the text gives it. A component that
    /// an opening in the equations made (8.2) has no slot in the label, and is found by this list alone.
    /// For the words only: nothing in this crate reads it.
    pub fn placed(mut self, places: Vec<Placed<T>>) -> Failed<T, H> {
        self.0.2 = places;
        self
    }

    /// What [`Failed::placed`] was given; empty where the refusal was made with no state in hand.
    pub fn places(&self) -> &[Placed<T>] {
        &self.0.2
    }

    /// The refusal, with those of the live binders that are a hypothesis of an `ind` node or the `Below` argument of a
    /// `rec` node ([`crate::state::State::hypotheses`]). A clause names none: its author writes the recursive call. Where a
    /// refusal's terms show one, `owned` says what it is, and does not advise to name it. For the words only: nothing in
    /// this crate reads it.
    pub fn with_hypotheses(mut self, hypotheses: Vec<Hypothesis<T>>) -> Failed<T, H> {
        self.0.3 = hypotheses;
        self
    }

    /// What [`Failed::with_hypotheses`] was given; empty where the refusal was made with no state in hand.
    pub fn hypotheses(&self) -> &[Hypothesis<T>] {
        &self.0.3
    }

    /// The refusal, with those of the live binders that are the proof of an index equation (3.6), each with its type
    /// ([`crate::state::State::equations`]). No text names one. Where a refusal's terms are stuck on one, `owned` can say what
    /// they come to with it put to `refl`, and does not advise to name it. For the words only: nothing in this crate reads it.
    pub fn with_equations(mut self, equations: Vec<(T::Var, T::V)>) -> Failed<T, H> {
        self.0.4 = equations;
        self
    }

    /// What [`Failed::with_equations`] was given; empty where the refusal was made with no state in hand.
    pub fn equations(&self) -> &[(T::Var, T::V)] {
        &self.0.4
    }

    /// The refusal, with the nodes above the state at which it was made. By them `owned` shows a hypothesis as the call whose value it is (20.7a). For the words
    /// only: nothing in this crate reads it.
    pub fn beneath(mut self, nodes: Nodes<T>) -> Failed<T, H> {
        self.0.5 = Some(nodes);
        self
    }

    /// What [`Failed::beneath`] was given; none where the refusal was made with no state in hand.
    pub fn nodes(&self) -> Option<&Nodes<T>> {
        self.0.5.as_ref()
    }

    /// Whether it is 4.8's missing case, be it a case of an absurd split that is not refuted. Asked in the second run of a
    /// refused declaration alone, where the match is refused already ([`crate::split::split`]): for the words only.
    pub fn is_a_missing_case(&self) -> bool {
        matches!(self.0.0.0, Why::MissingCase { .. })
    }

    /// Whether it is 14.4 (b)'s wall, at the cube of the case that put the equation: there nothing is named to be moved.
    pub(crate) fn is_at_the_cases_own_cube(&self) -> bool {
        matches!(&self.0.0.0, Why::Stuck(stuck)
            if matches!(&stuck.at, StuckAt::CrossesACube { to_move, .. } if to_move.is_empty()))
    }

    /// For `owned` (18.2); it gives back the implementation's own types.
    pub fn into_parts(self) -> (Why<T>, Label<T>, T::At, H) {
        self.0.0
    }
}

/// How a part of a match ends, if not with what it was to make: with a stop that nobody has yet
/// turned into a refusal (19.7), or with a refusal.
///
/// `Result<R, Ended>` says what 19.8's `Ask<Result<R, Failed>>` says, and lets `?` pass either on.
pub enum Ended<T: Types, H> {
    /// A judgment stopped, and the stop is on its way to a [`crate::stop::finish`].
    Stopped(Stop),
    /// The match is refused.
    Refused(Failed<T, H>),
}

impl<T: Types, H> From<Stop> for Ended<T, H> {
    fn from(stop: Stop) -> Self {
        Ended::Stopped(stop)
    }
}

impl<T: Types, H> From<Failed<T, H>> for Ended<T, H> {
    fn from(failed: Failed<T, H>) -> Self {
        Ended::Refused(failed)
    }
}

/// What every rule's function gives back: what it was to make, or how the match ended.
pub type Made<S, R> = Result<R, Ended<<S as Sem>::T, <S as Sem>::Here>>;

/// [`Made`] in the form of 19.8's signatures, for the functions that the elaborator calls.
pub fn as_asked<T: Types, H, R>(made: Result<R, Ended<T, H>>) -> Ask<Result<R, Failed<T, H>>> {
    match made {
        Ok(r) => Ok(Ok(r)),
        Err(Ended::Refused(failed)) => Ok(Err(failed)),
        Err(Ended::Stopped(stop)) => Err(stop),
    }
}

// ---------------------------------------------------------------------------------------------
// The structs of data that the variants share (18.3, "How the fields are written")
// ---------------------------------------------------------------------------------------------

/// An entry of the state, as a refusal tells it (18.2's `Entry`).
pub struct WhyEntry<T: Types> {
    /// Its binder; a cube's first dimension. `owned` has its name from this.
    pub var: T::Var,
    /// Its slot, if the text can name it.
    pub slot: Option<Slot>,
    /// Its type; a cube has none.
    pub ty: Option<T::V>,
    /// What kind of entry it is.
    pub kind: EntryKind,
}
copy_type!(WhyEntry);

/// The kind of an entry (18.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryKind {
    /// A variable.
    Variable,
    /// A hypothesis, or a `Below` argument.
    Hypothesis,
    /// An equation.
    Equation,
    /// A cube.
    Cube,
}

/// A clause, by its number and its span.
pub struct ClauseAt<T: Types> {
    /// Which.
    pub id: ClauseId,
    /// Where.
    pub at: T::At,
}
copy_type!(ClauseAt);

/// A call, by its number and its span.
pub struct CallAt<T: Types> {
    /// Which.
    pub id: CallId,
    /// Where.
    pub at: T::At,
    /// Of which function of the block: its columns are that function's, and not the caller's.
    pub of: FunctionId,
}
copy_type!(CallAt);

impl<T: Types> CallAt<T> {
    /// A call as a refusal tells it.
    pub fn of(call: &Call<T>) -> CallAt<T> {
        CallAt {
            id: call.id,
            at: call.at,
            of: call.of,
        }
    }
}

/// Why a record's pattern does not fit a record type (8.1), in the order of asking.
pub enum Misfit<T: Types> {
    /// These fields of the declared record cannot be named here, and no `..` leaves them out.
    Hidden(T::Record, Vec<T::Field>),
    /// The pattern ends in `..`, and names a field that cannot be named here.
    NamesAHiddenOne(T::Record, T::Field),
    /// A label is written twice.
    Twice(FieldLabel<T>),
    /// The type has no such field.
    NoSuchField(FieldLabel<T>),
    /// A field has no part, and no `..` stands for it.
    LeftOut(T::Field),
    /// The field takes implicit arguments, and its part is no blank.
    TakesImplicits(T::Field),
}

/// The head form of a type, as a refusal tells it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadKind {
    /// A data type.
    Data,
    /// A record type with no declaration: a × type.
    Record,
    /// A declared record.
    DeclaredRecord,
    /// A Π.
    Pi,
    /// A path or extension type.
    Ext,
    /// A universe.
    Universe,
    /// A cubical subtype.
    Subtype,
    /// Another former.
    Former,
    /// None: stuck.
    Stuck,
}

impl<T: Types> From<&TypeHead<T>> for HeadKind {
    fn from(head: &TypeHead<T>) -> HeadKind {
        match head {
            TypeHead::Data { .. } => HeadKind::Data,
            TypeHead::Record {
                declared: Some(_), ..
            } => HeadKind::DeclaredRecord,
            TypeHead::Record { declared: None, .. } => HeadKind::Record,
            TypeHead::Pi { .. } => HeadKind::Pi,
            TypeHead::Ext { .. } => HeadKind::Ext,
            TypeHead::Universe => HeadKind::Universe,
            TypeHead::Subtype => HeadKind::Subtype,
            TypeHead::Former => HeadKind::Former,
            TypeHead::Stuck => HeadKind::Stuck,
        }
    }
}

impl<T: Types> From<&Formed<T>> for HeadKind {
    fn from(head: &Formed<T>) -> HeadKind {
        match head {
            Formed::Data { .. } => HeadKind::Data,
            Formed::Record {
                declared: Some(_), ..
            } => HeadKind::DeclaredRecord,
            Formed::Record { declared: None, .. } => HeadKind::Record,
            Formed::Pi { .. } => HeadKind::Pi,
            Formed::Ext { .. } => HeadKind::Ext,
            Formed::Universe => HeadKind::Universe,
            Formed::Subtype => HeadKind::Subtype,
            Formed::Former => HeadKind::Former,
        }
    }
}

/// The head form of a value, as a refusal tells it (`NoStep`'s two sides).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueKind {
    /// A point constructor.
    Con,
    /// A path constructor.
    PathCon,
    /// A live variable of Δ.
    Variable,
    /// A component of one.
    Component,
    /// Anything else.
    Other,
}

impl<T: Types> From<&Head<T>> for ValueKind {
    fn from(head: &Head<T>) -> ValueKind {
        match head {
            Head::Con { .. } => ValueKind::Con,
            Head::Variable(_) => ValueKind::Variable,
            Head::Component { .. } => ValueKind::Component,
            Head::Other => ValueKind::Other,
        }
    }
}

impl<T: Types> From<&ValueHead<T>> for ValueKind {
    fn from(head: &ValueHead<T>) -> ValueKind {
        match head {
            ValueHead::Con { .. } => ValueKind::Con,
            ValueHead::PathCon { .. } => ValueKind::PathCon,
            ValueHead::Variable(_) => ValueKind::Variable,
            ValueHead::Component { .. } => ValueKind::Component,
            ValueHead::Other => ValueKind::Other,
        }
    }
}

/// Where an equation arose (18.3, section 7's `arose`).
pub enum Arose<T: Types> {
    /// A split's case (5.2).
    Split,
    /// A `rec` node (11.7).
    RecNode,
    /// An opening in the equations, with the component's path (8.2).
    Opening(Vec<T::Field>),
    /// A local `elim` (12.2, 12.3).
    LocalElim,
    /// The statement of a clause (13.4).
    Statement,
}

/// What is near a stuck equation: for the words only (18.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Near {
    /// The two sides are one variable, or one component of one: deletion, which is not taken
    /// (7.10). Known in the first run.
    TheSidesAreOne,
    /// A head constructor on each side, at an indexed family (7.3).
    HeadsAtAnIndexedFamily,
    /// A head constructor on each side, at a type with path constructors (14.7).
    HeadsAtPathConstructors,
    /// A cycle at no live variable of Δ (7.4).
    ACycleAtNoLiveVariable,
    /// The sides convert (7.10).
    TheSidesConvert,
}

/// What 15.6 has not designed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Undesigned {
    /// A proof `[φ]` among the binders that the match would bring into Δ (3.8): refused at the root, whether
    /// or not its face can hold, and whether or not the tree has a split. No binder is made, so there is no entry.
    Proof,
    /// 11.8, 4: a call is to be served at a recursion node whose Δᵍ holds an entry that STAYS (a variable
    /// at a pretype; a dimension that 15.3's rider keeps). `f r̄` is a function of all of Δᵍ, and the
    /// hypothesis is not: it was stated with that entry left where it stood. Told at the call's span, with
    /// the entry.
    BroughtInThatStays,
}

/// What a call does at a place (11.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Descent {
    /// It descends.
    Descends,
    /// It repeats.
    Repeats,
    /// Neither.
    Neither,
}

/// `NotStructural`'s row for a variable of the root's Δ, or a field on the path (18.3).
pub struct Column<T: Types> {
    /// The place.
    pub place: PatPlace<T>,
    /// What the call does there.
    pub does: Descent,
    /// Where it descends there: another call that does neither there. Sought in the second run.
    pub barred_by: Option<CallAt<T>>,
}

/// A recursion candidate that was passed over, with its reason (11.3, 3).
pub struct Passed<T: Types> {
    /// The candidate.
    pub candidate: WhyEntry<T>,
    /// Why.
    pub why: PassedWhy,
}

/// Why a recursion candidate was passed over (11.3, 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PassedWhy {
    /// Its type has no head form at a data type.
    NoHeadForm,
    /// It is not the node's split variable, and its type has no `Below`.
    NoBelow(ClosedBy),
}

/// Why a column of a member of a block cannot be its recursion variable, whatever the block's calls do (11.9.2, 1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bar {
    /// No clause of the member writes a constructor there.
    NoConstructor,
    /// Its type's head form is no data type's.
    NoDataType,
    /// Its type has no `Below`, and it is not the leftmost column at which every clause of the member writes a constructor.
    NoBelow {
        /// Why the type has none.
        closed_by: ClosedBy,
        /// Whether every clause writes a constructor there: then another such column stands before it.
        in_every_clause: bool,
    },
}

/// A column at which some clause of a member writes a constructor, with what bars it (11.9.2, 3).
pub struct Barred<T: Types> {
    /// The column.
    pub place: PatPlace<T>,
    /// What bars it.
    pub bar: Bar,
}

/// A pair of columns between which a call of a block descends (11.9.1).
pub struct Across<T: Types> {
    /// The caller's column.
    pub from: PatPlace<T>,
    /// What bars it, if anything does.
    pub from_barred: Option<Bar>,
    /// The callee's column, from 0.
    pub to: u32,
    /// What bars that one.
    pub to_barred: Option<Bar>,
}

/// A call of a block, with every pair of columns between which it descends (11.9.2, 3).
pub struct Pulls<T: Types> {
    /// The call.
    pub call: CallAt<T>,
    /// The member in whose clause it stands.
    pub caller: FunctionId,
    /// Where it descends. "A proper part" is read at the column's data type where that is in hand, and else at the data type of
    /// some candidate of the pattern's name.
    pub descends: Vec<Across<T>>,
}

/// Why the reach starts where it does (11.5).
pub enum ReachStart<T: Types> {
    /// A call that counts does not repeat at this place: it WRITES something other than the entry's own variable
    /// there (11.2 reads a call's text).
    Call {
        /// The call.
        call: CallAt<T>,
        /// The place.
        place: PatPlace<T>,
        /// Whether the type of the entry at that place has one element: then what the call writes there converts
        /// with the entry, and to write the variable is the remedy. For the words alone: sought in the second
        /// run of a refused declaration ([`crate::sem::Sem::seeking`]), false in the first; no decision of the match depends on it.
        one_element: bool,
    },
    /// An index's leaf names the entry: the index, and the path to the leaf.
    Index(TargetPlace<T>),
    /// In a block of functions the reach is all of Δ₁ (11.9).
    Block,
}

impl<T: Types> Clone for ReachStart<T> {
    fn clone(&self) -> Self {
        match self {
            ReachStart::Call {
                call,
                place,
                one_element,
            } => ReachStart::Call {
                call: *call,
                place: place.clone(),
                one_element: *one_element,
            },
            ReachStart::Index(place) => ReachStart::Index(place.clone()),
            ReachStart::Block => ReachStart::Block,
        }
    }
}

/// What a function type has where 12.2 wants a term's binder at a data type ([`Why::GoalHasNoArgument`]).
pub enum NoArgument<T: Types> {
    /// No binder: what is left of the type after the implicit binders, and its head form.
    None {
        /// What is left.
        rest: T::V,
        /// Its head form.
        head: HeadKind,
    },
    /// A dimension's binder.
    Dimension,
    /// A cofibration's.
    Cofibration,
    /// A proof's.
    Proof,
    /// A term's binder, at a type that is no data type.
    AtNoDataType {
        /// The type.
        ty: T::V,
        /// Its head form.
        head: HeadKind,
    },
}

/// Which premise of 11.9 failed.
pub enum MutualWhy<T: Types> {
    /// The recursion variables' sorts are of one signature.
    Signature,
    /// Their parameters convert. With the first member whose parameter is another than the first member's.
    Parameters(Differs<T>, FunctionId),
    /// Their level arguments are the same.
    LevelArguments,
    /// The parameter at this position is read alike in every member.
    ParameterKinds {
        /// The position, from 0.
        position: u32,
        /// In some member it is of no kind at all.
        cannot_be_shared: bool,
    },
    /// Each entry that stays is shared.
    Stays(WhyEntry<T>),
    /// The members' goals stand in one universe.
    Universes {
        /// The first member whose goal stands in another than the first member's.
        differs: FunctionId,
        /// The first member.
        first: FunctionId,
    },
}

/// The invariants of 3.9.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Invariant {
    /// (i) Γ , Δ is a well-typed telescope and G a type over it.
    Telescope,
    /// (ii) No value in the state names a variable that has left Δ.
    NamesWhatHasLeft,
    /// (iii) Every slot's value has its slot's type.
    Slots,
    /// (iv) Δ's order is the order in which the emitted term binds. No check makes this one: it is a
    /// property of the emitting code.
    Order,
}

/// 14.5: at which face of a cube, or of a copy, the body does not meet what is demanded. (14.9's overlap of two
/// visits is the elaborator's to check: a visit under a disjunction is no work of this crate's.)
pub struct FaceAt<T: Types> {
    /// What the cube came from.
    pub cube: CubeOrigin<T>,
    /// Whether it is a copy, and which rule bound it again.
    pub copy_of: Option<Asked>,
    /// The face.
    pub face: T::Cof,
    /// The kind of the face (14.1).
    pub kind: FaceKind<T>,
}

// ---------------------------------------------------------------------------------------------
// 18.3: the enum
// ---------------------------------------------------------------------------------------------

/// Why a match was not admitted: one variant for each premise that can fail (18.3), and five for
/// the ends at which no premise said no.
pub enum Why<T: Types> {
    // ---- section 4: the tree
    /// 4.1, 3.8: the clauses have one number of patterns, and the declared type has that many
    /// binders.
    Arity {
        /// The clauses.
        clauses: Vec<ClauseAt<T>>,
        /// How many explicit patterns each has.
        counts: Vec<u32>,
        /// Where the clauses agree and the declared type is too short: how many explicit binders
        /// it has, and the type that is left after them, which is no function type.
        declared: Option<(u32, T::V)>,
    },
    /// 3.8, 14.1 (b): the clauses write patterns for all the dimensions of an extension type in the declared type, or for none.
    TooFewDimensions {
        /// The clauses.
        clauses: Vec<ClauseAt<T>>,
        /// For how many of its dimensions each writes a pattern.
        writes: u32,
        /// How many it has.
        dimensions: u32,
        /// The extension type: what is left of the declared type after the binders before it.
        left: T::V,
    },
    /// 4.1: a variable occurs once on a left-hand side.
    NonLinear {
        /// The variable.
        variable: PatVar,
        /// Where it occurs.
        places: Vec<T::At>,
    },
    /// 4.1: a clause names no hypothesis.
    Scope {
        /// The name; none where the text has a blank for it.
        named: Option<PatVar>,
        /// Where.
        place: T::At,
    },
    /// 4.4: a clause takes the one case in which later clauses are alive.
    Overlap {
        /// It, and they.
        clauses: Vec<ClauseAt<T>>,
        /// Its names, each with the type of its slot, and whether another clause has a constructor there.
        names: Vec<(PatVar, T::V, bool)>,
        /// The index in `clauses` from which each covers all that it writes: none of those is a copy, and no clause above them is still open, which could make one a copy.
        whole_from: usize,
    },
    /// 4.9: a clause went to several cases, and came to a leaf in none.
    CoversNothing {
        /// It.
        clause: ClauseAt<T>,
    },
    /// 4.5: some column qualifies.
    NotExactSplit {
        /// The first clause's leftmost open column: a tuple stands there beside a constructor.
        column: u32,
        /// The clauses with a constructor there.
        with_a_constructor: Vec<ClauseAt<T>>,
        /// The clauses with a variable there.
        with_a_variable: Vec<ClauseAt<T>>,
        /// The clauses that are alive and have neither: a tuple pattern.
        with_a_tuple: Vec<ClauseAt<T>>,
    },
    /// 4.6; 13.3, 3: the pattern's constructor is one of X's (18.7).
    WrongConstructor {
        /// The candidates that scope checking found for the pattern's name: none is X's.
        candidates: Vec<T::Con>,
        /// The pattern.
        place: T::At,
        /// X.
        family: T::Sort,
        /// The type that is matched on, `X p̄ ū` or what computes to it. For the refusal's words alone: the pattern is refused from the type's head (18.7).
        ty: T::V,
    },
    /// 12.1: with a motive for each type of a signature, a case's name stands for a constructor of one of them.
    ConstructorOfTwoTypes {
        /// A candidate at each of the first two types that have one.
        candidates: [T::Con; 2],
        /// The pattern.
        place: T::At,
    },
