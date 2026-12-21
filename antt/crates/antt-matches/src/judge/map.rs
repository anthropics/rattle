


















                        $e::$v $({ $($vf: by!(m, $vk, $vf)),* })? $(($(by!(m, $xk, $x)),*))?,)*
                    $($e::$v $({ $($vf),* })? $(($($x),*))? =>
                $s { $($f: by!(m, $k, (&self.$f))),* }
                match self {
                }
            .among(vec![0])
            .placed(self.places)
            .placed(vec![(0, place)]);
            .with_equations(self.equations);
            .with_hypotheses(self.hypotheses)
            at,
            by!($m, $a, (&$x.0)),
            by!($m, $b, (&$x.1)),
            by!($m, $c, (&$x.2)),
            candidates: vec![0, 100],
            columns: self.columns.clone(),
            equations,
            family: 0,
            fn to(&self, m: &mut dyn Map<T, U>) -> $e<U> {
            fn to(&self, m: &mut dyn Map<T, U>) -> $s<U> {
            form: self.form,
            hypotheses,
            if candidates == [4, 104])
            label,
            live,
            matches!(why, Why::WrongConstructor { candidates, place: 8, family: 3, ty: 1 }
            None => Labels::places(),
            None => made,
            place: 0,
            places,
            plain: by!(m, [var], self.plain),
            reached: self.reached,
            rows: by!(m, [it], self.rows),
            Some(live) => made.among(live),
            Some(written) => by!(m, [(it, at)], written),
            trail: Vec::new(),
            ty: $m.v(&$x.ty),
            ty: 0,
            type To = $e<U>;
            type To = $s<U>;
            value: $m.v(&$x.value),
            why,
            }
            }
        $(impl<T: Types, U: Types> To<T, U> for $e<T> {
        $(impl<T: Types, U: Types> To<T, U> for $s<T> {
        $m.$k($x)
        $x.as_ref().map(|y| by!($m, $k, y))
        $x.clone()
        $x.each_ref().map(|y| by!($m, $k, y))
        $x.iter().map(|y| by!($m, $k, y)).collect()
        $x.to($m)
        (
        ($($f:ident $by:literal)*) => { $(fn $f(&mut self, it: &u32) -> u32 { it + $by })* };
        (by!($m, $a, (&$x.0)), by!($m, $b, (&$x.1)))
        (self.steps().iter()).fold(TargetPath::empty(), |path, step| path.then(step.to(m)))
        (taken, here)
        )
        );
        Ap(a: con),
        Argument,
        ArgumentOfACallAtNoRecord { call: it, value: typed, head: same },
        Arity { clauses: [it], counts: same, declared: {(same, v)} },
        ASideMayBecomeAVariable { side: same, could_be: it, part: {typed} },
        assert!(
        assert!(matches!(made.places(), [(10, it)] if matches!(it.path[..], [PatStep::Con(4, 2)])));
        assert_eq!((at, here), (8, "here"));
        assert_eq!(made.live(), Some(&[10][..]));
        AtNoDataType { ty: v, head: same },
        Below,
        Below,
        BinderCrossing { not_before: (box it), near: same },
        BinderType { not_before: (box it) },
        Block,
        Box::new(by!($m, $k, (&**$x)))
        Call { call: it, place: it, one_element: same },
        CallDiffers { call: it, place: it, differs: it, blank: same, above: same },
        CallHasNoHead { call: it, path: it, value: typed, wanted: con },
        CallsEquationFails { call: it, position: same, type_at: {it}, differs: it, to_write_out: same },
        Carried::as_it_stood(m.v(&value), by!(m, { v }, ty))
        CaseLeftOut { family: sort, left_out: [con] },
        ClauseNotConfirmed { clause: it, over: [it], left: v, right: v, ty: v },
        Coercion,
        Cofibration,
        Composite,
        Con(a: con, b: same),
        Con(a: con, b: same),
        Con(a: con, b: same),
        Constructor(a: con),
        ConstructorArity { constructor: con, found: same, fields: same, dimensions: same, place: at },
        ConstructorOfTwoTypes { candidates: (two con), place: at },
        CoversNothing { clause: it },
        CrossesACube { variable: it, cube: it, to_move: [it] },
        Cube(a: [(var, v)]),
        DerivedLacks { family: sort, wanted: it },
        Dimension,
        ExpectedRecord { x: {it}, slot: typed, pattern: at, head: same, labeled: same },
        FaceNotMet { at: it, differs: it, entries: [it] },
        Field { not_before: (box it), near: same },
        Field(a: field),
        Field(a: {it}),
        FieldNamedAgain { constructor: con, field: same, name: at, place: at },
        Goal,
        Goal,
        GoalHasNoArgument { goal: v, lacks: it },
        GoalIsAPretype { goal: v, node: same },
        GoalIsNoFunction { goal: v, head: same },
        Hidden(a: record, b: [field]),
        Hypothesis,
        HypothesisBlank { call: it, column: same, field: typed, wanted: v },
        HypothesisOfNoRecursiveField { named: same, field: it },
        HypothesisOnANestedPattern { named: same, pattern: at },
        HypothesisWhereNoMotiveIsWritten { named: same, field: it },
        IllTypedToAJudgment { value: typed, asked: same },
        Inaccessible { slot: typed, pattern: at },
        Index(a: it),
        IndexLeaf { y: it, path: it, leaf: typed },
        Internal(a: it),
        KernelRefused { asked: same, state: [it], refusal: kernel },
        Label {
        labels.with_a_rest(self.rest())
        LabelsDoNotFit { slot: typed, pattern: at, fields: [field], misfit: it },
        LeafDiffers { differs: it, name: same },
        LeftOut { entry: it, not_before: (box it) },
        LeftOut(a: field),
        let (hypotheses, equations) = (it.hypotheses().to_vec(), it.equations().to_vec());
        let (live, places) = (it.live().map(<[_]>::to_vec), it.places().to_vec());
        let (taken, here) = Taken::of(failed);
        let (value, ty) = self.as_held();
        let (why, _, at, here) = made.into_parts();
        let (why, label, at, here) = it.into_parts();
        let failed = Failed::<Numbers, _>::new(why, Label::empty(Form::Clauses), 0, "here")
        let labels = match self.written() {
        let made = Failed::new(self.why, self.label, self.at, here)
        let made = taken.mapped(&mut Next).failed(here);
        let place = PatPlace::column(1).then(PatStep::Con(0, 2));
        let taken = Taken {
        let why = Why::WrongConstructor {
        LevelArguments,
        Limit { limit: limit, asked: same, stage: same },
        LocalElim,
        match self.live {
        MissingCase { state: [it], absurd: same },
        MutualBlock { members: same, variables: [it], which: it },
        NamedOutOfOrder { constructor: con, name: at, place: at, too_late: same },
        NamesAHiddenOne(a: record, b: field),
        Neighbor(a: con),
        next!(v 1 cof 2 sort 3 con 4 record 5 field 6 meta 7 at 8 lv 9 var 10 limit 11 kernel 12);
        NoBelow { call: it, pattern: at, depth: same, family: sort, closed_by: same },
        NoChoiceServes { calls: [it] },
        NoConfusion,
        NoConfusionAt(a: con),
        NoExpectedType,
        None { rest: v, head: same },
        NonLinear { variable: same, places: [at] },
        NoRecursionVariable { member: same, barred: [it], calls: same, called: same },
        NoStep { ty_head: same, target_head: same, scrutinee_head: same, near: same },
        NoSuchField { constructor: con, name: at, place: at },
        NoSuchField(a: it),
        NotData { x: {it}, scrutinee: typed, pattern: at, head: same },
        NotDesigned { entry: {it}, what: same },
        NotExactSplit { column: same, with_a_constructor: [it], with_a_variable: [it], with_a_tuple: [it] },
        NothingStopped,
        NotStructural { call: it, columns: [it], passed: [it], bound_by_a_local_elim: same },
        NoWitness { value: typed, before: var, client: same, part: typed, headed_by: {var} },
        Opening(a: [field]),
        Overlap { clauses: [it], names: [(same, v, same)], whole_from: same },
        ParameterKinds { position: same, cannot_be_shared: same },
        Parameters(a: it, b: same),
        ParametersInTheReach { y: it, first_of_the_reach: it, starts_there_for: it, parameter: same, not_before: (box it) },
        PatternAtAPretype { pattern: at, entry: it },
        Place(a: same),
        Proof,
        ReachNotMovable { starts_there_for: it, y: it, first_of_the_reach: it, entry: it },
        RecBelow,
        RecNode,
        RefusedOutside,
        RestsOn { sort: sort, wanted: it, asked: same },
        Scope { named: same, place: at },
        self.to(m)
        Signature,
        Split,
        SplitInsideACube { x: it, cube: it, face: cof, kind: it },
        StateBroken { invariant: same, state: [it] },
        Statement,
        Stays { entry: it, not_before: (box it) },
        Stays(a: it),
        StaysOver { entry: it, not_before: (box it) },
        Stuck(a: (box it)),
        TakesImplicits(a: field),
        TooFewDimensions { clauses: [it], writes: same, dimensions: same, left: v },
        Tuple(a: same, b: it),
        Tuple(a: same, b: it),
        TupleArity { x: {it}, slot: typed, pattern: at, found: same, wanted: same },
        Twice(a: it),
        type At = u32;
        type Clo = u32;
        type Cof = u32;
        type Con = u32;
        type Field = u32;
        type Kernel = u32;
        type Limit = u32;
        type Lv = u32;
        type Meta = u32;
        type Record = u32;
        type Sort = u32;
        type Tm = u32;
        type V = u32;
        type Var = u32;
        Typed {
        Universes { differs: same, first: same },
        Unreachable { clause: it, case: (box it), refuted_by: {(box it)}, step: same, dropped_by: [typed] },
        Variable(a: it),
        WaitsOn { meta: meta, asked: same, values: [typed], under: {cof} },
        WalkAndTreeDiffer { clause: it, case: (box it), tree_refutes: same },
        Whole,
        WitnessDiffers(a: it),
        WitnessNames { witness: typed, names: var },
        Word(a: field),
        WrongConstructor { candidates: [con], place: at, family: sort, ty: v },
        }
        }
        }
        })*
        })*
        };
        };
        };
     $(enum $e:ident { $($v:ident $({ $($vf:ident: $vk:tt),* })? $(($($x:ident: $xk:tt),*))?,)* })*) => {
    #[test]
    ($(struct $s:ident { $($f:ident: $k:tt),* })*
    ($m:ident, $k:ident, $x:expr) => {
    ($m:ident, ($a:tt, $b:tt), $x:expr) => {
    ($m:ident, ($a:tt, $b:tt, $c:tt), $x:expr) => {
    ($m:ident, (box $k:tt), $x:expr) => {
    ($m:ident, (two $k:tt), $x:expr) => {
    ($m:ident, [$k:tt], $x:expr) => {
    ($m:ident, it, $x:expr) => {
    ($m:ident, same, $x:expr) => {
    ($m:ident, typed, $x:expr) => {
    ($m:ident, {$k:tt}, $x:expr) => {
    /// a binder
    /// a cofibration
    /// a constructor
    /// a data type
    /// a declared record
    /// a label
    /// a level
    /// a limit
    /// a place
    /// a refusal of the kernel's
    /// a value
    /// As a refusal in this context.
    /// something open
    /// the label as it stood
    /// The same among `U`'s data.
    /// the span of text
    /// why
    /// With the context in which it was made.
    Across, Arose, Barred, CallAt, ClauseAt, Column, FaceAt, Failed, Fault, Hypothesis,
    Carried, CubeOrigin, Equation, Label, Parts, SlotRow, TargetPath, TargetPlace, TargetStep,
    enum Arose {
    enum CubeOrigin {
    enum Derived {
    enum FaceKind {
    enum Fault {
    enum FieldLabel {
    enum HypothesisOf {
    enum Misfit {
    enum MutualWhy {
    enum NoArgument {
    enum Parts {
    enum PatStep {
    enum ReachStart {
    enum SegEntry {
    enum StuckAt {
    enum TargetStep {
    enum Why {
    equations: Vec<(T::Var, T::V)>,
    fn at(&mut self, it: &T::At) -> U::At;
    fn cof(&mut self, it: &T::Cof) -> U::Cof;
    fn con(&mut self, it: &T::Con) -> U::Con;
    fn each_datum_goes_by_its_own_kind() {
    fn field(&mut self, it: &T::Field) -> U::Field;
    fn kernel(&mut self, it: &T::Kernel) -> U::Kernel;
    fn limit(&mut self, it: &T::Limit) -> U::Limit;
    fn lv(&mut self, it: &T::Lv) -> U::Lv;
    fn meta(&mut self, it: &T::Meta) -> U::Meta;
    fn record(&mut self, it: &T::Record) -> U::Record;
    fn sort(&mut self, it: &T::Sort) -> U::Sort;
    fn to(&self, m: &mut dyn Map<T, U>) -> Carried<U> {
    fn to(&self, m: &mut dyn Map<T, U>) -> Label<U> {
    fn to(&self, m: &mut dyn Map<T, U>) -> Labels<U> {
    fn to(&self, m: &mut dyn Map<T, U>) -> Self::To;
    fn to(&self, m: &mut dyn Map<T, U>) -> TargetPath<U> {
    fn v(&mut self, it: &T::V) -> U::V;
    fn var(&mut self, it: &T::Var) -> U::Var;
    hypotheses: Vec<Hypothesis<T>>,
    HypothesisOf, Misfit, MutualWhy, NoArgument, Passed, Placed, Pulls, ReachStart, Stuck, StuckAt,
    impl Map<Numbers, Numbers> for Next {
    impl Types for Numbers {
    live: Option<Vec<T::Var>>,
    macro_rules! next {
    places: Vec<Placed<T>>,
    pub at: T::At,
    pub fn failed<H>(self, here: H) -> Failed<T, H> {
    pub fn mapped<U: Types>(&self, m: &mut dyn Map<T, U>) -> Taken<U> {
    pub fn of<H>(it: Failed<T, H>) -> (Taken<T>, H) {
    pub label: Label<T>,
    pub why: Why<T>,
    struct Across { from: it, from_barred: same, to: same, to_barred: same }
    struct Barred { place: it, bar: same }
    struct Bound { var: var, value: v, ty: v }
    struct CallAt { id: same, at: at, of: same }
    struct ClauseAt { id: same, at: at }
    struct Column { place: it, does: same, barred_by: {it} }
    struct Differs { a: v, b: v, at: {v} }
    struct Equation { ty: v, target: typed, scrutinee: typed, place: {it}, level: lv, later_fields: [it], index: same, put_by: same }
    struct FaceAt { cube: it, copy_of: same, face: cof, kind: it }
    struct Next;
    struct NotBefore { asked_of: same, differs: it, w: var, by: same, last: {var}, copies: it, told: {(it, {it})} }
    struct Numbers;
    struct Passed { candidate: it, why: same }
    struct PatPlace { column: same, path: [it] }
    struct Pulls { call: it, caller: same, descends: [it] }
    struct Segment { entries: [it] }
    struct SlotRow { held: it, own: {var}, implicit: same, parts: it }
    struct Stuck { equation: it, constructor: {con}, split: at, arose: it, chosen: {it}, at_a_record: same, solved_whole: [it], at: it }
    struct Taken { why: it, label: it, at: at, live: {[var]}, places: [(var, it)], hypotheses: [(var, it)], equations: [(var, v)] }
    struct TargetPlace { index: same, path: it }
    struct WhyEntry { var: var, slot: same, ty: {v}, kind: same }
    type To = Carried<U>;
    type To = Label<U>;
    type To = Labels<U>;
    type To = TargetPath<U>;
    type To;
    use crate::text::Form;
    use super::*;
    Why, WhyEntry,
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A refusal carried from one family of types to another, for whoever words it (18.2). Nothing is decided here, and no yes is carried.
/// A refusal without its context and the nodes above it.
/// What each of `T`'s data is among `U`'s.
impl<T: Types, U: Types> To<T, U> for Carried<T> {
impl<T: Types, U: Types> To<T, U> for Label<T> {
impl<T: Types, U: Types> To<T, U> for Labels<T> {
impl<T: Types, U: Types> To<T, U> for TargetPath<T> {
impl<T: Types> Taken<T> {
macro_rules! by {
macro_rules! maps {
maps! {
mod tests {
pub struct Taken<T: Types> {
pub trait Map<T: Types, U: Types> {
trait To<T: Types, U: Types> {
use crate::sem::{Bound, Derived, FaceKind, SegEntry, Segment, Typed, Types};
use crate::state::{
use crate::text::{FieldLabel, Labels, PatPlace, PatStep};
use crate::why::{
use super::{Differs, NotBefore};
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
};
