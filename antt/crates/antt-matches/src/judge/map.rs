// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal carried from one family of types to another, for whoever words it (18.2). Nothing is decided here, and no yes is carried.

use super::{Differs, NotBefore};
use crate::sem::{Bound, Derived, FaceKind, SegEntry, Segment, Typed, Types};
use crate::state::{
    Carried, CubeOrigin, Equation, Label, Parts, SlotRow, TargetPath, TargetPlace, TargetStep,
};
use crate::text::{FieldLabel, Labels, PatPlace, PatStep};
use crate::why::{
    Across, Arose, Barred, CallAt, ClauseAt, Column, FaceAt, Failed, Fault, Hypothesis,
    HypothesisOf, Misfit, MutualWhy, NoArgument, Passed, Placed, Pulls, ReachStart, Stuck, StuckAt,
    Why, WhyEntry,
};

/// What each of `T`'s data is among `U`'s.
pub trait Map<T: Types, U: Types> {
    /// a value
    fn v(&mut self, it: &T::V) -> U::V;
    /// a cofibration
    fn cof(&mut self, it: &T::Cof) -> U::Cof;
    /// a data type
    fn sort(&mut self, it: &T::Sort) -> U::Sort;
    /// a constructor
    fn con(&mut self, it: &T::Con) -> U::Con;
    /// a declared record
    fn record(&mut self, it: &T::Record) -> U::Record;
    /// a label
    fn field(&mut self, it: &T::Field) -> U::Field;
    /// something open
    fn meta(&mut self, it: &T::Meta) -> U::Meta;
    /// a place
    fn at(&mut self, it: &T::At) -> U::At;
    /// a level
    fn lv(&mut self, it: &T::Lv) -> U::Lv;
    /// a binder
    fn var(&mut self, it: &T::Var) -> U::Var;
    /// a limit
    fn limit(&mut self, it: &T::Limit) -> U::Limit;
    /// a refusal of the kernel's
    fn kernel(&mut self, it: &T::Kernel) -> U::Kernel;
}

/// A refusal without its context and the nodes above it.
pub struct Taken<T: Types> {
    /// why
    pub why: Why<T>,
    /// the label as it stood
    pub label: Label<T>,
    /// the span of text
    pub at: T::At,
    live: Option<Vec<T::Var>>,
    places: Vec<Placed<T>>,
    hypotheses: Vec<Hypothesis<T>>,
    equations: Vec<(T::Var, T::V)>,
}

impl<T: Types> Taken<T> {
    /// With the context in which it was made.
    pub fn of<H>(it: Failed<T, H>) -> (Taken<T>, H) {
        let (live, places) = (it.live().map(<[_]>::to_vec), it.places().to_vec());
        let (hypotheses, equations) = (it.hypotheses().to_vec(), it.equations().to_vec());
        let (why, label, at, here) = it.into_parts();
        let taken = Taken {
            why,
            label,
            at,
            live,
            places,
            hypotheses,
            equations,
        };
        (taken, here)
    }

    /// The same among `U`'s data.
    pub fn mapped<U: Types>(&self, m: &mut dyn Map<T, U>) -> Taken<U> {
        self.to(m)
    }

    /// As a refusal in this context.
    pub fn failed<H>(self, here: H) -> Failed<T, H> {
        let made = Failed::new(self.why, self.label, self.at, here)
            .placed(self.places)
            .with_hypotheses(self.hypotheses)
            .with_equations(self.equations);
        match self.live {
            Some(live) => made.among(live),
            None => made,
        }
    }
}

trait To<T: Types, U: Types> {
    type To;
    fn to(&self, m: &mut dyn Map<T, U>) -> Self::To;
}

macro_rules! by {
    ($m:ident, same, $x:expr) => {
        $x.clone()
    };
    ($m:ident, it, $x:expr) => {
        $x.to($m)
    };
    ($m:ident, typed, $x:expr) => {
        Typed {
            value: $m.v(&$x.value),
            ty: $m.v(&$x.ty),
        }
    };
    ($m:ident, [$k:tt], $x:expr) => {
        $x.iter().map(|y| by!($m, $k, y)).collect()
    };
    ($m:ident, {$k:tt}, $x:expr) => {
        $x.as_ref().map(|y| by!($m, $k, y))
    };
    ($m:ident, (box $k:tt), $x:expr) => {
        Box::new(by!($m, $k, (&**$x)))
    };
    ($m:ident, (two $k:tt), $x:expr) => {
        $x.each_ref().map(|y| by!($m, $k, y))
    };
    ($m:ident, ($a:tt, $b:tt), $x:expr) => {
        (by!($m, $a, (&$x.0)), by!($m, $b, (&$x.1)))
    };
    ($m:ident, ($a:tt, $b:tt, $c:tt), $x:expr) => {
        (
            by!($m, $a, (&$x.0)),
            by!($m, $b, (&$x.1)),
            by!($m, $c, (&$x.2)),
        )
    };
    ($m:ident, $k:ident, $x:expr) => {
        $m.$k($x)
    };
}

macro_rules! maps {
    ($(struct $s:ident { $($f:ident: $k:tt),* })*
     $(enum $e:ident { $($v:ident $({ $($vf:ident: $vk:tt),* })? $(($($x:ident: $xk:tt),*))?,)* })*) => {
        $(impl<T: Types, U: Types> To<T, U> for $s<T> {
            type To = $s<U>;
            fn to(&self, m: &mut dyn Map<T, U>) -> $s<U> {
                $s { $($f: by!(m, $k, (&self.$f))),* }
            }
        })*
        $(impl<T: Types, U: Types> To<T, U> for $e<T> {
            type To = $e<U>;
            fn to(&self, m: &mut dyn Map<T, U>) -> $e<U> {
                match self {
                    $($e::$v $({ $($vf),* })? $(($($x),*))? =>
                        $e::$v $({ $($vf: by!(m, $vk, $vf)),* })? $(($(by!(m, $xk, $x)),*))?,)*
                }
            }
        })*
    };
}

maps! {
    struct Taken { why: it, label: it, at: at, live: {[var]}, places: [(var, it)], hypotheses: [(var, it)], equations: [(var, v)] }
    struct PatPlace { column: same, path: [it] }
    struct WhyEntry { var: var, slot: same, ty: {v}, kind: same }
    struct ClauseAt { id: same, at: at }
    struct CallAt { id: same, at: at, of: same }
    struct Column { place: it, does: same, barred_by: {it} }
    struct Passed { candidate: it, why: same }
    struct Barred { place: it, bar: same }
    struct Across { from: it, from_barred: same, to: same, to_barred: same }
    struct Pulls { call: it, caller: same, descends: [it] }
    struct FaceAt { cube: it, copy_of: same, face: cof, kind: it }
    struct Stuck { equation: it, constructor: {con}, split: at, arose: it, chosen: {it}, at_a_record: same, solved_whole: [it], at: it }
    struct Equation { ty: v, target: typed, scrutinee: typed, place: {it}, level: lv, later_fields: [it], index: same, put_by: same }
    struct TargetPlace { index: same, path: it }
    struct SlotRow { held: it, own: {var}, implicit: same, parts: it }
    struct Bound { var: var, value: v, ty: v }
    struct Segment { entries: [it] }
    struct Differs { a: v, b: v, at: {v} }
    struct NotBefore { asked_of: same, differs: it, w: var, by: same, last: {var}, copies: it, told: {(it, {it})} }
    enum HypothesisOf {
        Field(a: {it}),
        Below,
    }
    enum Misfit {
        Hidden(a: record, b: [field]),
        NamesAHiddenOne(a: record, b: field),
        Twice(a: it),
        NoSuchField(a: it),
        LeftOut(a: field),
        TakesImplicits(a: field),
    }
    enum Arose {
        Split,
        RecNode,
        Opening(a: [field]),
        LocalElim,
        Statement,
    }
    enum ReachStart {
        Call { call: it, place: it, one_element: same },
        Index(a: it),
        Block,
    }
    enum NoArgument {
        None { rest: v, head: same },
        Dimension,
        Cofibration,
        Proof,
        AtNoDataType { ty: v, head: same },
    }
    enum MutualWhy {
        Signature,
        Parameters(a: it, b: same),
        LevelArguments,
        ParameterKinds { position: same, cannot_be_shared: same },
