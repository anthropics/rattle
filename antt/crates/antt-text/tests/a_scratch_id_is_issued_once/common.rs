// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the three parts share: how a refusal is caught and judged, and how terms are built and
//! read.

use antt_terms::Globals;
use antt_terms::data::ConSig;
use antt_terms::level::Level;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, Args, ConRef, DataId, DefId, Fields, LevelArgs, LevelId, Lit, Name, RecordId,
    ScratchRegion, SortRef, Terms, Tm, TmId,
};
use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::fmt::{Debug, Write};
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

// ------------------------------------------------------------------------------------ refusals

thread_local! {
    /// Whether this thread is inside a call that a test expects to panic.
    static A_REFUSAL_IS_EXPECTED: Cell<bool> = const { Cell::new(false) };
}

/// Keeps the panics these tests provoke on purpose out of the output (the walks provoke millions)
/// and leaves the report of every other panic as it is.
pub(crate) fn report_only_unexpected_panics() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !A_REFUSAL_IS_EXPECTED.get() {
                report(info);
            }
        }));
    });
}

/// What `call` returned, or what it panicked with.
pub(crate) fn outcome<R>(call: impl FnOnce() -> R) -> Result<R, Box<dyn Any + Send>> {
    report_only_unexpected_panics();
    let before = A_REFUSAL_IS_EXPECTED.replace(true);
    let outcome = catch_unwind(AssertUnwindSafe(call));
    A_REFUSAL_IS_EXPECTED.set(before);
    outcome
}

/// The message of a panic.
pub(crate) fn words(payload: &(dyn Any + Send)) -> String {
    (payload.downcast_ref::<String>().cloned())
        .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
}

/// Whether `said` is one of the term arena's own refusals of a handle that names nothing where it
/// was shown. One of Rust's own panics (an index out of bounds, a `RefCell` borrowed twice) is not.
/// Nor is a message that calls the caller's mistake a kernel bug.
pub(crate) fn says_the_handle_names_nothing(said: &str) -> bool {
    let phrases = [
        "SCRATCH handle",
        "scratch handle",
        "names nothing",
        "this arena sees",
        "not an OLDER term",
        "arena has not issued",
    ];
    phrases.iter().any(|p| said.contains(p)) && !said.contains("KERNEL BUG")
}

/// `call` must be refused in the arena's words, which come back. It fails the test if the call
/// returns, which is what a handle that silently names something else makes it do.
#[track_caller]
pub(crate) fn refused<R: Debug>(what: &str, call: impl FnOnce() -> R) -> String {
    match outcome(call) {
        Ok(answer) => panic!("{what}: this was not refused. It answered {answer:?}"),
        Err(payload) => {
            let said = words(&*payload);
            assert!(
                says_the_handle_names_nothing(&said),
                "{what}: refused, but not in words about the handle: {said}"
            );
            said
        }
    }
}

/// [`refused`], in words that contain `phrase`.
#[track_caller]
pub(crate) fn refused_saying<R: Debug>(phrase: &str, what: &str, call: impl FnOnce() -> R) {
    let said = refused(what, call);
    assert!(said.contains(phrase), "{what}: {said}");
}

/// [`refused`], for a READ of a scratch handle or a door given one: the words name the kind of
/// handle.
#[track_caller]
pub(crate) fn refused_as_scratch<R: Debug>(what: &str, call: impl FnOnce() -> R) {
    refused_saying("SCRATCH handle", what, call);
}

/// For a call whose answer is not the point.
pub(crate) fn ignore<T>(_: T) {}

// ------------------------------------------------------------------------------------ building

pub(crate) fn small_arena() -> Terms {
    Terms::with_capacity(ArenaCapacity {
        nodes: 1 << 18,
        runs: 1 << 18,
        interned: 1 << 10,
    })
    .expect("a small arena is reserved")
}

pub(crate) fn session() -> Globals {
    crate::judged::judged(Globals::with_limits(
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
            nodes: 1 << 20,
            runs: 1 << 20,
            interned: 1 << 10,
        }),
    ))
}

pub(crate) fn constant(ts: &Terms, n: u32) -> LevelId {
    ts.level(Level::constant(n))
}

/// `Type n`.
pub(crate) fn universe(ts: &Terms, n: u32) -> TmId {
    ts.add(Tm::Type(constant(ts, n)))
}

pub(crate) const SOME_CON: ConRef = ConRef {
    data: DataId(0),
    con: 0,
};
pub(crate) const SOME_SORT: SortRef = SortRef {
    data: DataId(0),
    sort: 0,
};

/// A form of node that names terms directly: its name, how many it names, and the node.
pub(crate) type Direct = (&'static str, usize, fn(Name, &[TmId]) -> Tm);
pub(crate) const DIRECT: &[Direct] = &[
    ("Let", 3, |x, k| Tm::Let(x, k[0], k[1], k[2])),
    ("The", 2, |_, k| Tm::The(k[0], k[1])),
    ("Pi", 2, |x, k| Tm::Pi(x, k[0], k[1])),
    ("Lam", 1, |x, k| Tm::Lam(x, k[0])),
    ("App", 2, |_, k| Tm::App(k[0], k[1])),
    ("Proj", 1, |x, k| Tm::Proj(k[0], x)),
    ("CofEq", 2, |_, k| Tm::CofEq(k[0], k[1])),
    ("CofAnd", 2, |_, k| Tm::CofAnd(k[0], k[1])),
    ("CofOr", 2, |_, k| Tm::CofOr(k[0], k[1])),
    ("PrfType", 1, |_, k| Tm::PrfType(k[0])),
    ("Bind", 1, |x, k| Tm::Bind(x, k[0])),
    ("ILam", 1, |x, k| Tm::ILam(x, k[0])),
    ("CLam", 1, |x, k| Tm::CLam(x, k[0])),
    ("LamP", 2, |_, k| Tm::LamP(k[0], k[1])),
    ("Ext", 1, |x, k| Tm::Ext(x, k[0])),
    ("ExtBody", 2, |_, k| Tm::ExtBody(k[0], k[1])),
    ("ExtLam", 1, |x, k| Tm::ExtLam(x, k[0])),
    ("SubTy", 3, |_, k| Tm::SubTy(k[0], k[1], k[2])),
    ("InS", 1, |_, k| Tm::InS(k[0])),
    ("OutS", 1, |_, k| Tm::OutS(k[0])),
    ("Coe", 4, |_, k| Tm::Coe(k[0], k[1], k[2], k[3])),
    ("FCoe", 4, |_, k| Tm::FCoe(k[0], k[1], k[2], k[3])),
    ("V", 4, |_, k| Tm::V(k[0], k[1], k[2], k[3])),
];

/// A form of node over a run of arguments: its name, a length the form accepts, and the node.
pub(crate) type OverArgs = (&'static str, usize, fn(Args) -> Tm);
pub(crate) const OVER_ARGS: &[OverArgs] = &[
    ("Con", 2, |r| Tm::Con(SOME_CON, r)),
    ("ExtApp", 2, Tm::ExtApp),
    ("Sys", 2, Tm::Sys),
    ("TCoe", 4, Tm::TCoe),
    ("Spec", 1, Tm::Spec),
    ("HCom", 4, Tm::HCom),
    ("VIn", 6, Tm::VIn),
    ("VProj", 5, Tm::VProj),
    ("Box", 7, Tm::Box),
    ("Cap", 4, Tm::Cap),
];

/// The forms over a run of fields, and those over a run of level arguments.
pub(crate) type Over<Run> = (&'static str, fn(Run) -> Tm);
pub(crate) const OVER_FIELDS: &[Over<Fields>] = &[("RecTy", Tm::RecTy), ("Rec", Tm::Rec)];
pub(crate) const OVER_LEVELS: &[Over<LevelArgs>] = &[
    ("Def", |r| Tm::Def(DefId(0), r)),
    ("DataTy", |r| Tm::DataTy(SOME_SORT, r)),
    ("Elim", |r| Tm::Elim(SOME_SORT, r)),
    ("PathCon", |r| Tm::PathCon(SOME_CON, r)),
    ("RecordTy", |r| Tm::RecordTy(RecordId(0), r)),
];

/// Which of the tables above a form is listed in. The match has no catch-all arm, so a form added
/// to `Tm` stops this file compiling until somebody has placed it here. Add it to its table too: a
/// form that is missing from its table is simply not tested. If it names a name, a level or an
/// item, add it to [`describe`] and [`meaning`] as well, whose matches end in a catch-all arm.
pub(crate) fn table_of(t: Tm) -> &'static str {
    match t {
        Tm::Var(_)
        | Tm::Meta(_)
        | Tm::Type(_)
        | Tm::Lit(_)
        | Tm::IType
        | Tm::I0
        | Tm::I1
        | Tm::CofType
        | Tm::CofTop
        | Tm::CofBot
        | Tm::CofSym(_)
        | Tm::Prf => "names no term and no run",
        Tm::Let(..)
        | Tm::The(..)
        | Tm::Pi(..)
        | Tm::Lam(..)
        | Tm::App(..)
        | Tm::Proj(..)
        | Tm::CofEq(..)
        | Tm::CofAnd(..)
        | Tm::CofOr(..)
        | Tm::PrfType(_)
        | Tm::Bind(..)
        | Tm::ILam(..)
        | Tm::CLam(..)
        | Tm::LamP(..)
        | Tm::Ext(..)
        | Tm::ExtBody(..)
        | Tm::ExtLam(..)
        | Tm::SubTy(..)
        | Tm::InS(_)
        | Tm::OutS(..)
        | Tm::Coe(..)
        | Tm::FCoe(..)
        | Tm::V(..) => "DIRECT",
        Tm::Con(..)
        | Tm::ExtApp(_)
        | Tm::Sys(_)
        | Tm::TCoe(_)
        | Tm::Spec(_)
        | Tm::HCom(_)
        | Tm::VIn(_)
        | Tm::VProj(_)
        | Tm::Box(_)
        | Tm::Cap(_) => "OVER_ARGS",
        Tm::RecTy(_) | Tm::Rec(_) => "OVER_FIELDS",
        Tm::Def(..) | Tm::DataTy(..) | Tm::Elim(..) | Tm::PathCon(..) | Tm::RecordTy(..) => {
            "OVER_LEVELS"
        }
