





























                        .collect::<Vec<_>>(),
                        .map(|i| ts.level_arg_id(r, i))
                    &(0..r.len())
                "{what}: refused, but not in words about the handle: {said}"
                )
                .collect();
                .map(|i| ts.name_str(ts.field(fs, i).0))
                .or_insert_with(|| ts.args(&ts.arg_vec(r).into_iter().map(tm).collect::<Vec<_>>())),
                assert_eq!(table_of(leaf), "names no term and no run");
                leaf
                let fields = (0..r.len()).map(|i| ts.field(r, i));
                report(info);
                says_the_handle_names_nothing(&said),
                ts.fields(&fields.map(|(x, t)| (x, tm(t))).collect::<Vec<_>>())
                ts.level_args(
            "OVER_LEVELS"
            (0..fs.len()).for_each(|i| ts.name_str(ts.field(fs, i).0).hash(h));
            );
            assert!(
            false => r,
            false => r,
            false => r,
            go(ts, child, seen, out);
            if !A_REFUSAL_IS_EXPECTED.get() {
            interned: 1 << 10,
            leaf => {
            let _ = write!(out, "^{first}");
            let names: Vec<_> = (0..fs.len())
            let said = words(&*payload);
            nodes: 1 << 20,
            out.push(',');
            return;
            runs: 1 << 20,
            said
            stack.extend(ts.children(t));
            Tm::App(t, u) => Tm::App(tm(t), tm(u)),
            Tm::Bind(x, t) => Tm::Bind(x, tm(t)),
            Tm::Box(r) => Tm::Box(a(r)),
            Tm::Cap(r) => Tm::Cap(a(r)),
            Tm::CLam(x, t) => Tm::CLam(x, tm(t)),
            Tm::Coe(t, u, v, w) => Tm::Coe(tm(t), tm(u), tm(v), tm(w)),
            Tm::CofAnd(t, u) => Tm::CofAnd(tm(t), tm(u)),
            Tm::CofEq(t, u) => Tm::CofEq(tm(t), tm(u)),
            Tm::CofOr(t, u) => Tm::CofOr(tm(t), tm(u)),
            Tm::Con(c, r) => Tm::Con(c, a(r)),
            Tm::DataTy(s, r) => Tm::DataTy(s, ls(r)),
            Tm::Def(d, r) => Tm::Def(d, ls(r)),
            Tm::Elim(s, r) => Tm::Elim(s, ls(r)),
            Tm::Ext(x, t) => Tm::Ext(x, tm(t)),
            Tm::ExtApp(r) => Tm::ExtApp(a(r)),
            Tm::ExtBody(t, u) => Tm::ExtBody(tm(t), tm(u)),
            Tm::ExtLam(x, t) => Tm::ExtLam(x, tm(t)),
            Tm::FCoe(t, u, v, w) => Tm::FCoe(tm(t), tm(u), tm(v), tm(w)),
            Tm::HCom(r) => Tm::HCom(a(r)),
            Tm::ILam(x, t) => Tm::ILam(x, tm(t)),
            Tm::InS(t) => Tm::InS(tm(t)),
            Tm::Lam(x, t) => Tm::Lam(x, tm(t)),
            Tm::LamP(t, u) => Tm::LamP(tm(t), tm(u)),
            Tm::Let(x, t, u, v) => Tm::Let(x, tm(t), tm(u), tm(v)),
            Tm::OutS(t) => Tm::OutS(tm(t)),
            Tm::PathCon(c, r) => Tm::PathCon(c, ls(r)),
            Tm::Pi(x, t, u) => Tm::Pi(x, tm(t), tm(u)),
            Tm::PrfType(t) => Tm::PrfType(tm(t)),
            Tm::Proj(t, f) => Tm::Proj(tm(t), f),
            Tm::Rec(r) => Tm::Rec(fs(r)),
            Tm::RecordTy(x, r) => Tm::RecordTy(x, ls(r)),
            Tm::RecTy(r) => Tm::RecTy(fs(r)),
            Tm::Spec(r) => Tm::Spec(a(r)),
            Tm::SubTy(t, u, v) => Tm::SubTy(tm(t), tm(u), tm(v)),
            Tm::Sys(r) => Tm::Sys(a(r)),
            Tm::TCoe(r) => Tm::TCoe(a(r)),
            Tm::The(t, u) => Tm::The(tm(t), tm(u)),
            Tm::V(t, u, v, w) => Tm::V(tm(t), tm(u), tm(v), tm(w)),
            Tm::VIn(r) => Tm::VIn(a(r)),
            Tm::VProj(r) => Tm::VProj(a(r)),
            true => *(arg_runs.entry(r))
            true => *field_runs.entry(r).or_insert_with(|| {
            true => *level_runs.entry(r).or_insert_with(|| {
            write!(out, " {names:?}")
            }
            }
            }),
            }),
        "arena has not issued",
        "gives these tests an extension to make a literal of; it is never enabled"
        "literals-for-these-tests"
        "names nothing",
        "not an OLDER term",
        "SCRATCH handle",
        "scratch handle",
        "this arena sees",
        (0..ls.len()).for_each(|i| ts.level_arg(ls, i).hash(h));
        (HashMap::new(), HashMap::new(), HashMap::new());
        *t = copies[t];
        .0;
        .collect()
        .expect("the extension is registered")
        .into_values()
        .map(|old| (old, copies[&old]))
        .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
        // (the arena says of a scratch handle that has no place there what is wrong with it)
        _ => Ok(()),
        _ => {}
        boundary: vec![],
        bytes: bytes.into(),
        copies.insert(old, ts.add(copy));
        describe(ts, ts.get(t), out);
        dims: vec![],
        Err(payload) => {
        ext,
        fields: vec![],
        for child in ts.children(t) {
        go(ts, root, &mut seen, &mut out);
        if is_scratch(t) && reached.insert(place(t), t).is_none() {
        if let Some(first) = seen.get(&t) {
        interned: 1 << 10,
        let copy = match ts.get(old) {
        let mut a = |r: Args| match r.is_scratch() {
        let mut fs = |r: Fields| match r.is_scratch() {
        let mut ls = |r: LevelArgs| match r.is_scratch() {
        let place = |t| (ts.written_index(t)).unwrap_or_else(|| panic!("{:?}", ts.get(t)));
        let report = std::panic::take_hook();
        let tm = |t: TmId| if is_scratch(t) { copies[&t] } else { t };
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
        meaning(ts, child, known).hash(h);
        name: name.into(),
        nodes: 1 << 18,
        Ok(answer) => panic!("{what}: this was not refused. It answered {answer:?}"),
        out.push('(');
        out.push(')');
        out.push(';');
        return number;
        runs: 1 << 18,
        seen.insert(t, seen.len());
        sort: 0,
        std::panic::set_hook(Box::new(move |info| {
        target_indices: vec![],
        Tm::Con(..)
        Tm::Con(c, _) => c.hash(h),
        Tm::Con(c, _) => write!(out, " {c:?}"),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => (s.hash(h), levels(ls, h)).1,
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => write!(out, " {s:?} {:?}", levels(ls)),
        Tm::Def(..) | Tm::DataTy(..) | Tm::Elim(..) | Tm::PathCon(..) | Tm::RecordTy(..) => {
        Tm::Def(d, ls) => (d.hash(h), levels(ls, h)).1,
        Tm::Def(d, ls) => write!(out, " {} {:?}", d.0, levels(ls)),
        Tm::Let(..)
        Tm::Let(x, ..)
        Tm::Let(x, ..)
        Tm::Lit(l) => ts.get_lit(l).hash(h),
        Tm::Lit(l) => write!(out, " {:?}", ts.get_lit(l)),
        Tm::Meta(m) => m.0.hash(h),
        Tm::Meta(m) => write!(out, " {}", m.0),
        Tm::PathCon(c, ls) => (c.hash(h), levels(ls, h)).1,
        Tm::PathCon(c, ls) => write!(out, " {c:?} {:?}", levels(ls)),
        Tm::RecordTy(r, ls) => (r.hash(h), levels(ls, h)).1,
        Tm::RecordTy(r, ls) => write!(out, " {} {:?}", r.0, levels(ls)),
        Tm::RecTy(_) | Tm::Rec(_) => "OVER_FIELDS",
        Tm::RecTy(fs) | Tm::Rec(fs) => {
        Tm::RecTy(fs) | Tm::Rec(fs) => {
        Tm::Type(l) => ts.get_level(l).hash(h),
        Tm::Type(l) => write!(out, " {:?}", ts.get_level(l)),
        Tm::Var(_)
        Tm::Var(i) => i.0.hash(h),
        Tm::Var(i) => write!(out, " {}", i.0),
        | Tm::App(..)
        | Tm::Bind(..)
        | Tm::Bind(x, _)
        | Tm::Bind(x, _)
        | Tm::Box(_)
        | Tm::Cap(_) => "OVER_ARGS",
        | Tm::CLam(..)
        | Tm::CLam(x, _) => ts.name_str(x).hash(h),
        | Tm::CLam(x, _) => write!(out, " {}", ts.name_str(x)),
        | Tm::Coe(..)
        | Tm::CofAnd(..)
        | Tm::CofBot
        | Tm::CofEq(..)
        | Tm::CofOr(..)
        | Tm::CofSym(_)
        | Tm::CofTop
        | Tm::CofType
        | Tm::Ext(..)
        | Tm::Ext(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtApp(_)
        | Tm::ExtBody(..)
        | Tm::ExtLam(..)
        | Tm::ExtLam(x, _)
        | Tm::ExtLam(x, _)
        | Tm::FCoe(..)
        | Tm::HCom(_)
        | Tm::I0
        | Tm::I1
        | Tm::ILam(..)
        | Tm::ILam(x, _)
        | Tm::ILam(x, _)
        | Tm::InS(_)
        | Tm::IType
        | Tm::Lam(..)
        | Tm::Lam(x, _)
        | Tm::Lam(x, _)
        | Tm::LamP(..)
        | Tm::Lit(_)
        | Tm::Meta(_)
        | Tm::OutS(..)
        | Tm::Pi(..)
        | Tm::Pi(x, ..)
        | Tm::Pi(x, ..)
        | Tm::Prf => "names no term and no run",
        | Tm::PrfType(_)
        | Tm::Proj(..)
        | Tm::Proj(_, x)
        | Tm::Proj(_, x)
        | Tm::Spec(_)
        | Tm::SubTy(..)
        | Tm::Sys(_)
        | Tm::TCoe(_)
        | Tm::The(..)
        | Tm::Type(_)
        | Tm::V(..) => "DIRECT",
        | Tm::VIn(_)
        | Tm::VProj(_)
        |ls: LevelArgs| -> Vec<Level> { (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect() };
        }
        }
        }
        }
        }
        }
        }
        }));
        }),
        };
        };
        };
        };
    ("App", 2, |_, k| Tm::App(k[0], k[1])),
    ("Bind", 1, |x, k| Tm::Bind(x, k[0])),
    ("Box", 7, Tm::Box),
    ("Cap", 4, Tm::Cap),
    ("CLam", 1, |x, k| Tm::CLam(x, k[0])),
    ("Coe", 4, |_, k| Tm::Coe(k[0], k[1], k[2], k[3])),
    ("CofAnd", 2, |_, k| Tm::CofAnd(k[0], k[1])),
    ("CofEq", 2, |_, k| Tm::CofEq(k[0], k[1])),
    ("CofOr", 2, |_, k| Tm::CofOr(k[0], k[1])),
    ("Con", 2, |r| Tm::Con(SOME_CON, r)),
    ("DataTy", |r| Tm::DataTy(SOME_SORT, r)),
    ("Def", |r| Tm::Def(DefId(0), r)),
    ("Elim", |r| Tm::Elim(SOME_SORT, r)),
    ("Ext", 1, |x, k| Tm::Ext(x, k[0])),
    ("ExtApp", 2, Tm::ExtApp),
    ("ExtBody", 2, |_, k| Tm::ExtBody(k[0], k[1])),
    ("ExtLam", 1, |x, k| Tm::ExtLam(x, k[0])),
    ("FCoe", 4, |_, k| Tm::FCoe(k[0], k[1], k[2], k[3])),
    ("HCom", 4, Tm::HCom),
    ("ILam", 1, |x, k| Tm::ILam(x, k[0])),
    ("InS", 1, |_, k| Tm::InS(k[0])),
    ("Lam", 1, |x, k| Tm::Lam(x, k[0])),
    ("LamP", 2, |_, k| Tm::LamP(k[0], k[1])),
    ("Let", 3, |x, k| Tm::Let(x, k[0], k[1], k[2])),
    ("OutS", 1, |_, k| Tm::OutS(k[0])),
    ("PathCon", |r| Tm::PathCon(SOME_CON, r)),
    ("Pi", 2, |x, k| Tm::Pi(x, k[0], k[1])),
    ("PrfType", 1, |_, k| Tm::PrfType(k[0])),
    ("Proj", 1, |x, k| Tm::Proj(k[0], x)),
    ("RecordTy", |r| Tm::RecordTy(RecordId(0), r)),
    ("Spec", 1, Tm::Spec),
    ("SubTy", 3, |_, k| Tm::SubTy(k[0], k[1], k[2])),
    ("Sys", 2, Tm::Sys),
    ("TCoe", 4, Tm::TCoe),
    ("The", 2, |_, k| Tm::The(k[0], k[1])),
    ("V", 4, |_, k| Tm::V(k[0], k[1], k[2], k[3])),
    ("VIn", 6, Tm::VIn),
    ("VProj", 5, Tm::VProj),
    (payload.downcast_ref::<String>().cloned())
    ))
    .expect("a small arena is reserved")
    // what is reached, by its place among the terms written in the region
    /// Whether this thread is inside a call that a test expects to panic.
    ];
    A_REFUSAL_IS_EXPECTED.set(before);
    ArenaCapacity, Args, ConRef, DataId, DefId, Fields, LevelArgs, LevelId, Lit, Name, RecordId,
    assert!(said.contains(phrase), "{what}: {said}");
    con: 0,
    ConSig {
    crate::judged::judged(Globals::with_limits(
    data: DataId(0),
    data: DataId(0),
    fn go(ts: &Terms, t: TmId, seen: &mut HashMap<TmId, usize>, out: &mut String) {
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    for &old in reached.values() {
    for &root in roots {
    for child in ts.children(t) {
    for t in held.iter_mut().filter(|t| is_scratch(**t)) {
    if let Some(&number) = known.get(&t) {
    known.insert(t, number);
    let (mut arg_runs, mut field_runs, mut level_runs) =
    let (mut reached, mut stack) = (BTreeMap::new(), held.to_vec());
    let (mut seen, mut out) = (HashMap::new(), String::new());
    let _ = match node {
    let before = A_REFUSAL_IS_EXPECTED.replace(true);
    let ext: ExtIx = (NativeRegistry::new(&EXTENSIONS).get(LITERALS.name()))
    let form = format!("{node:?}");
    let h = &mut std::hash::DefaultHasher::new();
    let levels =
    let levels = |ls: LevelArgs, h: &mut std::hash::DefaultHasher| {
    let mut copies: HashMap<TmId, TmId> = HashMap::new();
    let node = ts.get(t);
    let number = h.finish();
    let outcome = catch_unwind(AssertUnwindSafe(call));
    let phrases = [
    let said = refused(what, call);
    Lit {
    match node {
    match outcome(call) {
    match t {
    number
    ONCE.call_once(|| {
    out
    out.push_str(form.split('(').next().expect("a form's name"));
    outcome
    phrases.iter().any(|p| said.contains(p)) && !said.contains("KERNEL BUG")
    reached
    refused_saying("SCRATCH handle", what, call);
    region.seal();
    report_only_unexpected_panics();
    ScratchRegion, SortRef, Terms, Tm, TmId,
    sort: 0,
    static A_REFUSAL_IS_EXPECTED: Cell<bool> = const { Cell::new(false) };
    static ONCE: std::sync::Once = std::sync::Once::new();
    std::mem::discriminant(&node).hash(h);
    t.index() >= antt_terms::syntax::SCRATCH
    Terms::with_capacity(ArenaCapacity {
    ts.add(Tm::Type(constant(ts, n)))
    ts.level(Level::constant(n))
    while let Some(t) = stack.pop() {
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
    })
    });
    };
    };
#[derive(Debug)]
#[track_caller]
#[track_caller]
#[track_caller]
// ------------------------------------------------------------------------------------ building
// ------------------------------------------------------------------------------------ refusals
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! read.
//! What the three parts share: how a refusal is caught and judged, and how terms are built and
///
/// # Panics
/// [`refused`], for a READ of a scratch handle or a door given one: the words name the kind of
/// [`refused`], in words that contain `phrase`.
/// `call` must be refused in the arena's words, which come back. It fails the test if the call
/// `Type n`.
/// A constructor with no fields, for a test to fill in.
/// A form of node over a run of arguments: its name, a length the form accepts, and the node.
/// A form of node that names terms directly: its name, how many it names, and the node.
/// A literal with the payload `bytes`. (The arena interns a literal without asking what it means.)
/// A number for what the term under `t` says: the same for two terms that say the same, whatever
/// and leaves the report of every other panic as it is.
/// children first; a term or a run that is reached twice is copied once. It rewrites `held` and ends
/// For a call whose answer is not the point.
/// form that is missing from its table is simply not tested. If it names a name, a level or an
/// handle.
/// How a caller keeps part of what it built in `region`, through the public API alone. It seals the
/// id.
/// In the arena's own words, before anything is sealed or copied, if a scratch handle that is given
/// item, add it to [`describe`] and [`meaning`] as well, whose matches end in a catch-all arm.
/// its first visit, so that two renderings are equal only if the terms also share their subterms in
/// Keeps the panics these tests provoke on purpose out of the output (the walks provoke millions)
/// Nor is a message that calls the caller's mistake a kernel bug.
/// of how anything is numbered: its form, names as strings, levels and literals as values, items by
/// of these. `known` holds the numbers of the terms met, so that a shared one is read once.
/// oldest first.
/// or reached is not of the region. The guard ends all the same.
/// region and adds a copy of every term of it that `held`'s handles reach: oldest first, which is
/// returns, which is what a handle that silently names something else makes it do.
/// The forms over a run of fields, and those over a run of level arguments.
/// the guard, and the rest goes with the region. Returns each term that was copied with its copy,
/// The message of a panic.
/// the same way.
/// they share. It hashes what [`describe`] writes, without writing it: the walks ask for millions
/// to `Tm` stops this file compiling until somebody has placed it here. Add it to its table too: a
/// was shown. One of Rust's own panics (an index out of bounds, a `RefCell` borrowed twice) is not.
/// What `call` returned, or what it panicked with.
/// What the terms under `roots` say, in full. A node met a second time is written as a reference to
/// Whether `said` is one of the term arena's own refusals of a handle that names nothing where it
/// Whether `t` is a scratch handle.
/// Which of the tables above a form is listed in. The match has no catch-all arm, so a form added
/// Writes what `node` says for itself as `ts` reads it, apart from the terms it names, and nothing
];
];
];
impl NativeExtension for LiteralsForTheseTests {
pub(crate) const DIRECT: &[Direct] = &[
pub(crate) const OVER_ARGS: &[OverArgs] = &[
pub(crate) const OVER_FIELDS: &[Over<Fields>] = &[("RecTy", Tm::RecTy), ("Rec", Tm::Rec)];
pub(crate) const OVER_LEVELS: &[Over<LevelArgs>] = &[
pub(crate) const SOME_CON: ConRef = ConRef {
pub(crate) const SOME_SORT: SortRef = SortRef {
pub(crate) fn constant(ts: &Terms, n: u32) -> LevelId {
pub(crate) fn constructor(name: &str) -> ConSig {
pub(crate) fn describe(ts: &Terms, node: Tm, out: &mut String) {
pub(crate) fn ignore<T>(_: T) {}
pub(crate) fn is_scratch(t: TmId) -> bool {
pub(crate) fn keep(ts: &Terms, region: ScratchRegion<'_>, held: &mut [TmId]) -> Vec<(TmId, TmId)> {
pub(crate) fn literal(bytes: &[u8]) -> Lit {
pub(crate) fn meaning(ts: &Terms, t: TmId, known: &mut HashMap<TmId, u64>) -> u64 {
pub(crate) fn outcome<R>(call: impl FnOnce() -> R) -> Result<R, Box<dyn Any + Send>> {
pub(crate) fn refused<R: Debug>(what: &str, call: impl FnOnce() -> R) -> String {
pub(crate) fn refused_as_scratch<R: Debug>(what: &str, call: impl FnOnce() -> R) {
pub(crate) fn refused_saying<R: Debug>(phrase: &str, what: &str, call: impl FnOnce() -> R) {
pub(crate) fn rendering(ts: &Terms, roots: &[TmId]) -> String {
pub(crate) fn report_only_unexpected_panics() {
pub(crate) fn says_the_handle_names_nothing(said: &str) -> bool {
pub(crate) fn session() -> Globals {
pub(crate) fn small_arena() -> Terms {
pub(crate) fn table_of(t: Tm) -> &'static str {
pub(crate) fn universe(ts: &Terms, n: u32) -> TmId {
pub(crate) fn words(payload: &(dyn Any + Send)) -> String {
pub(crate) static EXTENSIONS: [ExtensionRef; 1] = [&LITERALS];
pub(crate) static LITERALS: LiteralsForTheseTests = LiteralsForTheseTests;
pub(crate) struct LiteralsForTheseTests;
pub(crate) type Direct = (&'static str, usize, fn(Name, &[TmId]) -> Tm);
pub(crate) type Over<Run> = (&'static str, fn(Run) -> Tm);
pub(crate) type OverArgs = (&'static str, usize, fn(Args) -> Tm);
thread_local! {
use antt_terms::data::ConSig;
use antt_terms::Globals;
use antt_terms::level::Level;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::Limits;
use antt_terms::syntax::{
use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::fmt::{Debug, Write};
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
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
