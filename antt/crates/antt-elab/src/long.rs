// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term is a graph and a text is a tree. Where the tree is too long to print, the large parts that stand at several places are bound by `let`s, at the types that
//! the kernel's rules give them.

use crate::elab::shows::kcx::{Form, KCxt, Reader, Tele, Val, View, view};
use antt_terms::data::Face;
use antt_terms::globals::ItemRef;
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ConRef, DefId, Fields, Ix, LevelArgs, Name, RecordId, SortRef, Terms, Tm, TmId,
};
use antt_terms::{Globals, StackBudget};
use antt_text::hashed::{Map, Set};
use antt_text::session::{LONG, Shortened};
use std::collections::BTreeMap;

/// The fewest nodes of a part that gets a name.
const LARGE: u64 = 32;
/// The most nodes of a term that is typed whole.
const MOST_CHECKED: u64 = 1 << 18;
/// How many long terms of one item are gone into.
const MOST: u32 = 4096;
/// The steps that one item may take: a step for each node that is visited, and those of typing.
const STEPS: u64 = 1 << 24;

/// For [`antt_text::session::print_items_with_lets`]: the short form of each term that the print of `item` writes, and how many nodes they have then.
/// `None`: a limit was met.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a print of what the kernel holds, of which nothing is kept"
)]
pub fn shortened(g: &Globals, item: ItemRef, stack: StackBudget) -> Option<(Shortened, u64)> {
    crate::values::has_a_kernel(g).ok()?;
    let ts = g.terms();
    let limits = Limits {
        stack,
        max_steps: g.limits().max_steps.min(STEPS),
        ..g.limits()
    };
    let work = |st: &mut Reader<'_, '_>| {
        (st.m.keeps_folded, st.m.lazily, st.meets_no_meta) = (true, true, true);
        let (cx, left) = (KCxt::empty(), MOST);
        let (con, face, around, sizes, names, all, nodes) = Default::default();
        let (face_around, nothing_repeats_at) = (Val::TOP, None);
        let mut on = Long {
            ts,
            item,
            con,
            face,
            around,
            face_around,
            nothing_repeats_at,
            left,
            sizes,
            names,
            all,
            nodes,
        };
        match item {
            ItemRef::Def(d) => {
                let def = g.def(d)?;
                let ty = on.root(&cx, st, def.ty, None);
                let ty = cx.lazy(st, ty);
                def.body.held().map(|it| on.root(&cx, st, it, Some(ty)));
            }
            ItemRef::Record(r) => {
                let decl = g.record(r)?;
                let cx = on.parameters(&cx, st, decl.formation_ty, decl.nparams());
                on.fields(&cx, st, decl.fields);
            }
            ItemRef::Data(d) => {
                let decl = g.data(d)?;
                let inner = on.parameters(&cx, st, decl.sorts[0].formation_ty, decl.nparams());
                (decl.sorts.iter()).for_each(|it| _ = on.root(&cx, st, it.formation_ty, None));
                for (k, con) in (1..).zip(&decl.cons) {
                    let Some(path) = &con.path else {
                        on.root(&cx, st, con.ctor_ty, None);
                        continue;
                    };
                    on.con = k;
                    let inner = on.fields(&inner, st, con.fields);
                    on.root(&inner, st, path.sort_tm, None);
                    let inner =
                        (path.dims.iter()).fold(inner, |cx, &i| cx.bind(st, i, Val::INTERVAL));
                    let dimension = |i| ts.add(Tm::Var(Ix(con.dims - 1 - i)));
                    for (&(face, it), nth) in path.boundary.iter().zip(0..) {
                        let [r, s] = match face {
                            Face::End { dim, end: true } => [dimension(dim), ts.add(Tm::I1)],
                            Face::End { dim, .. } => [dimension(dim), ts.add(Tm::I0)],
                            Face::Diag { lo, hi } => [lo, hi].map(dimension),
                        };
                        let there = under(&inner, st, ts.add(Tm::CofEq(r, s)))?;
                        on.face = nth;
                        on.root(&there, st, it, None);
                    }
                    (on.con, on.face) = (0, 0);
                }
            }
        }
        Some((on.all, on.nodes))
    };
    // (a panic here is dropped: the item prints without lets)
    let found = || crate::values::over_the_items(g, limits, work);
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(found))
        .ok()?
        .ok()?
}

/// The context under `face`, if that has one clause.
fn under(cx: &KCxt, st: &mut Reader<'_, '_>, face: TmId) -> Option<KCxt> {
    let face = cx.cof(st, face);
    under_the_value(cx, st, face)
}

fn under_the_value(cx: &KCxt, st: &mut Reader<'_, '_>, face: Val) -> Option<KCxt> {
    match cx.split(st, face) {
        Some(all) => (all.into_iter().map(|it| Some(it.1))).reduce(|_, _| None)?,
        None => Some(cx.clone()),
    }
}

/// The types of the parts of a record or of a constructor's application at `ty`.
fn fields_of(st: &mut Reader<'_, '_>, node: Tm, ty: Val) -> Option<Tele> {
    let Tm::Con(c, _) = node else {
        return st.record_tele(ty);
    };
    let ty = st.head_in_a_share(ty);
    matches!(st.m.view(ty), Form::Data(d, ..) if st.m.outer_id(d.0).1 == c.data.0)
        .then(|| Tele::of_con(ty, c))
}

/// The domain of a function type, and the type itself.
fn pi_of(st: &mut Reader<'_, '_>, ty: Option<Val>) -> Option<(Val, Val)> {
    match view(st, ty?) {
        View::Pi { dom, cod, .. } => Some((dom, cod)),
        _ => None,
    }
}

/// The codomain at `x`, which is evaluated only if it is named there.
fn codomain(cx: &KCxt, st: &mut Reader<'_, '_>, pi: Val, x: TmId) -> Val {
    let x = if_named(cx, st, st.names_its_variable(pi), x);
    st.inst(pi, x)
}

fn if_named(cx: &KCxt, st: &mut Reader<'_, '_>, named: bool, x: TmId) -> Val {
    if named { cx.lazy(st, x) } else { Val::STAR }
}

/// A node is visited, for a whole step.
fn visits(st: &mut Reader<'_, '_>) {
    st.m.meter.tick_steps(1);
}

/// Some of its parts may stand under a face.
fn has_a_face(ts: &Terms, t: TmId) -> bool {
    match ts.get(t) {
        Tm::Pi(_, a, _) => matches!(ts.get(a), Tm::PrfType(_)),
        Tm::Let(..) | Tm::The(..) | Tm::Lam(..) | Tm::App(..) | Tm::Con(..) => false,
        Tm::RecTy(_) | Tm::Rec(_) | Tm::Proj(..) | Tm::Coe(..) | Tm::Bind(..) => false,
        _ => true,
    }
}

/// It has a type only where one is given.
fn is_checked(ts: &Terms, t: TmId) -> bool {
    matches!(
        ts.get(t),
        Tm::Con(..) | Tm::Rec(_) | Tm::Lam(..) | Tm::ExtLam(..)
    )
}

/// Its place has no say in its type.
fn has_one_type(ts: &Terms, mut t: TmId) -> bool {
    while let Tm::Let(.., body) = ts.get(t) {
        t = body;
    }
    let binds = matches!(ts.get(t), Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..));
    let put_in = matches!(
        ts.get(t),
        Tm::InS(_) | Tm::Sys(_) | Tm::VIn(..) | Tm::Box(..)
    );
    !(binds || put_in || is_checked(ts, t))
}

struct Long<'t> {
    ts: &'t Terms,
    /// a declaration's forms are read off its text
    item: ItemRef,
    /// the path constructor in hand
    con: u32,
    /// and its face
    face: u32,
    /// the values of the `let`s around the term in hand that have one type, by their levels
    around: BTreeMap<u32, TmId>,
    /// a face that holds at the system in hand, and that its context does not assume
    face_around: Val,
    /// the depth of an enclosing term in which no movable part is repeated: a subterm at that depth needs no lets
    nothing_repeats_at: Option<u32>,
    /// how many more long terms are gone into
    left: u32,
    sizes: Map<TmId, u64>,
    /// how many have been given
    names: u32,
    all: Shortened,
    nodes: u64,
}

/// A node, the binders over it below the root, and the variables around the root.
type At = (TmId, u32, u32);

/// What is known of the parts below one root.
#[derive(Default)]
struct Parts {
    /// the variables around the root, without the new `let`s
    base: u32,
    /// trees that are equal have one number
    numbers: Map<(std::mem::Discriminant<Tm>, String, Vec<u32>), u32>,
    /// the number, and the outermost binder below the root that the node names
    known: Map<At, (u32, u32)>,
    places: Map<u32, u32>,
    repeats: bool,
    seen: Set<At>,
    /// the numbers that have been gone into
    entered: Set<u32>,
    by_places: bool,
    /// how many faces the node in hand stands under: it may have no type where they do not hold
    faces: u32,
    lets: Vec<u32>,
    /// the level of the `let` that has it
    let_of: Map<u32, u32>,
}

/// Each with its name, type and value.
type Lets = Vec<(Name, [TmId; 2])>;

/// A term under new `let`s.
struct Bound {
    cx: KCxt,
    lets: Lets,
    body: TmId,
    /// one of them has its type from a place at which it stands
    by_a_place: bool,
    /// some part that could move stands twice
    repeats: bool,
}

impl Long<'_> {
    fn size(&mut self, st: &mut Reader<'_, '_>, t: TmId) -> u64 {
        if let Some(&known) = self.sizes.get(&t) {
            return known;
        }
        st.probe_stack();
        let parts = self.ts.children_under(t).into_iter();
        let size = parts.fold(1u64, |n, it| n.saturating_add(self.size(st, it.0)));
        self.sizes.insert(t, size);
        size
    }

    fn root(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        let short = self.term(cx, st, t, ty);
        self.nodes = self.nodes.saturating_add(self.size(st, short));
        (self.all).insert((t, cx.lvl().0 + self.face, self.con), short);
        short
    }

    /// The context under the first `n` binders of `ty`.
    fn parameters(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, ty: TmId, n: usize) -> KCxt {
        let (mut cx, mut rest) = (cx.clone(), self.root(cx, st, ty, None));
        for _ in 0..n {
            let Tm::Pi(x, a, b) = self.ts.get(rest) else {
                unreachable!("a binder for each parameter")
            };
            let dom = cx.lazy(st, a);
            (cx, rest) = (cx.bind(st, x, dom), b);
        }
        cx
    }

    fn fields(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, all: Fields) -> KCxt {
        (0..all.len()).fold(cx.clone(), |cx, k| {
            let (x, ty) = self.ts.field(all, k);
            let ty = self.root(&cx, st, ty, None);
            let ty = cx.lazy(st, ty);
            cx.bind(st, x, ty)
        })
    }

    /// No `let` may stand around it.
    fn keeps_its_form(&self, t: TmId) -> bool {
        let mut head = t;
        while let Tm::App(f, _) = self.ts.get(head) {
            head = f;
        }
        match self.ts.get(head) {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => true,
            Tm::SubTy(..) | Tm::Sys(_) | Tm::Ext(..) | Tm::ExtBody(..) => true,
            Tm::Def(..) | Tm::Elim(..) | Tm::RecordTy(..) | Tm::RecTy(_) | Tm::Let(..) => false,
            Tm::DataTy(SortRef { data, .. }, _) | Tm::Con(ConRef { data, .. }, _) => {
                self.item == ItemRef::Data(data)
            }
            _ => !matches!(self.item, ItemRef::Def(_)),
        }
    }

    /// `ty`: the type of `t`, if that is known.
    fn term(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        if self.size(st, t) <= LONG || self.left == 0 {
            return t;
        }
        self.left -= 1;
        // (what cannot be gone into gets its `let`s around it)
        let shut = matches!(self.ts.get(t), Tm::LamP(face, _) if under(cx, st, face).is_none());
        if !shut && self.keeps_its_form(t) || self.nothing_repeats_at == Some(cx.lvl().0) {
            return self.below(cx, st, t, ty);
        }
        let ts = self.ts;
        let around = |lets: &Lets, body| {
            let one =
                |body, &(x, [ty, value]): &(_, [TmId; 2])| ts.add(Tm::Let(x, ty, value, body));
            lets.iter().rev().fold(body, one)
        };
        let (mut bound, names) = (self.with_parts_bound(cx, st, (t, ty), true), self.names);
        // (what has its type from one place may stand at another type elsewhere)
        if bound.by_a_place {
            let whole = around(&bound.lets, bound.body);
            let holds = self.size(st, whole) <= MOST_CHECKED
                && match ty {
                    Some(ty) => cx.check(st, whole, ty).is_ok(),
                    None => cx.check_sort(st, whole).is_ok() || cx.infer(st, whole).is_ok(),
                };
            if !holds {
                self.names = names - bound.lets.len() as u32;
                bound = self.with_parts_bound(cx, st, (t, ty), false);
            }
        }
        let levels = cx.lvl().0..;
        let values = levels.zip(bound.lets.iter().map(|it| it.1[1]));
        (self.around).extend(values.filter(|it| !is_checked(ts, it.1)));
        let here = (!bound.repeats).then_some(cx.lvl().0);
        let outer = std::mem::replace(&mut self.nothing_repeats_at, here);
        let body = self.below(&bound.cx, st, bound.body, ty);
        self.nothing_repeats_at = outer;
        self.around.split_off(&cx.lvl().0);
        around(&bound.lets, body)
    }

    /// `t` with its parts shortened, as far as their contexts are known: a part under a face is gone into only where the face holds.
    /// What is evaluated has been shortened, since a term is evaluated as a tree.
    fn below(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        if self.size(st, t) <= LONG {
            return t;
        }
        st.probe_stack();
        let ts = self.ts;
        let mut parts = Vec::from_iter(ts.children_under(t).into_iter().map(|it| it.0));
        // (under a proof of the face; where that has several clauses, only the rows of a system are read, each where both hold)
        let proved = |st: &mut Reader<'_, '_>, face, body| {
            let there = under(cx, st, face);
            let left = there.is_none().then(|| cx.cof(st, face));
            let inner = there.or_else(|| matches!(ts.get(body), Tm::Sys(_)).then(|| cx.clone()))?;
            let proofs = inner.eval(st, ts.add(Tm::PrfType(face)));
            Some((inner.define(st, ts.name("_"), proofs, Val::STAR), left))
        };
        match ts.get(t) {
            Tm::Pi(x, a, b) => {
                parts[0] = self.term(cx, st, a, None);
                let inner = match ts.get(a) {
                    Tm::PrfType(face) => proved(st, face, b),
                    _ => {
                        let dom = cx.lazy(st, parts[0]);
                        Some((cx.bind(st, x, dom), None))
                    }
                };
                parts[1] = match inner {
                    Some((inner, None)) => self.term(&inner, st, b, None),
                    Some((inner, Some(face))) => self.system(&inner, st, (b, face), None),
                    None => b,
                };
            }
            Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) | Tm::LamP(_, body) => {
                let pi = pi_of(st, ty);
                let (inner, left) = match (ts.get(t), pi) {
                    (Tm::ILam(x, _), _) => (cx.bind(st, x, Val::INTERVAL), None),
                    (Tm::CLam(x, _), _) => (cx.bind(st, x, Val::COF_SORT), None),
                    (Tm::Lam(x, _), Some(pi)) => (cx.bind(st, x, pi.0), None),
                    (Tm::LamP(face, _), _) if let Some(it) = proved(st, face, body) => it,
                    _ => return t,
                };
                let x = inner.value(st, 0);
                let cod = |cx: &KCxt, st: &mut Reader<'_, '_>| {
                    let pi = cx.theory().put_all(st, pi?.1);
                    Some(st.inst(pi, x))
                };
                *parts.last_mut().expect("a body") = match left {
                    None => {
                        let cod = cod(&inner, st);
                        self.term(&inner, st, body, cod)
                    }
                    Some(face) => {
                        self.face_around = face;
                        self.rows(&inner, st, body, &cod)
                    }
                };
            }
            Tm::Sys(_) => {
                return self.rows(cx, st, t, &|cx, st| Some(cx.theory().put_all(st, ty?)));
            }
            Tm::App(..) => {
                let (mut head, mut arguments) = (t, Vec::new());
                while let Tm::App(f, x) = ts.get(head) {
                    arguments.push(x);
                    head = f;
                }
                head = self.term(cx, st, head, None);
                let small = self.size(st, head) <= LONG;
                let mut ty = small.then(|| cx.infer(st, head).ok()).flatten();
                for x in arguments.into_iter().rev() {
