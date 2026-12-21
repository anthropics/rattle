





















































































                        .and_then(|it| st.ts.symbols_alone(it))
                        .find(|it| Some(it.0) == level)
                        .flatten(),
                        .into_iter()
                        .map_or(*to, |it| it.1.0);
                    _ => None,
                    bound
                    Form::Dim(l) => Some(l),
                    st.m.entries(s)
                    st.m.entries(s).find(|it| it.0 == l).map_or(x, |it| it.1)
                );
                *to =
                _ => unreachable!("a declared type"),
                _ => x,
                args,
                clippy::disallowed_fields,
                clippy::disallowed_methods,
                false => View::Labeled(Tele::of(v)),
                Form::Dim(l) | Form::CofVar(l) => {
                let bound = st.g.def(symbol).and_then(|it| it.body.held());
                let level = match st.m.view(Val(*to)) {
                levels,
                more.extend(
                reason = "the machine has read the bounds"
                Tm::DataTy(sort, ls) => View::Data { sort, app: app(ls) },
                Tm::RecordTy(id, ls) => View::Record { id, app: app(ls) },
                true => View::RecTy(Tele::of(v)),
                whole,
                }
                };
            #[expect(
            && !self.symbols.any(|it| !here.holds(*it))
            (it, k)
            (name, _) => (name, st.m.type_at(k.cx, l)),
            (name, x) if st.var_lvl(x) == Some(Lvl(l)) => (name, x),
            )]
            .checked_sub(1)
            .is_none_or(|l| of(self, l) == of(other, l))
            _ => None,
            _ => None,
            _ => x < shared && image(Val::dim(x)) == image(to),
            all.extend(st.m.entries(s).map(|(x, to)| (x, to.0)));
            all.values_mut().for_each(|to: &mut u64| {
            bytes: 0,
            cod: v,
            cx,
            cx,
            cx: st.m.under(self.cx, s),
            dom: st.m.pi_dom(v),
            false => at_sight,
            false => at_sight,
            first_of_the_cube: (self.first_of_the_cube).or(cube.then_some(self.cx.depth)),
            first_of_the_cube: None,
            first_of_the_cube: self.first_of_the_cube,
            Form::Dim(y) if y >= shared => false,
            Form::Interval | Form::CofSort | Form::ProofSort(_)
            Form::Top => x < shared && image(Val::cof_var(x)) == to,
            Form::Var(l) if l < METAS => Some(Lvl(l)),
            here.faces.iter().fold(x, put)
            if (end(*a), end(*b)) == (Some(new::tag::I0), Some(new::tag::I1)))
            if std::rc::Rc::make_mut(&mut theory.symbols).insert(symbol) {
            let (head, args) = st.constant(v);
            let (whole, args) = (v, args.to_vec());
            let all = st.m.terms.labels(labels);
            let app = |levels| App {
            let k = self.under(st, it.1);
            let numbered = |(k, &it): (usize, _)| st.m.text_of(it) == k.to_string();
            let put = |x: Val, &s| match st.m.view(x) {
            let v = self.here(st, v);
            limit: limits.max_steps,
            match all.len() >= 2 && all.iter().enumerate().all(numbered) {
            match st.ts.get(head) {
            name: st.name(st.m.terms.binder(st.m.text_in(v))),
            names,
            names,
            names: self.names.clone(),
            new::Node::Eq(i, end) if self.m.terms.var(i) == Some(0) => Some(self.m.terms.tag(end)),
            new::Sort::Binder => Sort::Binder,
            new::Sort::Kan(_) => Sort::Kan,
            new::Sort::Open(_) => return Err("CannotInfer"),
            new::Sort::Pre => Sort::Pre,
            None => View::Other(v),
            of_the_cube: 0,
            of_the_cube: self.of_the_cube + u32::from(cube),
            of_the_cube: self.of_the_cube,
            plain: cx.env,
            plain: st.m.push_on(self.plain, x),
            plain: st.m.subst_scope(self.plain, symbols),
            resource,
            self.head_in_a_share(ty),
            self.m.name(&self.ts.name_str(label)),
            self.m.view(self.peek(ty)),
            Some(m) => View::Flex(m, v),
            st.solved(v)
            st.taken_in(self.cx, t).0,
            steps: st.steps(),
            theory,
            theory,
            theory: self.theory.clone(),
            true => (self.in_a_share(|st| st.head_form(v))).unwrap_or(at_sight),
            true => (self.m.force_directly(at_sight, half)).unwrap_or(at_sight),
            v = self.m.part(v, 0);
            Vec::from_iter(self.names.iter().copied()),
            }
            }
            }
            });
            };
            };
        !self.symbols.is_empty()
        &mut self,
        &self,
        &self.theory
        (0..n).map(name).collect()
        (self.remaining(st) > 0).then(|| st.m.entry_type(self.ty, self.which, k, |_, j| earlier[j]))
        )
        );
        );
        .map_err(|resource| antt_terms::store::ResourceLimitExceeded {
        // (not the symbols: a value that they are put into is another than the one that a `let` holds)
        _ => match st.meta_at_the_head(v) {
        _ => Term,
        all.iter().map(|&it| st.name(it)).collect()
        app: App,
        app: App,
        atoms.iter().fold(Val::TOP, |all, &it| self.both(all, it))
        cod: Val,
        dom: Val,
        faces.into_iter().fold(v, |v, s| st.m.subst(v, s))
        for &s in self.faces.iter() {
        Form::CofSort => View::CofType,
        Form::Data(..) | Form::Record(..) => {
        Form::Ext(..) => View::Ext(v),
        Form::Interval => View::IType,
        Form::Pi(..) => View::Pi {
        Form::ProofSort(face) => View::PrfType(face),
        Form::RecTy(labels, _) => {
        Form::Sub(a, face, u) => View::SubTy([a, face, u]),
        Form::Type(_) => View::Type,
        found.unwrap_or(Err(DEAR))
        found.unwrap_or(Err(DEAR))
        id: RecordId,
        is.then(|| st.m.at_level(self.cx.env, level))
        it
        it if it.tag() == new::Tag::Dim => Dim,
        it if st.m.is_cof(it) => Cof,
        it.earlier.push(v);
        KCxt {
        KCxt {
        KCxt {
        let (at_sight, half) = (self.peek(v), self.m.meter.left() / 2);
        let (cx, names) = (
        let (cx, t) = st.taken_in(self.cx, t);
        let (cx, t) = st.taken_in(self.cx, t);
        let (cx, t) = st.taken_in(self.cx, t);
        let (k, earlier) = (self.earlier.len(), &self.earlier);
        let (mut names, x) = (self.names.clone(), st.m.at_index(cx.env, 0));
        let (mut theory, held) = (self.theory.clone(), st.m.held_by(s));
        let (name, ty) = (self.names[level as usize], st.m.type_at(self.cx, level));
        let (names, theory) = Default::default();
        let (ty, label) = (
        let (which, earlier) = (con.con, PVec::new());
        let (which, earlier) = (FIELDS, PVec::new());
        let [ty, a, b] = [ty, a, b].map(|v| {
        let all = (face != Val::TOP).then(|| st.clauses(face))?;
        let all = st.m.tele(self.ty, self.which);
        let all = st.m.terms.labels(st.m.labels(self.ty));
        let at_sight = self.peek(v);
        let binder = binder || st.m.kind_of(sort) == Some(Kind::ProofSort);
        let binder = sort == Val::INTERVAL || sort == Val::COF_SORT;
        let cube = x.tag() == new::Tag::Dim || st.m.is_cof(x);
        let cx = new::Cx::empty(Lenv::NONE);
        let cx = st.m.assume(self.cx, if binder { sort } else { ty }).0;
        let cx = st.m.define(self.cx, ty, v);
        let depth = self.cx.depth as usize;
        let dims = self.m.run_of(dims);
        let end = |face| match self.m.node(face) {
        let face = (self.theory.faces.iter()).fold(face, |face, &s| st.m.subst(face, s));
        let face = self.face_here(st, face);
        let face = self.face_here(st, face);
        let faces = Vec::from_iter(self.faces.iter().filter(of_the_cube).copied());
        let found = st.in_a_share(|st| st.m.check_in(cx, t, ty).map_err(|no| no.0));
        let found = st.in_a_share(|st| st.m.infer_in(cx, t).map_err(|no| no.0));
        let found = st.in_a_share(|st| st.m.sort_in(cx, t).map_err(|no| no.0));
        let holds = |(x, to): (u32, Val)| match st.m.view(to) {
        let image = |x: Val| {
        let is = level < self.cx.depth && matches!(st.m.entry_at(self.cx, level), Entry::Let);
        let label = self.m.name(&self.ts.name_str(label));
        let label = st.m.terms.labels(st.m.labels(self.ty))[self.earlier.len()];
        let labels = st.m.labels(self.ty);
        let level = self.cx.depth.checked_sub(index + 1)?;
        let mut all = std::collections::BTreeMap::new();
        let mut it = self.clone();
        let mut more = Vec::from_iter(st.m.greatest(held).map(|p| st.def(new::DefId(p.0))));
        let mut v = self.peek(v);
        let n = self.m.binds(ext);
        let name = |k| self.name(names.get(k).copied().unwrap_or_default());
        let names = self.m.terms.dimensions(self.m.text_in(ext));
        let of = |k: &KCxt, l| match (k.names[l as usize], st.m.at_level(k.plain, l)) {
        let of_the_cube = |s: &&Subst| st.m.entries(**s).next().is_some();
        let sort = st.force(ty).v;
        let symbols = st.m.holding(held);
        let ty = self.head_in_a_share(ty);
        let ty = self.next_type(st)?;
        let ty = ty.map(|it| st.solved(it));
        let under = |it: Clause| {
        levels: &[std::sync::Arc<str>],
        Lvl(self.cx.depth)
        match at_sight.neutral() {
        match at_sight.neutral() {
        match self.m.view(self.peek(v)) {
        matches!(
        matches!(self.m.kind_of(ty), Some(Kind::RecTy | Kind::Record)).then(|| Tele::of(ty))
        matches!(self.text(ext), new::Node::Ext(1, _, [[a, _], [b, _]])
        matches!(self.text(pi), new::Node::Pi(_, cod) if self.m.terms.mentions(cod, 0, 1))
        name: Name,
        names.push(name);
        Ok(match found.unwrap_or(Err(DEAR))? {
        Q::new(self.cx.depth)
        Reader::step(self);
        self.as_computed(v, drop)
        self.conv_at(st, Val::NONE, a, b)
        self.cx
        self.cx.env
        self.cx.held()
        self.faces.iter().all(|&s| st.m.entries(s).all(holds))
        self.faces.iter().eq(other.faces.iter())
        self.faces.iter().fold(v, |v, s| st.m.subst(v, *s))
        self.first_of_the_cube
        self.m.connected(1, a, b)
        self.m.family(ext, dims)
        self.m.field_by_name(ty, record, label)
        self.m.meter.left() / A_STEP
        self.m.meter.probe();
        self.m.meter.tick(A_STEP * steps);
        self.m.node(self.m.text_in(closure))
        self.m.pi_cod(pi, x)
        self.m.proj(v, label)
        self.probe_stack();
        self.symbols.contains(&symbol)
        self.theory == other.theory && self.of_the_cube == other.of_the_cube
        self.theory.put(st, v)
        self.var_lvl(v)
        self.with(st, cx, name)
        self.with(st, cx, name)
        self.within(self.steps_left() / 4, work)
        self.within(until.saturating_sub(self.steps()), work)
        shared
        Some((st.name(label), ty))
        Some(all.into_iter().map(under).collect())
        Some(Bound { name, ty })
        sort: SortRef,
        st.denied((cx, &names, levels), t, ty).err()?
        st.eval(self.cx.env, t)
        st.in_a_share(|st| st.m.conv(depth, ty, a, b)) == Some(true)
        st.later(self.cx.env, t)
        st.later(self.plain, face)
        st.m.at_index(self.cx.env, index)
        st.m.entails(Val::TOP, face)
        st.m.force(face)
        st.m.named_later(all)
        st.m.record_value(labels, &Vec::from_iter(self.earlier.iter().copied()))
        st.m.tele(self.ty, self.which).len() - self.earlier.len()
        st.quote_as_a_graph(self.q(), v, Unfolding::Nothing.into())
        st: &mut Reader<'_, '_>,
        super::meta::digest_of((all, Vec::from_iter(self.symbols.sorted())))
        t: TmId,
        Tele { ty, which, earlier }
        Tele { ty, which, earlier }
        theory.faces.push(s);
        ty: Option<Val>,
        until: u64,
        Val::STAR => Prf,
        w => view(st, w.v),
        w if w.glued && w.v.waits() => View::Other(w.v),
        while let Some(symbol) = more.pop() {
        while v.stuck() && self.m.is_frame(v) {
        work: impl FnOnce(&mut Self) -> T,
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
        })
        });
        },
        },
        };
        };
        };
        };
        };
    ) -> Option<antt_terms::Error> {
    ) -> Option<T> {
    // Faces.
    /// `a ∧ b`.
    /// `cod`: the Π itself, for [`Reader::inst`]
    /// `Val::NONE`: its type is not known.
    /// A cofibration's value, with no face put in, which keeps how it is written.
    /// a record type of two fields or more whose labels are `0`, `1`, …: the surface's `×`
    /// A value of a context around, as it is under these faces.
    /// A value of a context around, or of this one with no face put in, as it is here.
    /// all that hold
    /// An extension type of one dimension with a face at each end, in order.
    /// any other record type with no name
    /// As it stands, through what has been computed.
    /// headed by a metavariable that is open
    /// how many dimensions and cofibrations it binds
    /// in turn
    /// Of a record type in head form.
    /// Of constructor `con` of a data type in head form.
    /// Of each, from the first, whether the type of a later one names it.
    /// The context under each clause that can hold. None: the face holds.
    /// The head form, or the value as it stands if that is dear.
    /// The level of the first dimension or cofibration.
    /// The level of the variable that it is.
    /// The names of an extension type's dimensions.
    /// The next field of a record type.
    /// The record of the values so far, which are all.
    /// The same by a direct run, as the elaboration has computed it, within half of the steps that are left.
    /// the same entries, with no face put in
    /// The same for two that assume the same.
    /// The same, to be computed with: the symbols hold too.
    /// The text of a closure.
    /// The type of a field of `record : ty`.
    /// The type of the next.
    /// the type, the face, the partial element
    /// The variable at the head of a stuck value, as it stands.
    /// What `work` gives within a quarter of the steps that are left: words say less before they run out.
    /// What `work` gives, if it ends before the task has taken so many steps.
    /// What the entry at this level is defined as.
    /// What the rules refuse of `t`, which holds no metavariable, at `ty` or as a type.
    /// Whether `here` holds all that this holds, which names no variable from the level `shared` on.
    /// Whether a Π is dependent.
    /// Whether the binder at level `shared - 1`, which both have, is one by its name and its type as it was bound.
    /// With calls and solved metavariables folded, as a graph.
    /// 𝕀, 𝔽 or a sort of proofs, as it stands.
    Binder,
    CofType,
    cx: new::Cx,
    Data {
    earlier: PVec<Val>,
    Ext(Val),
    faces: PVec<Subst>,
    first_of_the_cube: Option<u32>,
    Flex(MetaId, Val),
    fn eq(&self, other: &Theory) -> bool {
    fn face_here(&self, st: &mut Reader<'_, '_>, face: Val) -> Val {
    fn probe(&mut self) {
    fn step(&mut self) {
    fn with(&self, st: &mut Reader<'_, '_>, cx: new::Cx, name: Name) -> KCxt {
    IType,
    Kan,
    Labeled(Tele),
    let limits = st.g.limits();
    let v = st.head_in_a_share(v);
    match st.m.view(v) {
    match st.peek(entry) {
    match st.through_solutions(v) {
    names: PVec<Name>,
    of_the_cube: u32,
    Other(Val),
    Pi {
    plain: Env,
    Pre,
    PrfType(Val),
    pub args: Vec<Val>,
    pub fn advance(&self, v: Val) -> Tele {
    pub fn assumes_as(&self, other: &KCxt) -> bool {
    pub fn bind(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> KCxt {
    pub fn check(&self, st: &mut Reader<'_, '_>, t: TmId, ty: Val) -> Result<(), &'static str> {
    pub fn check_sort(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Sort, &'static str> {
    pub fn cof(&self, st: &mut Reader<'_, '_>, face: TmId) -> Val {
    pub fn conv_at(&self, st: &mut Reader<'_, '_>, ty: Val, a: Val, b: Val) -> bool {
    pub fn conv_tp(&self, st: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
    pub fn define(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val, v: Val) -> KCxt {
    pub fn definition(&self, st: &Reader<'_, '_>, level: u32) -> Option<Val> {
    pub fn denied(
    pub fn digest(&self, st: &Reader<'_, '_>) -> u64 {
    pub fn empty() -> KCxt {
    pub fn entails(&self, st: &mut Reader<'_, '_>, face: Val) -> bool {
    pub fn entries(&self) -> new::Cx {
    pub fn env(&self) -> Env {
    pub fn eval(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
    pub fn first_of_the_cube(&self) -> Option<u32> {
    pub fn has_the_binder_of(&self, st: &Reader<'_, '_>, other: &KCxt, shared: u32) -> bool {
    pub fn held(&self) -> Held {
    pub fn here(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
    pub fn holds(&self, symbol: DefId) -> bool {
    pub fn holds_a_symbol(&self) -> bool {
    pub fn holds_in(&self, st: &Reader<'_, '_>, here: &Theory, shared: u32) -> bool {
    pub fn infer(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Val, &'static str> {
    pub fn labels(&self, st: &mut Reader<'_, '_>) -> Vec<Name> {
    pub fn lazy(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
    pub fn lookup(&self, st: &Reader<'_, '_>, index: u32) -> Option<Bound> {
    pub fn lvl(&self) -> Lvl {
    pub fn named_later(&self, st: &mut Reader<'_, '_>) -> Vec<bool> {
    pub fn next(&self, st: &mut Reader<'_, '_>) -> Option<(Name, Val)> {
    pub fn next_type(&self, st: &mut Reader<'_, '_>) -> Option<Val> {
    pub fn of(ty: Val) -> Tele {
    pub fn of_con(ty: Val, con: ConRef) -> Tele {
    pub fn put(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
    pub fn put_all(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
    pub fn q(&self) -> Q {
    pub fn quote(&self, st: &mut Reader<'_, '_>, v: Val) -> TmId {
    pub fn record(&self, st: &mut Reader<'_, '_>) -> Val {
    pub fn remaining(&self, st: &Reader<'_, '_>) -> usize {
    pub fn split(&self, st: &mut Reader<'_, '_>, face: Val) -> Option<Vec<(Clause, KCxt)>> {
    pub fn theory(&self) -> &Theory {
    pub fn under(&self, st: &mut Reader<'_, '_>, s: Subst) -> KCxt {
    pub fn value(&self, st: &Reader<'_, '_>, index: u32) -> Val {
    pub levels: LevelArgs,
    pub name: Name,
    pub ty: Val,
    pub whole: Val,
    pub(crate) fn all_of(&mut self, atoms: &[Val]) -> Val {
    pub(crate) fn both(&mut self, a: Val, b: Val) -> Val {
    pub(crate) fn broken_off_at<T>(
    pub(crate) fn dims(&mut self, ext: Val, dims: &[Val]) -> Val {
    pub(crate) fn ext_names(&mut self, ext: Val) -> Vec<Name> {
    pub(crate) fn field_type(&mut self, ty: Val, record: Val, label: Name) -> Option<Val> {
    pub(crate) fn head_by_a_direct_run(&mut self, v: Val) -> Val {
    pub(crate) fn head_in_a_share(&mut self, v: Val) -> Val {
    pub(crate) fn head_variable(&self, v: Val) -> Option<Lvl> {
    pub(crate) fn in_a_share<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn inst(&mut self, pi: Val, x: Val) -> Val {
    pub(crate) fn is_a_binder_sort(&self, ty: Val) -> bool {
    pub(crate) fn is_a_type_of_paths(&self, ext: Val) -> bool {
    pub(crate) fn names_its_variable(&self, pi: Val) -> bool {
    pub(crate) fn peek(&self, v: Val) -> Val {
    pub(crate) fn probe_stack(&self) {
    pub(crate) fn proj(&mut self, v: Val, label: Name) -> Val {
    pub(crate) fn record_tele(&mut self, ty: Val) -> Option<Tele> {
    pub(crate) fn step_by(&mut self, steps: u64) {
    pub(crate) fn steps_left(&self) -> u64 {
    pub(crate) fn text(&self, closure: Val) -> new::Node<'_> {
    pub(crate) fn var_lvl(&self, v: Val) -> Option<Lvl> {
    Record {
    RecTy(Tele),
    st.catch(limits, work)
    st: &mut Reader<'a, 'h>,
    SubTy([Val; 3]),
    symbols: std::rc::Rc<crate::hash::Set<DefId>>,
    theory: Theory,
    ty: Val,
    Type,
    use crate::elab::LevelKind::*;
    which: u32,
    work: impl FnOnce(&mut Reader<'a, 'h>) -> T,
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
    },
    },
    },
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Default)]
) -> Result<T, antt_terms::store::ResourceLimitExceeded> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The typing context of what is shown, over the elaborator's values, and the head forms that words go by.
/// [`view`], but a definition at arguments is [`View::Other`] and is not unfolded.
/// A declared type at its arguments.
/// The fields of a record type, or of a constructor, from one on.
/// What `work` gives, or the limit that it met. The task may go on.
/// What a type is a type of.
/// What an entry of an environment is a variable or a value of.
/// What has been assumed.
const DEAR: &str = "ResourceLimit";
impl crate::elab::termmap::Steps for Reader<'_, '_> {
impl KCxt {
impl PartialEq for Theory {
impl Reader<'_, '_> {
impl Tele {
impl Theory {
pub enum Sort {
pub enum View {
pub fn kind_of(st: &Reader<'_, '_>, entry: Val) -> crate::elab::LevelKind {
pub fn view(st: &mut Reader<'_, '_>, v: Val) -> View {
pub fn view_unless_defined(st: &mut Reader<'_, '_>, v: Val) -> View {
pub struct App {
pub struct Bound {
pub struct KCxt {
pub struct Tele {
pub struct Theory {
pub(crate) fn caught<'a, 'h, T>(
pub(crate) use antt_terms::value::Lvl;
pub(crate) use antt_values::{Scope as Env, Val, View as Form};
pub(crate) use crate::values::read::Reader;
pub(crate) use crate::values::read::{How, Q, Unfolding};
pub(crate) use crate::values::walk::Clause;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, MetaId, Name, RecordId, SortRef, Tm, TmId};
use antt_values::{self as new, Entry, FIELDS, Held, Kind, Lenv, Subst};
use crate::pvec::PVec;
use crate::values::read::{A_STEP, METAS};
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
