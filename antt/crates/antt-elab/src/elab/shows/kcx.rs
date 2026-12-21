// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing context of what is shown, over the elaborator's values, and the head forms that words go by.

use crate::pvec::PVec;
pub(crate) use crate::values::read::Reader;
use crate::values::read::{A_STEP, METAS};
pub(crate) use crate::values::read::{How, Q, Unfolding};
pub(crate) use crate::values::walk::Clause;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, MetaId, Name, RecordId, SortRef, Tm, TmId};
pub(crate) use antt_terms::value::Lvl;
use antt_values::{self as new, Entry, FIELDS, Held, Kind, Lenv, Subst};
pub(crate) use antt_values::{Scope as Env, Val, View as Form};

#[derive(Clone)]
pub struct KCxt {
    cx: new::Cx,
    /// the same entries, with no face put in
    plain: Env,
    names: PVec<Name>,
    first_of_the_cube: Option<u32>,
    /// how many dimensions and cofibrations it binds
    of_the_cube: u32,
    theory: Theory,
}

/// What has been assumed.
#[derive(Clone, Default)]
pub struct Theory {
    /// in turn
    faces: PVec<Subst>,
    /// all that hold
    symbols: std::rc::Rc<crate::hash::Set<DefId>>,
}

impl PartialEq for Theory {
    fn eq(&self, other: &Theory) -> bool {
        self.faces.iter().eq(other.faces.iter())
    }
}

impl Theory {
    pub fn holds(&self, symbol: DefId) -> bool {
        self.symbols.contains(&symbol)
    }

    /// The same for two that assume the same.
    pub fn digest(&self, st: &Reader<'_, '_>) -> u64 {
        let mut all = std::collections::BTreeMap::new();
        for &s in self.faces.iter() {
            all.values_mut().for_each(|to: &mut u64| {
                let level = match st.m.view(Val(*to)) {
                    Form::Dim(l) => Some(l),
                    _ => None,
                };
                *to =
                    st.m.entries(s)
                        .find(|it| Some(it.0) == level)
                        .map_or(*to, |it| it.1.0);
            });
            all.extend(st.m.entries(s).map(|(x, to)| (x, to.0)));
        }
        super::meta::digest_of((all, Vec::from_iter(self.symbols.sorted())))
    }

    pub fn holds_a_symbol(&self) -> bool {
        !self.symbols.is_empty()
    }

    /// A value of a context around, as it is under these faces.
    pub fn put(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        // (not the symbols: a value that they are put into is another than the one that a `let` holds)
        let of_the_cube = |s: &&Subst| st.m.entries(**s).next().is_some();
        let faces = Vec::from_iter(self.faces.iter().filter(of_the_cube).copied());
        faces.into_iter().fold(v, |v, s| st.m.subst(v, s))
    }

    /// The same, to be computed with: the symbols hold too.
    pub fn put_all(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        self.faces.iter().fold(v, |v, s| st.m.subst(v, *s))
    }

    /// Whether `here` holds all that this holds, which names no variable from the level `shared` on.
    pub fn holds_in(&self, st: &Reader<'_, '_>, here: &Theory, shared: u32) -> bool {
        let image = |x: Val| {
            let put = |x: Val, &s| match st.m.view(x) {
                Form::Dim(l) | Form::CofVar(l) => {
                    st.m.entries(s).find(|it| it.0 == l).map_or(x, |it| it.1)
                }
                _ => x,
            };
            here.faces.iter().fold(x, put)
        };
        let holds = |(x, to): (u32, Val)| match st.m.view(to) {
            Form::Top => x < shared && image(Val::cof_var(x)) == to,
            Form::Dim(y) if y >= shared => false,
            _ => x < shared && image(Val::dim(x)) == image(to),
        };
        self.faces.iter().all(|&s| st.m.entries(s).all(holds))
            && !self.symbols.any(|it| !here.holds(*it))
    }
}

/// What an entry of an environment is a variable or a value of.
pub fn kind_of(st: &Reader<'_, '_>, entry: Val) -> crate::elab::LevelKind {
    use crate::elab::LevelKind::*;
    match st.peek(entry) {
        Val::STAR => Prf,
        it if it.tag() == new::Tag::Dim => Dim,
        it if st.m.is_cof(it) => Cof,
        _ => Term,
    }
}

impl crate::elab::termmap::Steps for Reader<'_, '_> {
    fn step(&mut self) {
        Reader::step(self);
    }

    fn probe(&mut self) {
        self.probe_stack();
    }
}

#[derive(Clone, Copy)]
pub struct Bound {
    pub name: Name,
    pub ty: Val,
}

/// What a type is a type of.
pub enum Sort {
    Kan,
    Pre,
    Binder,
}

const DEAR: &str = "ResourceLimit";

impl KCxt {
    pub fn empty() -> KCxt {
        let cx = new::Cx::empty(Lenv::NONE);
        let (names, theory) = Default::default();
        KCxt {
            cx,
            plain: cx.env,
            first_of_the_cube: None,
            of_the_cube: 0,
            names,
            theory,
        }
    }

    pub fn theory(&self) -> &Theory {
        &self.theory
    }

    /// The level of the first dimension or cofibration.
    pub fn first_of_the_cube(&self) -> Option<u32> {
        self.first_of_the_cube
    }

    pub fn lvl(&self) -> Lvl {
        Lvl(self.cx.depth)
    }

    pub fn env(&self) -> Env {
        self.cx.env
    }

    pub fn q(&self) -> Q {
        Q::new(self.cx.depth)
    }

    pub fn held(&self) -> Held {
        self.cx.held()
    }

    pub fn lookup(&self, st: &Reader<'_, '_>, index: u32) -> Option<Bound> {
        let level = self.cx.depth.checked_sub(index + 1)?;
        let (name, ty) = (self.names[level as usize], st.m.type_at(self.cx, level));
        Some(Bound { name, ty })
    }

    pub fn value(&self, st: &Reader<'_, '_>, index: u32) -> Val {
        st.m.at_index(self.cx.env, index)
    }

    /// What the entry at this level is defined as.
    pub fn definition(&self, st: &Reader<'_, '_>, level: u32) -> Option<Val> {
        let is = level < self.cx.depth && matches!(st.m.entry_at(self.cx, level), Entry::Let);
        is.then(|| st.m.at_level(self.cx.env, level))
    }

    fn with(&self, st: &mut Reader<'_, '_>, cx: new::Cx, name: Name) -> KCxt {
        let (mut names, x) = (self.names.clone(), st.m.at_index(cx.env, 0));
        names.push(name);
        let cube = x.tag() == new::Tag::Dim || st.m.is_cof(x);
        KCxt {
            cx,
            plain: st.m.push_on(self.plain, x),
            first_of_the_cube: (self.first_of_the_cube).or(cube.then_some(self.cx.depth)),
            of_the_cube: self.of_the_cube + u32::from(cube),
            names,
            theory: self.theory.clone(),
        }
    }

    pub fn entries(&self) -> new::Cx {
        self.cx
    }

    /// `Val::NONE`: its type is not known.
    pub fn bind(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> KCxt {
        let sort = st.force(ty).v;
        let binder = sort == Val::INTERVAL || sort == Val::COF_SORT;
        let binder = binder || st.m.kind_of(sort) == Some(Kind::ProofSort);
        let cx = st.m.assume(self.cx, if binder { sort } else { ty }).0;
        self.with(st, cx, name)
    }

    pub fn define(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val, v: Val) -> KCxt {
        let cx = st.m.define(self.cx, ty, v);
        self.with(st, cx, name)
    }

    pub fn eval(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
        st.eval(self.cx.env, t)
    }

    pub fn lazy(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
        st.later(self.cx.env, t)
    }

    /// With calls and solved metavariables folded, as a graph.
    pub fn quote(&self, st: &mut Reader<'_, '_>, v: Val) -> TmId {
        st.quote_as_a_graph(self.q(), v, Unfolding::Nothing.into())
    }

    pub fn infer(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Val, &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.infer_in(cx, t).map_err(|no| no.0));
        found.unwrap_or(Err(DEAR))
    }

    pub fn check(&self, st: &mut Reader<'_, '_>, t: TmId, ty: Val) -> Result<(), &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.check_in(cx, t, ty).map_err(|no| no.0));
        found.unwrap_or(Err(DEAR))
    }

    pub fn check_sort(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Sort, &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.sort_in(cx, t).map_err(|no| no.0));
        Ok(match found.unwrap_or(Err(DEAR))? {
            new::Sort::Kan(_) => Sort::Kan,
            new::Sort::Pre => Sort::Pre,
            new::Sort::Binder => Sort::Binder,
            new::Sort::Open(_) => return Err("CannotInfer"),
        })
    }

    /// What the rules refuse of `t`, which holds no metavariable, at `ty` or as a type.
    pub fn denied(
        &self,
        st: &mut Reader<'_, '_>,
        levels: &[std::sync::Arc<str>],
        t: TmId,
        ty: Option<Val>,
    ) -> Option<antt_terms::Error> {
        let (cx, names) = (
            st.taken_in(self.cx, t).0,
            Vec::from_iter(self.names.iter().copied()),
        );
        let ty = ty.map(|it| st.solved(it));
        st.denied((cx, &names, levels), t, ty).err()?
    }

    pub fn conv_tp(&self, st: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
        self.conv_at(st, Val::NONE, a, b)
    }

    pub fn conv_at(&self, st: &mut Reader<'_, '_>, ty: Val, a: Val, b: Val) -> bool {
        let [ty, a, b] = [ty, a, b].map(|v| {
            let v = self.here(st, v);
            st.solved(v)
        });
        let depth = self.cx.depth as usize;
        st.in_a_share(|st| st.m.conv(depth, ty, a, b)) == Some(true)
    }

    // Faces.

    /// A value of a context around, or of this one with no face put in, as it is here.
    pub fn here(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        self.theory.put(st, v)
    }

    fn face_here(&self, st: &mut Reader<'_, '_>, face: Val) -> Val {
        let face = (self.theory.faces.iter()).fold(face, |face, &s| st.m.subst(face, s));
        st.m.force(face)
    }

    pub fn entails(&self, st: &mut Reader<'_, '_>, face: Val) -> bool {
        let face = self.face_here(st, face);
        st.m.entails(Val::TOP, face)
    }

    pub fn under(&self, st: &mut Reader<'_, '_>, s: Subst) -> KCxt {
        let (mut theory, held) = (self.theory.clone(), st.m.held_by(s));
        theory.faces.push(s);
        let mut more = Vec::from_iter(st.m.greatest(held).map(|p| st.def(new::DefId(p.0))));
        while let Some(symbol) = more.pop() {
            #[expect(
                clippy::disallowed_methods,
                clippy::disallowed_fields,
                reason = "the machine has read the bounds"
            )]
            if std::rc::Rc::make_mut(&mut theory.symbols).insert(symbol) {
                let bound = st.g.def(symbol).and_then(|it| it.body.held());
                more.extend(
                    bound
                        .and_then(|it| st.ts.symbols_alone(it))
                        .into_iter()
                        .flatten(),
                );
            }
        }
        let symbols = st.m.holding(held);
        KCxt {
            cx: st.m.under(self.cx, s),
            plain: st.m.subst_scope(self.plain, symbols),
            names: self.names.clone(),
            first_of_the_cube: self.first_of_the_cube,
            of_the_cube: self.of_the_cube,
            theory,
        }
    }

