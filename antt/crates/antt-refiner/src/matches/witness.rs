// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witness (matches §17): of a value that does not hang on some variables, one that converts with it and does not name them.

use super::{Judge, K, V, X};
use crate::wait::On;
use antt_matches::sem::{Ask, Client, Rho, SegEntry, Segment, Subject, Typed};
use antt_matches::stop::Stopped;
use antt_matches::why::Fault;
use antt_tree::looks::Looks;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::Map;
use antt_values::value::{Atom, Imm, OPEN, atom_bit};
use antt_values::{
    Binder, BlankId, ConId, Cx, DefId, Kind, Lenv, Levels, Machine, Name, Node, Puts, Reach, Run,
    Tag, Tm, Val, View,
};

/// The variables that may not be named.
#[derive(Default)]
pub struct Barred<'a> {
    levels: Vec<u32>,
    atoms: Vec<Atom>,
    flags: u64,
    /// `Some`: what does not unfold is barred too, but an axiom, and so are open blanks
    constants: Option<&'a dyn Looks>,
}

impl<'a> Barred<'a> {
    /// Each is a variable of terms, of the interval or of cofibrations.
    pub fn of(m: &Machine, vars: impl IntoIterator<Item = Val>) -> Barred<'a> {
        let mut it = Barred::default();
        for x in vars {
            match atom(x) {
                Some(a) => {
                    it.atoms.push(a);
                    it.flags |= atom_bit(a);
                }
                None => {
                    it.levels.push(m.aux(x));
                    it.flags |= OPEN;
                }
            }
        }
        it.levels.sort_unstable();
        it
    }

    pub fn and_constants(self, looks: &'a dyn Looks) -> Barred<'a> {
        Barred {
            constants: Some(looks),
            ..self
        }
    }
}

fn atom(v: Val) -> Option<Atom> {
    match (v.tag(), v.as_imm()) {
        (Tag::Dim, _) => v.atom(),
        (_, Some((Imm::CofVar, x))) => Some(x),
        _ => None,
    }
}

/// Where the last attempt ended.
#[derive(Clone, Copy)]
pub enum Ended {
    /// at this part, with its type if it is no type
    At(Val, Option<Val>),
    Waits(BlankId),
}

pub struct Walk<'w, 'h> {
    m: &'w mut Machine<'h>,
    reach: &'w mut Reach,
    barred: &'w Barred<'w>,
    named: Map<Val, bool>,
    found: Map<(Val, Val), Option<Val>>,
    ended: Option<Ended>,
    /// a clause that names a barred variable was left out
    dropped: bool,
}

/// In place of a type: the part is a type.
const SORT: Val = Val::NONE;
/// In place of a type: the part is what a frame eliminates.
const PRINCIPAL: Val = Val::STAR;

impl<'w, 'h> Walk<'w, 'h> {
    pub fn new(m: &'w mut Machine<'h>, reach: &'w mut Reach, barred: &'w Barred<'w>) -> Self {
        Walk {
            m,
            reach,
            barred,
            named: Map::default(),
            found: Map::default(),
            ended: None,
            dropped: false,
        }
    }

    /// The witness of `v` at `ty`, or of the type `v`.
    pub fn witness(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Result<Val, Ended> {
        let found = self.walk(cx, v, ty.unwrap_or(SORT));
        found.ok_or(self.ended.unwrap_or(Ended::At(v, ty)))
    }

    /// The same, where it is not known that there is one: what was left out must not matter.
    pub fn if_any(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Option<Val> {
        let found = self.witness(cx, v, ty).ok()?;
        let (depth, ty) = (cx.depth as usize, ty.unwrap_or(SORT));
        (!self.dropped || self.m.conv(depth, ty, v, found)).then_some(found)
    }

    /// Whether the value, as it is spelled, may name a barred variable.
    pub fn names(&mut self, v: Val) -> bool {
        if self.barred.constants.is_some()
            && v.tag() > Tag::Lit
            && v.tag() != Tag::Var
            && v.flags() != 0
            && !self.m.is_cof(v)
        {
            return true;
        }
        if v.flags() & self.barred.flags == 0 {
            return false;
        }
        if let Some(x) = atom(v) {
            return self.barred.atoms.contains(&x);
        }
        if v.tag() == Tag::Var {
            return self.barred.levels.binary_search(&self.m.aux(v)).is_ok();
        }
        let least = self.barred.levels.first();
        if v.flags() & self.barred.flags == OPEN
            && least.is_none_or(|&x| x >= self.m.reach(v, self.reach))
        {
            return false;
        }
        if let Some(&known) = self.named.get(&v) {
            return known;
        }
        self.m.deeper();
        let it = match self.m.kind(v) {
            Kind::Moved | Kind::Put => {
                let v = self.m.open(v);
                self.names(v)
            }
            Kind::DimClo => {
                let z = self.m.fresh(v.flags() | self.barred.flags);
                let v = self.m.app(v, Val::dim(z));
                self.names(v)
            }
            _ if let now = self.m.peek(v)
                && now != v =>
            {
                self.names(now)
            }
            Kind::Link => self.m.entries_from(v, 0).into_iter().any(|x| self.names(x)),
            _ => self.m.parts(v).iter().any(|p| self.names(p)),
        };
        self.named.insert(v, it);
        it
    }

    fn end<T>(&mut self, v: Val, ty: Val) -> Option<T> {
        let ty = (ty != SORT && ty != PRINCIPAL).then_some(ty);
        self.ended = Some(Ended::At(v, ty));
        None
    }

    fn walk(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
        if !self.names(v) {
            return Some(v);
        }
        let v = self.m.open(v);
        if !self.names(v) {
            return Some(v);
        }
        if let Some(&known) = self.found.get(&(v, ty)) {
            return known;
        }
        self.m.deeper();
        let found = match ty {
            SORT | PRINCIPAL => self.by_form(cx, v, ty),
            _ => self.by_type(cx, v, ty),
        };
        self.found.insert((v, ty), found);
        found
    }

    /// `body`, a value of `inner`, as a term.
    fn text(&mut self, inner: Cx, body: Val) -> Tm {
        self.m.quote(inner, body)
    }

    fn lam(&mut self, cx: Cx, binder: Binder, body: Tm) -> Val {
        let t = self.m.out().lam(Name(0), binder, body);
        self.m.eval_in(cx.env, t)
    }

    /// For each clause of `phi` that names no barred dimension: the clause, and what `part` gives under it.
    fn branches<const N: usize>(
        &mut self,
        cx: Cx,
        phi: Val,
        values: [Val; N],
        mut part: impl FnMut(&mut Self, Cx, [Val; N]) -> Option<Tm>,
    ) -> Option<Vec<(Val, Tm)>> {
        let mut all = Vec::new();
        for s in self.m.clauses(phi) {
            let clause = self.m.clause(s);
            if self.names(clause) {
                self.dropped = true;
            } else {
                let (inner, values) = (self.m.under(cx, s), values.map(|v| self.m.subst(v, s)));
                all.push((clause, part(self, inner, values)?));
            }
        }
        Some(all)
    }

    /// One term that is right under all the branches.
    fn joined(&mut self, cx: Cx, branches: &[(Val, Tm)]) -> Tm {
        match branches {
            [first, rest @ ..] if rest.iter().all(|it| it.1 == first.1) => first.1,
            _ => {
                let rows = branches.iter().map(|&(c, t)| [self.m.quote(cx, c), t]);
                let rows = Vec::from_iter(rows);
                self.m.out().mk(Node::Sys(&rows))
            }
        }
    }

    /// A partial element on `phi`, of the type that `ty` gives there.
    fn partial(
        &mut self,
        cx: Cx,
        phi: Val,
        [u, of]: [Val; 2],
        ty: impl Fn(&mut Machine<'h>, Val) -> Val,
    ) -> Option<Val> {
        if !self.names(u) {
            return Some(u);
        }
        let all = self.branches(cx, phi, [u, of], |w, inner, [u, of]| {
            let (u, ty) = (w.m.app(u, Val::STAR), ty(w.m, of));
            let u = w.walk(inner, u, ty)?;
            Some(w.text(inner, u))
        })?;
        let body = self.joined(cx, &all);
        let t = self.m.out().mk(Node::Delay(body));
        Some(self.m.eval_in(cx.env, t))
    }

    /// A function of a dimension, whose values have this type.
    fn line(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Tm> {
        let (inner, z) = self.m.assume(cx, Val::INTERVAL);
        let at = self.m.app(line, z);
        let at = self.walk(inner, at, ty)?;
        Some(self.text(inner, at))
    }

    fn line_value(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Val> {
        if !self.names(line) {
            return Some(line);
        }
        let body = self.line(cx, line, ty)?;
        Some(self.lam(cx, Binder::Dim, body))
    }

    /// φ, line, φ, line…: a tube for each branch.
    fn tubes(&mut self, cx: Cx, tubes: Run<'h>, ty: Val) -> Option<Vec<Val>> {
        let mut all = Vec::new();
        for k in (0..tubes.len()).step_by(2) {
            let (phi, line) = (tubes.get(k), tubes.get(k + 1));
            if !self.names(phi) && !self.names(line) {
                all.extend([phi, line]);
                continue;
            }
            let each = self.branches(cx, phi, [line, ty], |w, inner, [l, ty]| {
                w.line(inner, l, ty)
            });
            for (clause, body) in each? {
                all.extend([clause, self.lam(cx, Binder::Dim, body)]);
            }
        }
        Some(all)
    }

    /// A dimension, a cofibration or a proof.
    fn atomic(&mut self, v: Val) -> Option<Val> {
        let v = self.m.force(v);
        if !self.names(v) {
            return Some(v);
        }
        if !self.m.is_cof(v) {
            return self.end(v, SORT);
        }
        let clauses = Vec::from_iter(self.m.clauses(v));
        let clauses = Vec::from_iter(clauses.into_iter().map(|s| self.m.clause(s)));
        let kept = Vec::from_iter(clauses.into_iter().filter(|&c| !self.names(c)));
        self.dropped = true;
        Some(self.m.cof_any(kept))
    }

    fn atomics(&mut self, all: Run<'h>) -> Option<Vec<Val>> {
        all.iter().map(|r| self.atomic(r)).collect()
    }

    fn run(&mut self, all: impl IntoIterator<Item = Val>) -> Run<'h> {
        let all = self.m.mk_tuple(all);
        self.m.parts(all)
    }

    /// From the type alone, or as its introduction.
    fn by_type(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
        let d = self.m.force(ty);
        if matches!(d, Val::INTERVAL | Val::COF_SORT) {
            return self.atomic(v);
        }
        let p = |w: &Self, k| w.m.part(d, k);
        match self.m.kind_of(d) {
            Some(Kind::ProofSort) => Some(Val::STAR),
            Some(Kind::Pi) => {
                let dom = self.m.pi_dom(d);
                if self.m.kind_of(dom) == Some(Kind::ProofSort) {
                    let phi = self.m.part(dom, 0);
                    let (inner, _) = self.m.assume(cx, dom);
                    let all = self.branches(inner, phi, [v, d], |w, inner, [v, d]| {
                        let (at, cod) = (w.m.app(v, Val::STAR), w.m.pi_cod(d, Val::STAR));
                        let at = w.walk(inner, at, cod)?;
                        Some(w.text(inner, at))
                    })?;
                    let (phi, body) = (self.atomic(phi)?, self.joined(inner, &all));
                    let phi = self.text(cx, phi);
                    return Some(self.lam(cx, Binder::Proof(phi), body));
                }
                let (inner, x) = self.m.assume(cx, dom);
                let (at, cod) = (self.m.app(v, x), self.m.pi_cod(d, x));
                let at = self.walk(inner, at, cod)?;
                let body = self.text(inner, at);
                Some(self.lam(cx, binder_at(dom), body))
            }
            Some(Kind::Ext) => {
                let (inner, dims) = self.dims_of(cx, d);
                let (family, at) = (self.m.family(d, dims), self.m.ext_app(v, dims, d));
                let at = self.walk(inner, at, family)?;
                let body = self.text(inner, at);
                let t = dims
                    .iter()
                    .fold(body, |t, _| self.m.out().mk(Node::ExtLam(t)));
                Some(self.m.eval_in(cx.env, t))
            }
            Some(Kind::Sub) => {
                let inside = match p(self, 1) {
                    Val::TOP => self.m.app(p(self, 2), Val::STAR),
                    _ => self.m.out_s(v),
                };
                let inside = self.walk(cx, inside, p(self, 0))?;
                Some(self.m.mk(Kind::InS, 0, [inside]))
            }
            Some(Kind::RecTy | Kind::Record) => {
                let labels = self.m.labels(d);
                let names = self.m.terms.labels(labels);
                if !names.is_empty()
                    && v.tag() == Tag::Call
                    && self.barred.constants.is_none()
                    && let Some(call) = self.constant(cx, v)
                {
                    return Some(call);
                }
                let mut fields = Vec::new();
                for (k, &label) in names.iter().enumerate() {
                    let (field, ty) = (self.m.proj(v, label), self.m.field_type(d, v, k));
                    fields.push(self.walk(cx, field, ty)?);
                }
                Some(self.m.mk(Kind::Rec, labels.0, fields))
            }
            Some(Kind::V) => {
                let (r, a, b) = (self.atomic(p(self, 0))?, p(self, 1), p(self, 2));
                let (phi, whole) = (self.m.cof_eq(r, Val::ZERO), self.m.mk(Kind::Delay, 0, [v]));
                let u = self.partial(cx, phi, [whole, a], |m, a| m.app(a, Val::STAR))?;
                let there = self.m.vproj(r, a, b, p(self, 3), v);
                let there = self.walk(cx, there, b)?;
                let (whole, ty) = (self.m.vin(r, u, there), self.walk(cx, d, SORT)?);
                Some(self.m.typed(whole, ty))
            }
            Some(Kind::HComType) => {
                let (r, s) = (self.atomic(p(self, 0))?, self.atomic(p(self, 1))?);
                let tubes = self.m.parts(d).from(4);
                let cap = self.m.cap(r, s, p(self, 3), tubes, v);
                let cap = self.walk(cx, cap, p(self, 3))?;
