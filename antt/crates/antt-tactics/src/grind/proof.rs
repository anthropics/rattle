




















































                    _ => self.proofs.valued.get(&it).copied(),
                    _ => self.value_written(whole)?,
                    let its = self.bound(case.under, &[], case.body);
                    Of::Type(of) => self.as_value(whole, of),
                    Pf::Val(..) | Pf::Term(_) | Pf::Tm(_) => self.value_written(it),
                    self.proofs.both(all, its)
                    self.proofs.valued.insert(p, it);
                (named.iter()).fold(none, |it, &x| proofs.both(it, proofs.var(x).needs))
                _ => return known,
                if self.is_written(whole) {
                let all = all.into_iter().map(written).collect::<Option<Vec<_>>>()?;
                let all = Vec::from_iter([f].into_iter().chain(args.iter().copied()));
                let atoms = super::sums::atoms_of(self, &[*a, *b]);
                let first = self.with_proofs(types, [it.on]);
                let it = self.read(ty, Val::NONE);
                let it = self.tc.m.apps(all[0], all[1..].iter().copied());
                let it = self.tc.m.later_in(self.call.cx.env, t);
                let it = self.tc.m.proj(record, label);
                let proofs = &mut self.proofs;
                let record = match self.proofs.row(whole).of {
                let types = self.with_values(none, &[it.ty, it.goal]);
                let written = |it| match self.proofs.row(it).is {
                Of::Path(a, b) if self.proofs.row(known).of != of => is = Pf::At(known, a, b),
                return it.each.iter().fold(first, |all, case| {
                self.descend();
                self.proofs.valued.insert(p, it);
                self.proofs.valued.insert(p, it);
                self.shown(it)
                self.tc.m.open(all[0]).stuck().then_some(())?;
                self.with_terms(none, &atoms)
                Some(it)
                Some(it)
                Some(it)
                || (self.bound_in(it).into_iter()).all(|x| self.is_bound_here(x)))
                }
                });
                };
                };
            && (!matches!(is, Pf::Rec(..) | Pf::Con(..)) || self.proofs.row(known).of == of)
            && (self.proofs.named.is_empty()
            // (a path that was noted without these ends is noted again with them)
            [p] => *p,
            _ => 0,
            _ => None,
            _ => none,
            _ => self.pf(Pf::At(p, a, b), Of::Path(a, b)),
            _ => self.pf(Pf::Moved(path, it), Of::Type(to)),
            _ => self.pf(Pf::Sym(p), Of::Path(b, a)),
            _ => self.pf(Pf::Trans(all.into()), Of::Path(a, b)),
            _ => unreachable!("a path with its ends"),
            _ if let Some(&known) = self.proofs.valued.get(&p) => Some(known),
            false => self.pf(Pf::Absurd(p, empty, goal), Of::Type(goal)),
            false => {
            is,
            let more = self.needs(n);
            let more = self.needs_of(v);
            level,
            match of {
            name,
            needs,
            Of::Path(a, b) => (a, b),
            Of::Path(a, b) => self.with_terms(needs, &[a, b]),
            Of::Path(x, y) if (x, y) == (a, b) => p,
            Of::Type(ty) => self.with_values(needs, &[ty]),
            Of::Untold => needs,
            Pf::Along(_, all, _) => all.len(),
            Pf::Along(_, ref paths, _) if paths.is_empty() => self.converts(b, a),
            Pf::Along(a, _, b) => self.with_terms(none, &[*a, *b]),
            Pf::App(_, all) | Pf::Rec(_, all) | Pf::Con(_, all) => all.len(),
            Pf::App(f, ref args) => {
            Pf::Cases(it) => it.each.iter().map(|it| 4 + it.fields.len()).sum(),
            Pf::Cases(it) => {
            Pf::Lam(_, all, _) => all.len(),
            Pf::Lam(under, vars, body) => return self.bound(*under, vars, *body),
            Pf::Line(_, _, named, _) => {
            Pf::Proj(whole, label) => {
            Pf::Refl(_) => it,
            Pf::Refl(_) => p,
            Pf::Same(a, b) => {
            Pf::Sym(q) => q,
            Pf::Term(n) => Some(self.shown(n)),
            Pf::Term(n) | Pf::Refl(n) => self.needs(*n),
            Pf::Tm(t) => {
            Pf::Trans(all) | Pf::Refuted(_, all) | Pf::Line(.., all) => all.len(),
            Pf::Val(a, b) | Pf::Absurd(_, a, b) => self.with_values(none, &[*a, *b]),
            Pf::Val(v, _) => Some(v),
            return it;
            return self.proofs.var(x).val;
            self.proofs.both(it, more)
            self.proofs.both(it, more)
            self.toil(1 + size / 8);
            true => p,
            true => ty,
            ty,
            val,
            || self.proofs.valued.contains_key(&p)
            }
            }
            }
            }
            }
            }
            }
            }
        &self.rows[p.0 as usize]
        &self.vars[x.0 as usize]
        (all.into_iter()).fold(needs, |it, p| proofs.both(it, proofs.row(p).needs))
        (all.iter()).fold(needs, |it, &n| {
        (all.iter()).fold(needs, |it, &v| {
        (self.cx, self.proofs.deepest) = (cx, self.proofs.deepest.max(cx.depth));
        (self.proofs.var_at).insert((level, self.tc.m.binder_of(val)), x);
        (self.proofs.vars).push(Var {
        (x, val)
        // (a proof from another place may name a variable that stood for a term there)
        // (a type that was noted in another case may be spelled with a variable that it drops)
        if let Some(it) = self.value_written(p)
        if let Some(x) = had.filter(|&x| self.is_bound_here(x)) {
        it
        it as u64
        it.level < self.cx.depth && self.tc.m.at_level(self.cx.env, it.level) == it.val
        let (a, b) = (self.ends_of(all[0]).0, self.ends_of(all[all.len() - 1]).1);
        let (a, b) = self.ends_of(p);
        let (cx, val) = self.tc.m.assume_so(self.cx, ty, false);
        let (level, x) = (self.cx.depth, V(self.proofs.vars.len() as u32));
        let (val, ty) = (self.proofs.var(x).val, self.proofs.var(x).ty);
        let (x, val) = self.one_more(Bound::For(p), self.proofs.row(p).needs, Name(0), ty);
        let all = (vars.iter()).fold(first, |it, &x| proofs.both(it, proofs.var(x).needs));
        let f = self.kit.call(self.tc, k, &[]);
        let f = self.pf(Pf::Tm(f), Of::Untold);
        let first = proofs.row(body).needs;
        let had = self.proofs.named.get(&p).copied();
        let it = match self {
        let it = P(self.proofs.rows.len() as u32);
        let it = self.proofs.var(x);
        let needs = match of {
        let needs = self.needed_by(&is);
        let needs = self.with_values(own, &[ty]);
        let none = Needs::default();
        let of = ty.some().map_or(Of::Untold, Of::Type);
        let own = match is {
        let own = Needs(self.proofs.sets.over(under.0, 0));
        let proofs = &mut self.proofs;
        let proofs = &mut self.proofs;
        let size = is.size();
        let ty = match self.is_in_scope(ty) {
        match all {
        match empty == goal {
        match self.proofs.row(p).is {
        match self.proofs.row(p).is {
        match self.proofs.row(p).of {
        match self.proofs.row(p).of {
        match self.proofs.row(path).is {
        matches!(self.proofs.row(p).is, Pf::Val(..) | Pf::Term(_))
        Needs(self.sets.both(a.0, b.0))
        Needs(self.sets.without(a.0, place.0))
        proofs.without(all, under)
        self.app(f, args, of)
        self.as_unknown(p, ty)
        self.has(self.row(p).needs, place)
        self.one_more(Bound::Binder, own, name, ty)
        self.pf(Pf::Along(a, [].into(), b), Of::Path(a, b))
        self.pf(Pf::Along(a, paths.into(), b), Of::Path(a, b))
        self.pf(Pf::App(f, args.into()), of)
        self.pf(Pf::Lam(under, vars.into(), body), of)
        self.pf(Pf::Refl(n), Of::Path(n, n))
        self.pf(Pf::Term(n), Of::Untold)
        self.pf(Pf::Val(ty, Val::NONE), Of::Untold)
        self.pf(Pf::Val(v, ty), of)
        self.places(it).find(|&it| it <= place) == Some(place)
        self.probe();
        self.proofs.known.insert(is.clone(), it);
        self.proofs.named.insert(p, x);
        self.proofs.places += 1;
        self.proofs.rows.push(Row { is, of, needs });
        self.rows.len() * 200 + self.vars.len() * 100 + self.sets.bytes()
        self.sets.members(it.0).map(Under)
        self.toil(32);
        self.toil(8 + size);
        self.val(val, ty)
        self.with_proofs(own, is.rows())
        Under(self.proofs.places)
        val
        while let Some(&known) = self.proofs.known.get(&is)
        {
        {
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
        };
        };
        };
        };
    /// `it`, an element of the type at which the path begins, at the type `to` at which it ends.
    /// a depth above the levels of all variables
    /// A member of `arith`, applied.
    /// A new place at which to bind variables.
    /// a path at the type of its ends
    /// A path by its body, a term of the context of this depth, then a variable for each path, then the dimension; with the search's
    /// A path from the first term, which has these paths in place of its parts at these places. Each begins at its part, and the whole
    /// a path, noted with its ends
    /// a term of the context in which the search began
    /// A type as a term.
    /// A value of type `ty`.
    /// a value with its type, which is `NONE` if the value tells it or is itself a type
    /// A variable that stands for the term from here on in this case.
    /// An element moved along a path of types.
    /// by level and binder
    /// ends in what converts with the second term.
    /// From a path between two values of one constructor: the path between their fields at this position.
    /// From a path between values of two constructors, or two numerals: ⊥.
    /// From an element of this empty type, one of that type.
    /// How many parts it lists.
    /// It has a value of its own, the same in all cases, and needs no variable to stand for it.
    /// It stands for this term, of which the search knows the type alone.
    /// Joins one path or more, each of which begins where the one before ends.
    /// Notes a proof. Equal ones share a row, and the type that was first given stands, unless the term may have several.
    /// one for each constructor of the sort
    /// One more variable of the context in hand, a term of type `ty`.
    /// proofs that the indices are the constructor's, if the type has any and the case knows of them
    /// The ends of a path that was noted with them.
    /// The innermost first.
    /// The path between two terms that convert.
    /// The path from `a` to `b` with these paths in place of `a`'s parts.
    /// the proof that `on` is the constructor at the fields
    /// The same proof, noted as a path between these terms, with which its ends convert.
    /// The term as a value: itself if it is one, else a variable that stands for it from here on in this case.
    /// the values of rows that the text could write: its terms, their fields and their calls
    /// two numbers that are equal once both are multiplied out
    /// variables that it names.
    /// What the body and the types of the variables name outside `under`.
    /// ⊥, from these facts and the refutation that numbers.rs keeps under this number
    Absurd(P, Val, Val),
    Along(N, Rc<[(u32, P)]>, N),
    Apart(P),
    App(P, Rc<[P]>),
    At(P, N, N),
    Binder,
    Cases(Rc<Cases>),
    Con(ConId, Rc<[P]>),
    Field(P, u32),
    fn bound(&mut self, under: Under, vars: &[V], body: P) -> Needs {
    fn needed_by(&mut self, is: &Pf) -> Needs {
    fn one_more(&mut self, is: Bound, own: Needs, name: Name, ty: Val) -> (V, Val) {
    fn size(&self) -> u64 {
    fn value_written(&mut self, p: P) -> Option<Val> {
    fn with_proofs(&mut self, needs: Needs, all: impl IntoIterator<Item = P>) -> Needs {
    fn with_terms(&mut self, needs: Needs, all: &[N]) -> Needs {
    fn with_values(&mut self, needs: Needs, all: &[Val]) -> Needs {
    fn without(&mut self, a: Needs, place: Under) -> Needs {
    For(P),
    known: Map<Pf, P>,
    Lam(Under, Rc<[V]>, P),
    Line(Tm, u32, Rc<[V]>, Rc<[P]>),
    Moved(P, P),
    named: Map<P, V>,
    Path(N, N),
    places: u32,
    Proj(P, Name),
    pub body: P,
    pub deepest: u32,
    pub each: Vec<Case>,
    pub fields: Vec<V>,
    pub fn a_place(&mut self) -> Under {
    pub fn a_type(&mut self, ty: Val) -> P {
    pub fn absurd(&mut self, (p, empty): (P, Val), goal: Val) -> P {
    pub fn along(&mut self, a: N, paths: &[(u32, P)], b: N) -> P {
    pub fn app(&mut self, f: P, args: &[P], of: Of) -> P {
    pub fn as_path(&mut self, p: P, a: N, b: N) -> P {
    pub fn as_unknown(&mut self, p: P, ty: Val) -> Val {
    pub fn as_value(&mut self, p: P, ty: Val) -> Val {
    pub fn bind(&mut self, under: Under, name: Name, ty: Val) -> (V, Val) {
    pub fn both(&mut self, a: Needs, b: Needs) -> Needs {
    pub fn by(&mut self, k: K, args: &[P], of: Of) -> P {
    pub fn bytes(&self) -> usize {
    pub fn converts(&mut self, a: N, b: N) -> P {
    pub fn ends_of(&self, p: P) -> (N, N) {
    pub fn has(&self, it: Needs, place: Under) -> bool {
    pub fn is_written(&self, p: P) -> bool {
    pub fn lam(&mut self, under: Under, vars: &[V], body: P, of: Of) -> P {
    pub fn moved(&mut self, path: P, it: P, to: Val) -> P {
    pub fn names(&self, p: P, place: Under) -> bool {
    pub fn pf(&mut self, mut is: Pf, of: Of) -> P {
    pub fn places(&self, it: Needs) -> impl Iterator<Item = Under> {
    pub fn refl(&mut self, n: N) -> P {
    pub fn row(&self, p: P) -> &Row {
    pub fn sym(&mut self, p: P) -> P {
    pub fn term(&mut self, n: N) -> P {
    pub fn trans(&mut self, all: &[P]) -> P {
    pub fn val(&mut self, v: Val, ty: Val) -> P {
    pub fn var(&self, x: V) -> &Var {
    pub fn variable(&mut self, x: V) -> P {
    pub goal: Val,
    pub indices: Vec<V>,
    pub is: Bound,
    pub is: Option<V>,
    pub is: Pf,
    pub level: u32,
    pub name: Name,
    pub needs: Needs,
    pub needs: Needs,
    pub of: Of,
    pub on: P,
    pub rows: Vec<Row>,
    pub sets: Sets,
    pub ty: Val,
    pub ty: Val,
    pub under: Under,
    pub val: Val,
    pub var_at: Map<(u32, u32), V>,
    pub vars: Vec<Var>,
    pub(super) fn is_bound_here(&self, x: V) -> bool {
    Rec(Labels, Rc<[P]>),
    Refl(N),
    Refuted(u32, Rc<[P]>),
    Same(Ex, Ex),
    Sym(P),
    Term(N),
    Tm(Tm),
    Trans(Rc<[P]>),
    Type(Val),
    Untold,
    Val(Val, Val),
    valued: Map<P, Val>,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
#[derive(PartialEq, Eq, Hash, Debug)]
#[derive(PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proofs as they are noted: a graph that outlasts the cases, and is written as a term only once the goal is proved (write.rs).
/// A place where variables are bound: a case, or a run of the goal's binders. An inner one has the greater number.
/// A proof, or any other term.
/// A variable that the search has bound.
/// The eliminator of `ty` at `on`, into a goal that does not name it.
/// The places whose variables a term names: the number of a set (sets.rs). 0 is the empty one.
/// The type of a term, as far as it is at hand.
impl Pf {
impl Proofs {
impl Search<'_, '_, '_> {
pub enum Bound {
pub enum Of {
pub enum Pf {
pub struct Case {
pub struct Cases {
pub struct Needs(u32);
pub struct P(pub u32);
pub struct Proofs {
pub struct Row {
pub struct Under(pub u32);
pub struct V(pub u32);
pub struct Var {
use antt_values::{ConId, Labels, Map, Name, Tm, Val};
use crate::omega::kit::K;
use crate::omega::write::Ex;
use std::rc::Rc;
use super::Search;
use super::sets::Sets;
use super::terms::N;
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
