// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The presentation of a constant: its telescope, and the shapes of proofs.
use crate::env::*;
use crate::level::{self, ItemId, Use};
use crate::names::names;
use crate::out::Mode;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};

pub type Sh = u32;
/// The outer structure of a proof's AnTT type. It goes with a Lean proposition that has this structure as written (see Tr::view).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    El,
    /// the record of the head constant
    Rec,
    /// the domain's shape if it is a proof
    Pi(Option<Sh>, Sh),
    Path,
    And(Sh, Sh), Iff(Sh, Sh), Or(Sh, Sh), Not(Sh),
    /// the body's; a bound proof is El
    Ex(Sh),
    True, False,
    /// a parameter that is a type (level::plain), at its arguments
    Var,
}
pub const EL: Sh = 0;
static SHAPES: LazyLock<RwLock<(Vec<Shape>, Map<Shape, Sh>)>> = LazyLock::new(|| {
    let mut m = Map::default();
    m.insert(Shape::El, 0);
    RwLock::new((vec![Shape::El], m))
});
#[derive(Default)]
pub struct Shapes { v: Vec<Shape>, m: Map<Shape, Sh> }
impl Shapes {
    pub fn get(&mut self, s: Sh) -> Shape {
        if s as usize >= self.v.len() { let n = self.v.len(); self.v.extend_from_slice(&SHAPES.read().unwrap().0[n..]) }
        self.v[s as usize]
    }
    pub fn mk(&mut self, s: Shape) -> Sh {
        if let Some(&i) = self.m.get(&s) { return i }
        if let Some(&i) = SHAPES.read().unwrap().1.get(&s) { self.m.insert(s, i); return i }
        let mut g = SHAPES.write().unwrap();
        let n = g.0.len() as Sh;
        let i = *g.1.entry(s).or_insert(n);
        if i == n { g.0.push(s) }
        self.m.insert(s, i);
        i
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PK {
    Data,
    /// A type or a family with so many arguments, unbundled. el: the argument is a proposition (a uniform use).
    Type { arity: u32, el: bool },
    Proof(Sh),
}
#[derive(Clone, Debug)]
pub struct Param { /// Lean's text has an arrow here
    pub anon: bool, pub name: String, pub mode: Mode, pub kind: PK, /// the name of its code, for a Type
    pub code: String, pub code_mode: Mode,
    /// In a hand-written code instance: the mode and name, and those of its code.
    pub coded: Option<(Mode, String, Option<(Mode, String)>)>,
    /// A proposition as a type (level::plain); its code is a Mere.
    pub plain: bool }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Res { Data, Former, Pred, Proof(Sh) }
#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Param>,
    pub res: Res,
    /// For each parameter: whether Main (or Code and Form) takes its code, and whether Coded does.
    pub takes: Vec<bool>,
    pub coded_takes: Vec<bool>,
    /// A type that shows its instances: its code does not look them up.
    pub rigid: bool,
    /// A predicate has a record.
    pub form: bool,
    /// At a use in a proof: the type parameters that get a proposition's form in this shape, where they would get El of it.
    pub forms: Vec<(usize, Sh)>,
    /// The body couldn't be translated, so all codes are taken.
    pub broken: bool,
}
impl Sig {
    /// With codes for the propositions.
    pub fn at_codes(&self) -> Sig { let mut s = self.clone(); for (i, p) in s.params.iter_mut().enumerate() { if p.plain { (p.kind, p.plain, s.takes[i]) = (PK::Data, false, false) } } s }
    /// The mode of a parameter, in the code instance or not.
    pub fn mode(&self, p: &Param, coded: bool) -> Mode { if coded && (p.mode == Mode::Explicit || self.rigid) { Mode::Implicit } else { p.mode } }
    /// A use has at least so many arguments.
    pub fn least(&self) -> usize {
        if self.res == Res::Former { return self.params.len() }
        self.params.iter().rposition(|p| p.mode != Mode::Explicit || match p.kind { PK::Data => false, PK::Proof(s) => s != EL, _ => true }).map_or(0, |k| k + 1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Style { Native, Stored }

type Cell = OnceLock<Result<Arc<Sig>, Fail>>;
static SIGS: LazyLock<Vec<Cell>> = LazyLock::new(|| env().names.iter().map(|_| Cell::new()).collect());
static OF_COPIES: LazyLock<Mutex<Map<ItemId, &'static Cell>>> = LazyLock::new(Default::default);
fn cell(i: ItemId) -> &'static Cell { SIGS.get(i as usize).unwrap_or_else(|| OF_COPIES.lock().unwrap().entry(i).or_insert_with(|| Box::leak(Default::default()))) }

/// A predicate that is no class: its form abbreviates El of its code.
pub fn light(c: Name) -> bool {
    (sealed(c) && !env().late.contains(&c) || crate::ind::as_data(c) || matches!(decl(c).kind, Kind::Def(..)) && !class_alias(c)) && !decl(c).class && !env().heads.contains(&c) && crate::base::all(c).is_empty() && env().former(decl(c).ty) == Some(false)
}
pub fn is_aux_proof(c: Name) -> bool {
    let s = show(c).rsplit('.').next().unwrap();
    s.starts_with("_proof_") || s.starts_with("proof_") && !s.starts_with("proof_irrel")
}
/// Its codes are computed from its proof, and not all taken.
pub fn lean_proof(c: Name) -> bool { is_aux_proof(c) || decl(c).instance }
/// The theorems of base/CODES.txt take only the codes that their proofs name, and so does what Lean made for them.
pub fn spare(c: Name) -> bool {
    static LIST: LazyLock<Set<&str>> = LazyLock::new(|| include_str!("../base/CODES.txt").lines().collect());
    let s = show(c);
    let s = s.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).map_or(s, |p| p.1);
    LIST.contains(s) || decl(c).range.is_none() && s.rsplit_once('.').is_some_and(|p| LIST.contains(p.0))
}
pub fn own_codes(c: Name) -> bool { lean_proof(c) || spare(c) }

impl Tr {
    pub fn sh(&mut self, s: Shape) -> Sh { self.shapes.mk(s) }
    pub fn shape(&mut self, s: Sh) -> Shape { self.shapes.get(s) }

    /// The written proposition, with ≠ ≥ > read as what they abbreviate.
    pub fn view(&mut self, p: E) -> E {
        let Some(c) = self.cx.head_const(p) else { return p };
        let k = &self.known;
        if c == k.ne || c == k.ge || c == k.gt {
            let (f, xs) = self.cx.spine(p);
            let Const(_, ls) = self.cx.n(f) else { unreachable!() };
            if xs.len() == if c == k.ne { 3 } else { 4 } {
                let v = self.cx.const_value(c, ls).unwrap();
                return self.cx.beta(v, &xs);
            }
        }
        p
    }
    pub fn has_form(&mut self, p: E) -> bool {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return false };
        let (_, s) = self.use_sig(c, ls);
        s.res == Res::Pred && s.form && s.params.len() == xs.len()
    }
    /// A parameter of the item that is a proposition, as a type.
    pub fn is_plain(&self, x: E) -> bool { matches!(self.cx.n(x), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| self.cx.is_zero(f.1))) }
    /// Its Sort.
    pub fn plain_sort(&mut self, x: E) -> L {
        let k = self.cx.level(x) as usize - 1;
        let n = level::plain(level::item_mask(self.l.item).0).iter().find(|p| p.0 == k).unwrap().1;
        let l = self.cx.lmk(LN::Param(n));
        self.cx.lsucc(l)
    }
    /// The shape of p inside the item whose signature has s for it.
    pub fn own_shape(&mut self, s: Sh, p: E) -> Sh { if level::plain(level::item_mask(self.l.item).0).is_empty() { s } else { self.shape_of(p, Style::Native, false) } }
    /// The shape of a written proposition.
    pub fn shape_of(&mut self, p: E, style: Style, inst: bool) -> Sh {
        let p = if style == Style::Native { self.view(p) } else { p };
        if let Pi(a, b) = self.cx.n(p) {
            if style == Style::Stored && !inst { return EL }
            let d = if self.cx.is_prop(a) { Some(if style == Style::Native { self.shape_of(a, style, false) } else { EL }) } else { None };
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.shape_of(b, style, inst);
            if style == Style::Stored && c == EL { return EL }
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        if style == Style::Native && self.is_plain(f) { return self.sh(Shape::Var) }
        let Const(c, _) = self.cx.n(f) else { return EL };
        let k = self.known.clone();
        if [k.eq, k.and, k.iff, k.or, k.not, k.exists, k.tru, k.fals].contains(&c) {
            if style == Style::Stored { return EL }
            let n = xs.len();
            let s = if c == k.eq && n == 3 { Shape::Path }
                else if c == k.tru { Shape::True } else if c == k.fals { Shape::False }
                else if c == k.not && n == 1 { Shape::Not(self.shape_of(xs[0], style, false)) }
                else if c == k.exists && n == 2 {
                    if let Lam(a, b) = self.cx.n(xs[1]) {
                        let l = self.cx.above(&[p]);
                        let x = self.cx.local(l, a, 0);
                        let b = self.cx.inst(b, &[x]);
                        Shape::Ex(self.shape_of(b, style, false))
                    } else if self.is_plain(self.cx.head(xs[1])) { Shape::Ex(self.sh(Shape::Var)) } else { Shape::Ex(EL) }
                } else if n == 2 {
                    let (a, b) = (self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false));
                    if c == k.and { Shape::And(a, b) } else if c == k.iff { Shape::Iff(a, b) } else { Shape::Or(a, b) }
                } else { Shape::El };
            return self.sh(s);
        }
        if self.has_form(p) { self.sh(Shape::Rec) } else { EL }
    }
    /// A plain type whose elements are equal by η: premises as they are written, and a box around =, ∨ and ∃.
    pub fn strict_shape(&mut self, p: E) -> Sh {
        let p = self.view(p);
        if let Pi(a, b) = self.cx.n(p) {
            let d = self.cx.is_prop(a).then(|| self.shape_of(a, Style::Native, false));
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.strict_shape(b);
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        let (Const(c, _), k) = (self.cx.n(f), self.known.clone()) else { return EL };
        if (c == k.and || c == k.iff) && xs.len() == 2 {
            let (a, b) = (self.strict_shape(xs[0]), self.strict_shape(xs[1]));
            return self.sh(if c == k.and { Shape::And(a, b) } else { Shape::Iff(a, b) });
        }
        if c == k.eq || c == k.or || c == k.exists { EL } else { self.shape_of(p, Style::Native, false) }
    }
    /// The shape of a stored proof of p, in a type of the Sort l if it is a field.
    pub fn stored_shape(&mut self, p: E, within: Option<L>, plain: bool) -> Sh {
        let atom = self.shape_of(p, Style::Stored, false);
        let s = if plain { self.strict_shape(p) } else { atom };
        let Some(l) = within.filter(|&l| !self.cx.is_zero(l)) else { return s };
        for s in [s, atom] {
            let Some(k) = self.form_sort(s, p) else { return s };
            let j = self.cx.lmk(LN::Max(k, l));
            if self.cx.level_eq(j, l) { return s }
        }
        EL
    }
    /// g is data for the generic item, and t, the same text at the use's levels, is a proposition.
    fn shape_both(&mut self, g: E, t: E) -> Sh {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(t)) else { return EL };
        let d = if self.cx.is_prop(a) { Some(EL) } else if self.cx.is_prop(a2) { Some(self.shape_both(a, a2)) } else { None };
        let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
        let (x, x2) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
        let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x2]));
        let c = self.shape_both(b, b2);
        self.sh(Shape::Pi(d, c))
    }
    /// The generic shape s of the proposition g, at the use's levels, where t is its text.
    fn shape_again(&mut self, s: Sh, g: E, t: E) -> Sh {
        let (g, t) = if matches!(self.shape(s), Shape::El | Shape::Rec) { return s } else { (self.view(g), self.view(t)) };
        let parts = |c: &mut Tr, e| c.cx.spine(e).1;
        let r = match self.shape(s) {
            Shape::Pi(d, c) => {
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(t)) else { unreachable!() };
                let d = match d { Some(d) => Some(self.shape_again(d, a, a2)), None => if self.cx.is_prop(a2) { Some(self.shape_both(a, a2)) } else { None } };
                let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
                let (x, x2) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x2]));
                Shape::Pi(d, self.shape_again(c, b, b2))
            }
            Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => {
                let (x, y) = (parts(self, g), parts(self, t));
                let (a, b) = (self.shape_again(a, x[0], y[0]), self.shape_again(b, x[1], y[1]));
                match self.shape(s) { Shape::And(..) => Shape::And(a, b), Shape::Iff(..) => Shape::Iff(a, b), _ => Shape::Or(a, b) }
            }
            Shape::Not(a) => { let (x, y) = (parts(self, g), parts(self, t)); Shape::Not(self.shape_again(a, x[0], y[0])) }
            Shape::Ex(b) if b != EL => {
                let (x, y) = (parts(self, g), parts(self, t));
                let (Lam(a, p), Lam(a2, q)) = (self.cx.n(x[1]), self.cx.n(y[1])) else { unreachable!() };
                let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
                let (u, v) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
                let (p, q) = (self.cx.inst(p, &[u]), self.cx.inst(q, &[v]));
                Shape::Ex(self.shape_again(b, p, q))
            }
            o => o,
        };
        self.sh(r)
    }
    /// The written type ends in a Sort after so many Π.
    pub fn family(&self, mut t: E) -> Option<(u32, L)> {
        let mut n = 0;
        while let Pi(_, b) = self.cx.n(t) { t = b; n += 1 }
        if let Sort(l) = self.cx.n(t) { Some((n, l)) } else { None }
    }

    pub fn use_sig(&mut self, c: Name, ls: Ls) -> (Use, Arc<Sig>) {
        if let Some(r) = self.uses.get(&(c, ls)) { return r.clone() }
        let u = level::resolve(&mut self.cx, c, ls);
        let s = if u.uniform { self.sig_at(&u, c, ls) } else { self.sig(u.item) };
        self.uses.insert((c, ls), (u.clone(), s.clone()));
        (u, s)
    }
    pub fn sig(&mut self, item: ItemId) -> Arc<Sig> {
        let r = cell(item).get_or_init(|| self.aside(|t| { t.l.item = item; t.make_sig(item) }).map(Arc::new)).clone();
        r.unwrap_or_else(|f| crate::fail!("blocked", "{}: {} {}", show(level::item_const(item).0), f.kind, f.msg))
    }
    /// The generic item's signature, as a use at zeros sees it.
    fn sig_at(&mut self, u: &Use, c: Name, ls: Ls) -> Arc<Sig> {
        let mut s = (*self.sig(u.item)).clone();
        let own = level::own_levels(&mut self.cx, u.item);
        let own = self.cx.levels(&own);
        let (g, t) = (self.cx.const_type(c, own), self.cx.const_type(c, ls));
        let n = s.params.len();
        let ((xs, r), (ys, r2)) = (self.cx.open_pis(g, 1, n), self.cx.open_pis(t, 1, n));
        for i in 0..n {
            let (a, b) = (self.cx.local_type(xs[i]), self.cx.local_type(ys[i]));
            s.params[i].kind = match s.params[i].kind {
                PK::Type { arity, .. } => PK::Type { arity, el: self.cx.is_zero(self.family(b).unwrap().1) },
                PK::Data => if self.cx.is_prop(b) { PK::Proof(self.shape_both(a, b)) } else { PK::Data },
                PK::Proof(h) => PK::Proof(self.shape_again(h, a, b)),
            }
        }
        s.res = match s.res {
            Res::Data if self.cx.is_prop(r2) => Res::Proof(self.shape_both(r, r2)),
            Res::Proof(h) => Res::Proof(self.shape_again(h, r, r2)),
            o => o,
        };
        Arc::new(s)
    }
    /// The local m stands in g only at the head of what a Π binds or gives.
    fn only_leaves(&mut self, g: E, m: E) -> bool {
