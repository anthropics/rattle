// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a constant is presented: the binders of its signature, which types bring their codes, and the shape of each proof.
//! A signature is computed once for each item and shared by all threads.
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
        if s as usize >= self.v.len() { self.v = SHAPES.read().unwrap().0.clone() }
        self.v[s as usize]
    }
    pub fn mk(&mut self, s: Shape) -> Sh {
        if let Some(&i) = self.m.get(&s) { return i }
        let mut g = SHAPES.write().unwrap();
        let n = g.0.len() as Sh;
        let i = *g.1.entry(s).or_insert(n);
        if i == n { g.0.push(s) }
        self.m.insert(s, i);
        i
    }
}

/// The kind of a parameter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PK {
    Data,
    /// A type, or a family with so many arguments, given as its carrier and, apart, its code.
    Type { arity: u32 },
    Proof(Sh),
}
#[derive(Clone, Debug)]
pub struct Param {
    pub name: String, pub mode: Mode, pub kind: PK,
    /// The name and mode of its code, for a Type.
    pub code: String, pub code_mode: Mode,
    /// In a code that is written by hand: the mode and name, and those of its code.
    pub coded: Option<(Mode, String, Option<(Mode, String)>)>,
}
/// What the constant gives at all its parameters: a datum, a type, a proposition or a proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Res { Data, Former, Pred, Proof(Sh) }
#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Param>,
    pub res: Res,
    /// For each parameter: whether the part "main" (or "code" and "form") takes its code, and whether the part "coded" does.
    pub takes: Vec<bool>,
    pub coded_takes: Vec<bool>,
    /// A predicate has a record.
    pub form: bool,
    /// At a use in a proof: the type parameters that get a proposition's form in this shape, where they would get El of it.
    pub forms: Vec<(usize, Sh)>,
}
impl Sig {
    /// The mode of a parameter, in the code instance or not.
    pub fn mode(&self, p: &Param, coded: bool) -> Mode { if coded && p.mode == Mode::Explicit { Mode::Implicit } else { p.mode } }
    /// A use has at least so many arguments.
    pub fn least(&self) -> usize {
        if self.res == Res::Former { return self.params.len() }
        self.params.iter().rposition(|p| p.mode != Mode::Explicit || match p.kind { PK::Data => false, PK::Proof(s) => s != EL, _ => true }).map_or(0, |k| k + 1)
    }
}

/// Native: as a theorem states it. Flat: where any two proofs must convert, as in a record: Π, ¬ and × over El and records.
/// Stored: El for these too, in other constructors, in the base, and where a Π would be too large for its record.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Style { Native, Stored, Flat }
/// The names on the command line.
pub static ASKED: OnceLock<Vec<Name>> = OnceLock::new();
/// The final theorems: those that are asked for, and Bridge.model. They stay shut, with all their codes.
pub fn shown(c: Name) -> bool { ASKED.get().unwrap().contains(&c) || show(c) == "Bridge.model" }

type Cell = Arc<OnceLock<Result<Arc<Sig>, Fail>>>;
static SIGS: LazyLock<Vec<Mutex<Map<ItemId, Cell>>>> = LazyLock::new(|| (0..64).map(|_| Default::default()).collect());
fn cell(k: ItemId) -> Cell { SIGS[k as usize % 64].lock().unwrap().entry(k).or_default().clone() }

/// A proof that Lean took out of a definition.
pub fn is_aux_proof(c: Name) -> bool {
    let s = show(c).rsplit('.').next().unwrap();
    (s.starts_with("_proof_") || s.starts_with("proof_")) && decl(c).range.is_none()
}
/// It takes the codes that its proof mentions. Other theorems take all, until prune.rs drops those that they don't use.
fn takes_by_proof(c: Name) -> bool { is_aux_proof(c) || decl(c).instance }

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
    /// p is a predicate with a record, at all its arguments.
    pub fn has_form(&mut self, p: E) -> bool {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return false };
        let (_, s) = self.use_sig(c, ls);
        s.res == Res::Pred && s.form && s.params.len() == xs.len()
    }
    /// The shape of a written proposition. inst: it is the type of an instance argument.
    pub fn shape_of(&mut self, p: E, style: Style, inst: bool) -> Sh {
        let p = if style != Style::Stored { self.view(p) } else { p };
        if let Pi(a, b) = self.cx.n(p) {
            if style == Style::Stored && !inst { return EL }
            let d = if self.cx.is_prop(a) { Some(if style != Style::Stored { self.shape_of(a, Style::Native, false) } else { EL }) } else { None };
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.shape_of(b, style, inst);
            if style == Style::Stored && c == EL { return EL }
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        let Const(c, _) = self.cx.n(f) else { return EL };
        let k = self.known.clone();
        if [k.eq, k.and, k.iff, k.or, k.not, k.exists, k.tru, k.fals].contains(&c) {
            if style == Style::Stored { return EL }
            if style == Style::Flat {
                let s = if c == k.not && xs.len() == 1 { Shape::Not(self.shape_of(xs[0], Style::Native, false)) }
                    else if c == k.and && xs.len() == 2 { Shape::And(self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false)) } else { Shape::El };
                return self.sh(s);
            }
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
                    } else { Shape::Ex(EL) }
                } else if n == 2 {
                    let (a, b) = (self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false));
                    if c == k.and { Shape::And(a, b) } else if c == k.iff { Shape::Iff(a, b) } else { Shape::Or(a, b) }
                } else { Shape::El };
            return self.sh(s);
        }
        if self.has_form(p) { self.sh(Shape::Rec) } else { EL }
    }
    /// The shape of a proof of a that a constructor holds. room: the sort of the type, if it is data. flat: it is a record.
    pub fn field_shape(&mut self, a: E, room: Option<L>, flat: bool) -> Sh {
        for style in [Style::Flat, Style::Stored] {
            if style == Style::Flat && !flat { continue }
            let s = self.shape_of(a, style, false);
            let Some(room) = room else { return s };
            if self.form_sort(s, a).is_none_or(|l| level::fits(&self.cx, l, room)) { return s }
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
