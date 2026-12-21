// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types as statements, and numbers as sums over atoms. What has been learned of a value, or of a pair, is kept for the whole call.

use super::Call;
use super::atoms::{Atoms, Is};
use super::kit::{K, Numerals};
use super::write::{Ex, Exs, Node, price_of_a_product};
use crate::int::Int;
use antt_values::value::OPEN;
use antt_values::{Cx, Kind, Map, Node as Tn, Tag, Val, View};

pub use super::atoms::Atom;

/// A product is multiplied out if it comes to no more monomials, before like ones are collected, and none has more factors.
pub const MONOMIALS: u64 = 64;
const DEGREE: u64 = 128;
/// So many calls at a number's head are opened one by one, so that an operation beneath keeps its operands as they are written.
const OPENED: u32 = 4;
/// The units of work that one of them may take.
const AN_OPENING: u64 = 200;

/// What a type says of numbers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stated {
    Le(Val, Val),
    Eq(Val, Val),
    Absurd,
    NotLe(Val, Val),
    NotEq(Val, Val),
}

#[derive(Clone, Copy)]
pub enum Shape {
    Numeral(Ex),
    Suc(Val),
    /// of `+ * - / % min max`
    Op(K, Val, Val),
    /// as the text writes it
    Pred(Val),
    Whole,
}

/// The top of a number: what it is read as, the value with its calls folded, and what was read.
#[derive(Clone, Copy)]
pub struct Look {
    pub shape: Shape,
    pub folded: Val,
    pub head: Val,
}

#[derive(Default)]
pub struct Known {
    pub exs: Exs,
    /// [`Call::extent`]
    sizes: Vec<[u64; 3]>,
    statements: Map<Val, Option<Stated>>,
    looks: Map<Val, Look>,
    /// with products whole, and multiplied out
    numbers: [Map<Val, Ex>; 2],
    /// the atom that a product is while it is whole
    pub products: Map<Ex, Atom>,
    pub atoms: Atoms,
    pub forms: super::forms::Forms,
}

/// The machine words that the number takes.
pub fn words(k: &Int) -> u64 {
    1 + u64::from(k.bits() / 64)
}

impl Call<'_, '_, '_> {
    pub fn statement(&mut self, cx: Cx, ty: Val) -> Option<Stated> {
        if let Some(&known) = self.known.statements.get(&ty) {
            return known;
        }
        let head = self.tc.m.force(ty);
        let it = self.claim(head).or_else(|| self.a_denial(cx, head));
        self.known.statements.insert(ty, it);
        it
    }

    /// An order, an equation or ⊥, of a type in head form.
    fn claim(&mut self, ty: Val) -> Option<Stated> {
        let m = &mut *self.tc.m;
        match m.view(ty) {
            View::Data(d, _, _, args) if d == self.kit.le.0 => {
                Some(Stated::Le(args.get(0), args.get(1)))
            }
            View::Data(d, ..) if d == self.kit.bottom.0 => Some(Stated::Absurd),
            View::Ext(1, family, &[[from, _], [to, _]]) => {
                let end = |t| match m.node(t) {
                    Tn::Eq(r, s) if m.terms.var(r) == Some(0) => Some(s),
                    Tn::Eq(r, s) if m.terms.var(s) == Some(0) => Some(r),
                    _ => None,
                };
                let ends = (m.node(end(from)?), m.node(end(to)?));
                matches!(ends, (Tn::Zero, Tn::One) | (Tn::One, Tn::Zero)).then_some(())?;
                let varies = m.terms.mentions(family, 0, 1) || m.terms.rooted(family);
                let along = match varies {
                    true => Val::dim(m.fresh(ty.flags())),
                    false => Val::ZERO,
                };
                let [along, zero, one] = [along, Val::ZERO, Val::ONE].map(|r| m.raw([r]));
                let line = m.family(ty, along);
                let line = m.force(line);
                matches!(m.view(line), View::Data(d, ..) if d == self.kit.nat.0).then_some(())?;
                Some(Stated::Eq(m.on_a_face(ty, zero)?, m.on_a_face(ty, one)?))
            }
            _ => None,
        }
    }

    fn a_denial(&mut self, cx: Cx, pi: Val) -> Option<Stated> {
        (pi.tag() == Tag::Pi).then_some(())?;
        let dom = self.tc.m.pi_dom(pi);
        let head = self.tc.m.force(dom);
        let denied = match self.claim(head)? {
            Stated::Le(a, b) => Stated::NotLe(a, b),
            Stated::Eq(a, b) => Stated::NotEq(a, b),
            _ => return None,
        };
        let x = match self.tc.mentions_its_variable(pi) {
            true => self.tc.m.assume(cx, dom).1,
            false => Val::STAR,
        };
        let end = self.tc.m.pi_cod(pi, x);
        let end = self.tc.m.force(end);
        matches!(self.tc.m.view(end), View::Data(d, ..) if d == self.kit.bottom.0).then_some(denied)
    }

    /// Counts work of our own, in units of the meter.
    pub fn toil(&mut self, units: u64) {
        self.tc.m.meter.tick(units);
        self.keeps_to_its_share();
    }

    /// Long numbers are paid for before they are multiplied or divided.
    pub fn pays_for(&mut self, a: &Int, b: &Int) {
        self.toil(price_of_a_product(a, b));
    }

    pub fn ex(&mut self, node: Node) -> Ex {
        let of = |e: Ex| self.known.sizes[e.0 as usize];
        let size = match node {
            Node::Num(_) => [1, 1, 0],
            Node::At(_) => [1; 3],
            Node::Suc(a) => {
                let [nodes, terms, degree] = of(a);
                [nodes.saturating_add(1), terms.saturating_add(1), degree]
            }
            Node::Add(a, b) | Node::Mul(a, b) => {
                let ([n, p, d], [m, q, e]) = (of(a), of(b));
                let nodes = n.saturating_add(m).saturating_add(1);
                match node {
                    Node::Add(..) => [nodes, p.saturating_add(q), d.max(e)],
                    _ => [nodes, p.saturating_mul(q), d.saturating_add(e)],
                }
            }
        };
        let it = self.known.exs.mk(node);
        if it.0 as usize == self.known.sizes.len() {
            self.known.sizes.push(size);
        }
        it
    }

    /// Its nodes as a tree, the monomials that it multiplies out to, and their greatest degree.
    pub fn extent(&self, e: Ex) -> [u64; 3] {
        self.known.sizes[e.0 as usize]
    }

    pub fn multiplies_out(&self, product: Ex) -> bool {
        let [_, terms, degree] = self.extent(product);
        terms <= MONOMIALS && degree <= DEGREE
    }

    pub fn numeral(&self, e: Ex) -> Option<&Int> {
        match self.known.exs.node(e) {
            Node::Num(n) => Some(n),
            _ => None,
        }
    }

    pub fn top(&mut self, v: Val) -> Look {
        if let Some(&known) = self.known.looks.get(&v) {
            return known;
        }
        // (a recursion is run, and not read layer by layer: a call of its own that a clause has left, and what is closed)
        let opened = self.tc.m.open(v);
        let folded = match self.fires(opened) {
            true => self.tc.m.force(opened),
            false => self.tc.fold(opened),
        };
        let (mut head, mut shape) = (folded, self.shape(folded, true));
        let mut opened_calls = 0;
        while shape.is_none()
            && opened_calls < OPENED
            && head.tag() == Tag::Call
            && head.flags() & OPEN != 0
            && let Some(next) = self.tc.m.within(AN_OPENING, |m| {
                let next = m.step(head);
                m.open(next)
            })
        {
            (head, shape) = (next, self.shape(next, false));
            opened_calls += 1;
        }
        if let Some(Shape::Op(_, left, _)) = shape.filter(|_| opened_calls > 0 && head.waits()) {
            let left = self.tc.m.open(left);
            shape = shape.filter(|_| !self.fires(left));
        }
        if shape.is_none() && head.waits() {
