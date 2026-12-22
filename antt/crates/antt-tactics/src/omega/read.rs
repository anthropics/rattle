

























                            || self.tc.m.force(by) == Val::nat(0)
                        found.0.extend(apart.0.iter().map(|it| (it.0, true)));
                        found.0.push((v, under))
                        self.atoms_in(a, true, found) | self.atoms_in(b, true, found)
                        self.atoms_in(by, true, found) | self.atoms_in(a, true, found)
                    (K::Pred | K::Pow, _) => None,
                    (K::Pred, 1) if written => Some(Shape::Pred(args.get(0))),
                    (op, 2) => Some(Shape::Op(op, args.get(0), args.get(1))),
                    [true, true] => {
                    _ => [nodes, p.saturating_mul(q), d.saturating_add(e)],
                    _ => found.0.extend(&apart.0),
                    _ => None,
                    _ => None,
                    _ => Ok(self.at(cx, v, Is::Pred(a), Some((K::Pred, e, e)))),
                    _ => true,
                    _ if products => of(self, v, false),
                    false => Val::ZERO,
                    Node::Add(..) => [nodes, p.saturating_add(q), d.max(e)],
                    Node::Num(n) => Ok(self.ex(Node::Num(&n - &Int::ONE))),
                    Node::Num(n) if n.is_zero() => Ok(e),
                    Node::Suc(less) => Ok(less),
                    return Ok(whole);
                    self.known.products.entry(it).or_insert(Atom(atom));
                    Shape::Op(_, a, b) => {
                    Shape::Op(K::Div | K::Mod, a, by) => {
                    Shape::Pred(a) => self.atoms_in(a, true, found),
                    Tn::Eq(r, s) if m.terms.var(r) == Some(0) => Some(s),
                    Tn::Eq(r, s) if m.terms.var(s) == Some(0) => Some(r),
                    true => Val::dim(m.fresh(ty.flags())),
                    }
                    }
                    }
                !apart.0.is_empty()
                [nodes.saturating_add(1), terms.saturating_add(1), degree]
                continue;
                Err(first) => todo.push(first),
                found.0.extend(has.then_some((v, under)));
                has
                if !self.multiplies_out(it) {
                if let Node::At(atom) = *self.known.exs.node(whole) {
                let ([n, p, d], [m, q, e]) = (of(a), of(b));
                let [along, zero, one] = [along, Val::ZERO, Val::ONE].map(|r| m.raw([r]));
                let [nodes, terms, degree] = of(a);
                let a = of(self, a, products)?;
                let along = match varies {
                let e = of(self, a, products)?;
                let end = |t| match m.node(t) {
                let ends = (m.node(end(from)?), m.node(end(to)?));
                let has = match shape {
                let it = self.ex(Node::Mul(x, y));
                let line = m.family(ty, along);
                let line = m.force(line);
                let mut apart = (Vec::new(), Map::default());
                let n = self.tc.number(v)?;
                let next = m.step(head);
                let next = self.numeral(a).map(|n| Node::Num(n + &Int::ONE));
                let nodes = n.saturating_add(m).saturating_add(1);
                let varies = m.terms.mentions(family, 0, 1) || m.terms.rooted(family);
                let whole = of(self, v, false)?;
                m.open(next)
                match (self.kit.operation(d)?, args.len()) {
                match [a, b].map(|it| self.atoms_in(it, under, &mut apart)) {
                match node {
                matches!(ends, (Tn::Zero, Tn::One) | (Tn::One, Tn::Zero)).then_some(())?;
                matches!(m.view(line), View::Data(d, ..) if d == self.kit.nat.0).then_some(())?;
                Ok(e) => _ = self.known.numbers[usize::from(products)].insert(v, e),
                Ok(it)
                return match self.known.exs.node(e).clone() {
                return Ok(self.at(cx, v, Is::Op(op, a, b), None));
                return Ok(self.ex(next.unwrap_or(Node::Suc(a))));
                return true;
                self.atoms_in(a, under, found) | self.atoms_in(b, under, found)
                self.atoms_in(less, under, found)
                self.atoms_in(side, false, &mut found);
                Some(Shape::Numeral(self.ex(Node::Num(n))))
                Some(Stated::Eq(m.on_a_face(ty, zero)?, m.on_a_face(ty, one)?))
                Some(Stated::Le(args.get(0), args.get(1)))
                todo.pop();
                }
                }
                }
                }
                }
                };
                };
                };
                };
            && head.flags() & OPEN != 0
            && head.tag() == Tag::Call
            && let Some(next) = self.tc.m.within(AN_OPENING, |m| {
            && opened_calls < OPENED
            (head, shape) = (next, self.shape(next, false));
            // (an atom is the same however products are read)
            _ => a.max(b).clone(),
            _ => None,
            _ => None,
            _ => None,
            _ => Ok(self.at(cx, v, Is::Op(op, a, b), Some((op, x, y)))),
            _ => return None,
            _ => self.toil((words(a) + words(b)) / 8),
            _ if products && !matches!(look.shape, Shape::Pred(_)) => return of(self, v, false),
            false => self.tc.fold(opened),
            false => Val::STAR,
            folded,
            for side in [a, b] {
            head = self.tc.m.force(folded);
            head,
            if m.kind(v) == Kind::Elim && !on.neutral() {
            if self.known.numbers[usize::from(products)].contains_key(&v) {
            if self.numeral(by).is_none_or(Int::is_zero) {
            K::Add => a + b,
            K::Add => Ok(self.ex(Node::Add(x, y))),
            K::Div => a.div_floor(b),
            K::Min => a.min(b).clone(),
            K::Mod => a.rem_euclid(b),
            K::Mul => a * b,
            K::Mul if a_multiple => Ok(self.ex(Node::Mul(x, y))),
            K::Mul if products => {
            K::Mul | K::Div | K::Mod => self.pays_for(a, b),
            K::Sub => (a - b).max(Int::ZERO),
            known.copied().ok_or((v, products))
            let [n, k] = [x, y].map(|e| self.numeral(e).cloned().expect("a numeral"));
            let by = of(self, b, false)?;
            let known = it.known.numbers[usize::from(products)].get(&v);
            let left = self.tc.m.open(left);
            let n = self.worked_out(op, &n, &k);
            let on = m.open(m.part(v, 0));
            m.tick();
            match self.one_number(cx, v, products) {
            Node::Add(a, b) | Node::Mul(a, b) => {
            Node::At(_) => [1; 3],
            Node::Num(_) => [1, 1, 0],
            Node::Num(n) => Some(n),
            Node::Suc(a) => {
            opened_calls += 1;
            return has;
            return known;
            return known;
            return of(self, v, false);
            return Ok(self.ex(Node::Num(n)));
            self.known.sizes.push(size);
            self.toil(1);
            shape = self.shape(head, false);
            shape = shape.filter(|_| !self.fires(left));
            shape => {
            shape,
            Shape::Numeral(_) => false,
            Shape::Numeral(e) => return Ok(e),
            Shape::Op(K::Add, a, b) => {
            Shape::Op(K::Mul, a, b) => {
            Shape::Op(op, a, b) => (op, a, b),
            Shape::Pred(a) => {
            Shape::Pred(a) if let Shape::Suc(less) = self.top(a).shape => {
            Shape::Suc(a) => self.atoms_in(a, under, found),
            Shape::Suc(a) => {
            Shape::Whole => return Ok(self.at(cx, v, Is::Plain, None)),
            Stated::Eq(a, b) => Stated::NotEq(a, b),
            Stated::Le(a, b) => Stated::NotLe(a, b),
            true => self.tc.m.assume(cx, dom).1,
            true => self.tc.m.force(opened),
            v = on;
            View::Call(d, _, args) | View::Rigid(d, _, args) => {
            View::Con(..) => Some(Shape::Numeral(self.ex(Node::Num(Int::ZERO)))),
            View::Con(c, fields) if c == self.kit.suc => Some(Shape::Suc(fields.get(0))),
            View::Data(d, ..) if d == self.kit.bottom.0 => Some(Stated::Absurd),
            View::Data(d, _, _, args) if d == self.kit.le.0 => {
            View::Ext(1, family, &[[from, _], [to, _]]) => {
            View::Nat(_) | View::Big => {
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
            })
        &mut self,
        (pi.tag() == Tag::Pi).then_some(())?;
        // (a recursion is run, and not read layer by layer: a call of its own that a clause has left, and what is closed)
        false
        found.0
        found.1.insert((v, under), has);
        found: &mut (Vec<(Val, bool)>, Map<(Val, bool), bool>),
        has
        if divides {
        if it.0 as usize == self.known.sizes.len() {
        if let Some(&has) = found.1.get(&(v, under)) {
        if let Some(&known) = self.known.looks.get(&v) {
        if let Some(&known) = self.known.statements.get(&ty) {
        if let Some(Shape::Op(_, left, _)) = shape.filter(|_| opened_calls > 0 && head.waits()) {
        if let Stated::Le(a, b) | Stated::Eq(a, b) | Stated::NotLe(a, b) | Stated::NotEq(a, b) = it
        if numerals == [true; 2] {
        if products && !matches!(op, K::Add | K::Mul) {
        if shape.is_none() && head.waits() {
        it
        it
        it
        let (mut head, mut shape) = (folded, self.shape(folded, true));
        let (op, a, b) = match look.shape {
        let (x, y) = (of(self, a, products)?, of(self, b, products)?);
        let [_, terms, degree] = self.extent(product);
        let a_multiple = numerals.contains(&true);
        let denied = match self.claim(head)? {
        let divides = matches!(op, K::Div | K::Mod);
        let dom = self.tc.m.pi_dom(pi);
        let end = self.tc.m.force(end);
        let end = self.tc.m.pi_cod(pi, x);
        let folded = match self.fires(opened) {
        let has = match self.top(v).shape {
        let head = self.tc.m.force(dom);
        let head = self.tc.m.force(ty);
        let it = Look {
        let it = self.claim(head).or_else(|| self.a_denial(cx, head));
        let it = self.known.exs.mk(node);
        let look = self.top(v);
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let mut found = (Vec::new(), Map::default());
        let mut opened_calls = 0;
        let mut todo = vec![(root, products)];
        let numerals = [x, y].map(|e| self.numeral(e).is_some());
        let of = |e: Ex| self.known.sizes[e.0 as usize];
        let of = |it: &Self, v, products| {
        let opened = self.tc.m.open(v);
        let shape = shape.unwrap_or(Shape::Whole);
        let size = match node {
        let x = match self.tc.mentions_its_variable(pi) {
        match m.view(ty) {
        match op {
        match op {
        match op {
        match self.known.exs.node(e) {
        match self.tc.m.view(v) {
        matches!(self.tc.m.view(end), View::Data(d, ..) if d == self.kit.bottom.0).then_some(denied)
        self.enters(cx);
        self.keeps_to_its_share();
        self.known.looks.insert(v, it);
        self.known.numbers[usize::from(products)][&root]
        self.known.sizes[e.0 as usize]
        self.known.statements.insert(ty, it);
        self.tc.m.deeper();
        self.tc.m.meter.tick(units);
        self.toil(price_of_a_product(a, b));
        terms <= MONOMIALS && degree <= DEGREE
        under: bool,
        v: Val,
        while let Some(&(v, products)) = todo.last() {
        while shape.is_none()
        while v.waits() && m.is_frame(v) {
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
        };
        };
        };
        };
        };
    ) -> bool {
    /// [`Call::extent`]
    /// `Err`: this is to be read first.
    /// An order, an equation or ⊥, of a type in head form.
    /// as the text writes it
    /// before their operation, a divisor before its dividend. With each: whether it stands under an operation that is an atom itself.
    /// Counts work of our own, in units of the meter.
    /// Its nodes as a tree, the monomials that it multiplies out to, and their greatest degree.
    /// Long numbers are paid for before they are multiplied or divided.
    /// of `+ * - / % min max`
    /// the atom that a product is while it is whole
    /// The divisor is not 0.
    /// The number over its atoms. A product of unknowns is an atom, unless `products` are multiplied out.
    /// The terms of the statement that are atoms while products are whole, in the order of reading: the left side before the right, operands
    /// They may name a pattern's variables, and are made no atoms of the call.
    /// What the value is at sight.
    /// Whether an eliminator is about to take a constructor apart.
    /// Whether it has an atom.
    /// with products whole, and multiplied out
    1 + u64::from(k.bits() / 64)
    Absurd,
    Eq(Val, Val),
    fn a_denial(&mut self, cx: Cx, pi: Val) -> Option<Stated> {
    fn atoms_in(
    fn claim(&mut self, ty: Val) -> Option<Stated> {
    fn fires(&mut self, mut v: Val) -> bool {
    fn one_number(&mut self, cx: Cx, v: Val, products: bool) -> Result<Ex, (Val, bool)> {
    fn shape(&mut self, v: Val, written: bool) -> Option<Shape> {
    Le(Val, Val),
    looks: Map<Val, Look>,
    NotEq(Val, Val),
    NotLe(Val, Val),
    numbers: [Map<Val, Ex>; 2],
    Numeral(Ex),
    Op(K, Val, Val),
    Pred(Val),
    pub atoms: Atoms,
    pub exs: Exs,
    pub fn atoms_written(&mut self, it: Stated) -> Vec<(Val, bool)> {
    pub fn ex(&mut self, node: Node) -> Ex {
    pub fn extent(&self, e: Ex) -> [u64; 3] {
    pub fn multiplies_out(&self, product: Ex) -> bool {
    pub fn number(&mut self, cx: Cx, root: Val, products: bool) -> Ex {
    pub fn numeral(&self, e: Ex) -> Option<&Int> {
    pub fn pays_for(&mut self, a: &Int, b: &Int) {
    pub fn statement(&mut self, cx: Cx, ty: Val) -> Option<Stated> {
    pub fn toil(&mut self, units: u64) {
    pub fn top(&mut self, v: Val) -> Look {
    pub fn worked_out(&mut self, op: K, a: &Int, b: &Int) -> Int {
    pub folded: Val,
    pub forms: super::forms::Forms,
    pub head: Val,
    pub products: Map<Ex, Atom>,
    pub shape: Shape,
    sizes: Vec<[u64; 3]>,
    statements: Map<Val, Option<Stated>>,
    Suc(Val),
    Whole,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Types as statements, and numbers as sums over atoms. What has been learned of a value, or of a pair, is kept for the whole call.
/// A product is multiplied out if it comes to no more monomials, before like ones are collected, and none has more factors.
/// So many calls at a number's head are opened one by one, so that an operation beneath keeps its operands as they are written.
/// The machine words that the number takes.
/// The top of a number: what it is read as, the value with its calls folded, and what was read.
/// The units of work that one of them may take.
/// What a type says of numbers.
const AN_OPENING: u64 = 200;
const DEGREE: u64 = 128;
const OPENED: u32 = 4;
impl Call<'_, '_, '_> {
pub const MONOMIALS: u64 = 64;
pub enum Shape {
pub enum Stated {
pub fn words(k: &Int) -> u64 {
pub struct Known {
pub struct Look {
pub use super::atoms::Atom;
use antt_values::value::OPEN;
use antt_values::{Cx, Kind, Map, Node as Tn, Tag, Val, View};
use crate::int::Int;
use super::atoms::{Atoms, Is};
use super::Call;
use super::kit::{K, Numerals};
use super::write::{Ex, Exs, Node, price_of_a_product};
}
}
}
}
}
}
