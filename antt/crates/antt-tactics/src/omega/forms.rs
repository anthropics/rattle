// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements as linear forms over atoms, and what each atom brings with it.

use super::Call;
use super::atoms::{Atom, Is};
use super::kit::{K, Numerals};
use super::proof::{Node as P, Pf};
use super::read::{Shape, words};
use super::solve::How;
use super::write::{Ex, Node, Says};
use crate::int::Int;
use antt_values::{Cx, Map, Set, Val, View};
use std::collections::BTreeMap;
use std::rc::Rc;

/// A numeral's power takes its step under fewer successors than this; another's under so many written ones, or at such a numeral.
const SUCCESSORS: u32 = 64;
const WRITTEN: u32 = 3;
/// A numeral's power is worked out up to so many bits.
const BITS: u64 = 4_096;

/// A constant, and atoms with their coefficients, sorted, none of them 0.
pub struct Form {
    pub c: Int,
    pub a: Vec<(Atom, Int)>,
}

/// What comes with an atom.
#[derive(Default)]
pub struct Brings {
    /// what is read before it
    operands: Vec<Ex>,
    pub facts: Vec<(Says, Pf)>,
    /// the theorem that splits on it, with its numbers, and what each case is handed
    pub cases: Option<(K, Vec<Val>, [Vec<Says>; 2])>,
}

#[derive(Default)]
pub struct Forms {
    forms: Map<Says, Rc<Form>>,
    brings: Map<(Atom, How), Rc<Brings>>,
    closures: Map<(Says, How), Rc<[Atom]>>,
}

impl Forms {
    /// An atom has shown what it is.
    pub fn forget(&mut self) {
        self.brings.clear();
        self.closures.clear();
    }
}

type Terms = Vec<(Option<Atom>, Int)>;

pub fn le(a: Ex, b: Ex) -> Says {
    Says { eq: false, a, b }
}

pub fn eq(a: Ex, b: Ex) -> Says {
    Says { eq: true, a, b }
}

impl Call<'_, '_, '_> {
    /// `b - a`, multiplied out.
    pub fn form(&mut self, it: Says) -> Rc<Form> {
        if let Some(known) = self.known.forms.forms.get(&it) {
            return known.clone();
        }
        let mut terms = self.terms([(it.b, Int::ONE), (it.a, Int::from(-1))]);
        terms.sort_by_key(|it| it.0);
        let (c, a) = (Int::ZERO, Vec::new());
        let mut form = Form { c, a };
        for (x, k) in terms {
            match (x, form.a.last_mut()) {
                (None, _) => form.c = &form.c + &k,
                (Some(x), Some(last)) if last.0 == x => last.1 = &last.1 + &k,
                (Some(x), _) => form.a.push((x, k)),
            }
        }
        form.a.retain(|it| !it.1.is_zero());
        let form = Rc::new(form);
        self.known.forms.forms.insert(it, form.clone());
        form
    }

    /// The sum of these multiples. A node is gone into once, after all that stand over it.
    fn terms(&mut self, of: impl IntoIterator<Item = (Ex, Int)>) -> Terms {
        self.tc.m.meter.probe();
        let (mut todo, mut found) = (BTreeMap::<Ex, Int>::new(), Terms::new());
        let add = |todo: &mut BTreeMap<Ex, Int>, e, k: Int| {
            let had = todo.entry(e).or_insert(Int::ZERO);
            *had = &*had + &k;
        };
        of.into_iter().for_each(|(e, k)| add(&mut todo, e, k));
        while let Some((e, k)) = todo.pop_last() {
            self.toil(words(&k));
            match self.known.exs.node(e).clone() {
                _ if k.is_zero() => {}
                Node::Num(n) => {
                    self.pays_for(&k, &n);
                    found.push((None, &k * &n));
                }
                Node::At(x) => found.push((Some(Atom(x)), k)),
                Node::Suc(a) => {
                    found.push((None, k.clone()));
                    add(&mut todo, a, k);
                }
                Node::Add(a, b) => {
                    add(&mut todo, a, k.clone());
                    add(&mut todo, b, k);
                }
                Node::Mul(a, b) => match (self.numeral(a).cloned(), self.numeral(b).cloned()) {
                    (Some(n), _) => add(&mut todo, b, self.times(&k, &n)),
                    (_, Some(n)) => add(&mut todo, a, self.times(&k, &n)),
                    _ => {
                        let [left, right] = [(a, k), (b, Int::ONE)].map(|it| self.terms([it]));
                        for (x, k) in &left {
                            for (y, n) in &right {
                                let both = self.product(*x, *y);
                                found.push((both, self.times(k, n)));
                            }
                        }
                    }
                },
            }
        }
        found
    }

    fn times(&mut self, a: &Int, b: &Int) -> Int {
        self.pays_for(a, b);
        a * b
    }

    fn product(&mut self, x: Option<Atom>, y: Option<Atom>) -> Option<Atom> {
        let (Some(x), Some(y)) = (x, y) else {
            return x.or(y);
        };
        let mut all = [x, y].map(|it| self.factors(it)).concat();
        all.sort_unstable();
        Some(self.monomial(all))
    }

    fn factors(&self, it: Atom) -> Vec<Atom> {
        match &self.class(it).is {
            Is::Monomial(all) => all.to_vec(),
            _ => vec![it],
        }
    }

    /// What an unknown of the solver's stands for.
    pub fn unknown(&mut self, it: Atom) -> Ex {
        let all = self.factors(it);
        self.product_of(&all)
    }

    fn product_of(&mut self, all: &[Atom]) -> Ex {
        let all = Vec::from_iter(all.iter().map(|it| self.ex(Node::At(it.0))));
        let last = |rest, it| self.ex(Node::Mul(it, rest));
        all.into_iter().rev().reduce(last).expect("a factor")
    }

    /// All atoms that come with the statement, in the order of reading: those of its sides, each after its operands and before
    /// what it brings, and then its monomials. A product that is multiplied out stands after its factors.
    pub fn closure(&mut self, cx: Cx, it: Says, mut how: How) -> Rc<[Atom]> {
        how.past_the_counts = false;
        if let Some(known) = self.known.forms.closures.get(&(it, how)) {
            return known.clone();
        }
        enum Todo {
            Says(Says),
            Ex(Ex),
            Atom(Atom),
            Met(Atom),
        }
        let (mut todo, mut found) = (vec![Todo::Says(it)], Vec::new());
        let (mut exs, mut atoms) = (Set::default(), Set::default());
        while let Some(next) = todo.pop() {
            self.toil(1);
            match next {
                Todo::Says(it) => {
                    if how.products {
                        let form = self.form(it);
                        todo.extend(form.a.iter().rev().map(|it| Todo::Atom(it.0)));
                    }
                    todo.extend([Todo::Ex(it.b), Todo::Ex(it.a)]);
                }
                Todo::Ex(e) if exs.insert(e) => match *self.known.exs.node(e) {
                    Node::Num(_) => {}
                    Node::At(x) => todo.push(Todo::Atom(Atom(x))),
                    Node::Suc(a) => todo.push(Todo::Ex(a)),
                    Node::Add(a, b) | Node::Mul(a, b) => {
                        let whole = self.known.products.get(&e).filter(|it| atoms.insert(**it));
                        todo.extend(whole.map(|it| Todo::Met(*it)));
                        todo.extend([Todo::Ex(b), Todo::Ex(a)]);
                    }
                },
                Todo::Atom(x) if atoms.insert(x) => {
                    let brings = self.brought_by(cx, x, how);
                    let cases = brings.cases.iter().flat_map(|it| it.2.iter().flatten());
                    let after = (brings.facts.iter().map(|it| &it.0)).chain(cases);
                    todo.extend(after.rev().map(|it| Todo::Says(*it)));
                    todo.push(Todo::Met(x));
                    todo.extend(brings.operands.iter().rev().map(|it| Todo::Ex(*it)));
                }
                Todo::Met(x) => found.push(x),
                _ => {}
            }
        }
        let found = Rc::<[Atom]>::from(found);
        (self.known.forms.closures).insert((it, how), found.clone());
        found
    }

    /// A number of our own writing.
    fn own_number(&mut self, cx: Cx, op: K, args: [Val; 2], how: How) -> Ex {
        let v = self.operation(cx, op, &args);
        let outer = std::mem::replace(&mut self.known.atoms.writes, op != K::Div && op != K::Mod);
        let it = self.number(cx, v, how.products);
        self.known.atoms.writes = outer;
        it
    }

    pub fn brought_by(&mut self, cx: Cx, x: Atom, mut how: How) -> Rc<Brings> {
        self.tc.m.meter.probe();
        how.past_the_counts = false;
        if let Some(known) = self.known.forms.brings.get(&(x, how)) {
            return known.clone();
        }
        let (me, zero) = (self.ex(Node::At(x.0)), self.ex(Node::Num(Int::ZERO)));
        let is = match self.class(x).is.clone() {
            Is::Plain if how.wide >= 1 => {
                (self.computes_to_a_predecessor(cx, x)).map_or(Is::Plain, Is::Pred)
