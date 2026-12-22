





























                                found.push((both, self.times(k, n)));
                                let both = self.product(*x, *y);
                            _ => ([t, s], K::MaxSplit),
                            for (y, n) in &right {
                            K::Min => ([s, t], K::MinSplit),
                            }
                        (k, [[le(s, t), eq(me, x)], [self.above(s, t), eq(me, y)]])
                        (K::SubSplit, [[le(t, s), eq(back, s)], [less, eq(me, zero)]])
                        for (x, k) in &left {
                        let ([x, y], k) = match op {
                        let (back, less) = (self.ex(Node::Add(me, t)), self.above(t, s));
                        let [left, right] = [(a, k), (b, Int::ONE)].map(|it| self.terms([it]));
                        let form = self.form(it);
                        let whole = self.known.products.get(&e).filter(|it| atoms.insert(**it));
                        todo.extend([Todo::Ex(b), Todo::Ex(a)]);
                        todo.extend(form.a.iter().rev().map(|it| Todo::Atom(it.0)));
                        todo.extend(whole.map(|it| Todo::Met(*it)));
                        }
                        };
                    (_, Some(n)) => add(&mut todo, a, self.times(&k, &n)),
                    (from[usize::from(k)], from[2]) = (true, true);
                    (Some(n), _) => add(&mut todo, b, self.times(&k, &n)),
                    _ => {
                    _ => {
                    add(&mut todo, a, k);
                    add(&mut todo, a, k.clone());
                    add(&mut todo, b, k);
                    found.push((None, &k * &n));
                    found.push((None, k.clone()));
                    if how.products {
                    it.facts.push((eq(a, b), self.pf(P::Times(proof, rest))));
                    K::Sub => {
                    let after = (brings.facts.iter().map(|it| &it.0)).chain(cases);
                    let brings = self.brought_by(cx, x, how);
                    let cases = brings.cases.iter().flat_map(|it| it.2.iter().flatten());
                    let rest = self.pf(P::Ex(rest));
                    Node::Add(a, b) | Node::Mul(a, b) => {
                    Node::At(x) => todo.push(Todo::Atom(Atom(x))),
                    Node::Num(_) => {}
                    Node::Suc(a) => todo.push(Todo::Ex(a)),
                    self.pays_for(&k, &n);
                    todo.extend([Todo::Ex(it.b), Todo::Ex(it.a)]);
                    todo.extend(after.rev().map(|it| Todo::Says(*it)));
                    todo.extend(brings.operands.iter().rev().map(|it| Todo::Ex(*it)));
                    todo.push(Todo::Met(x));
                    }
                    }
                    }
                    }
                    }
                (it.operands, it.cases) = (vec![e], Some((K::PredCases, vec![a], cases)));
                (it.operands, it.cases) = (vec![s, t], Some((k, vec![a, b], cases.map(Vec::from))));
                (K::PowStep, vec![c, less], [c, power])
                (K::PowStep, vec![c, less], [c, power])
                (K::PowSum, vec![c, a, b], both)
                (None, _) => form.c = &form.c + &k,
                (self.computes_to_a_predecessor(cx, x)).map_or(Is::Plain, Is::Pred)
                (Some(x), _) => form.a.push((x, k)),
                (Some(x), Some(last)) if last.0 == x => last.1 = &last.1 + &k,
                .contains(&self.successors(e, WRITTEN + 1, false))
                .push((eq(whole, s), self.by(K::DivFact, &[of, less])));
                .push((le(next, t), self.by(K::ModFact, &[of, less])));
                .then_some(2);
                _ => return n,
                _ => {}
                _ if k.is_zero() => {}
                false => self.tc.m.open(v),
                from[3] = self.numeral_base(c).is_some() || self.shape_of_exponent(c, e).is_some();
                if let Some(k) = self.steps_from(x, (c, e)) {
                if self.multiplies_out(b) {
                it.tc.number(base).is_some() && it.successors(args.get(1), 1, false) == 1
                let (e, next) = (self.number(cx, a, how.products), self.ex(Node::Suc(me)));
                let (k, cases) = match op {
                let [a, b] = [says.a, says.b].map(|e| self.ex(Node::Mul(e, rest)));
                let [s, t] = [a, b].map(|v| self.number(cx, v, how.products));
                let base = it.tc.m.open(args.get(0));
                let both = [a, b].map(|v| self.operation(cx, K::Pow, &[c, v]));
                let c = self.written_number(cx, c);
                let cases = [vec![eq(e, zero), eq(me, zero)], vec![eq(next, e)]];
                let e = self.tc.m.open(e);
                let less = self.numeral(n).expect("a numeral") - &Int::ONE;
                let less = self.tc.numeral_value(&less);
                let power = self.operation(cx, K::Pow, &[c, less]);
                let power = self.operation(cx, K::Pow, &[c, less]);
                let rest = self.product_of(&[&all[..k], &all[k + 1..]].concat());
                Node::Add(a, b) => {
                Node::At(x) => found.push((Some(Atom(x)), k)),
                Node::Mul(a, b) => match (self.numeral(a).cloned(), self.numeral(b).cloned()) {
                Node::Num(n) => {
                Node::Suc(a) => {
                return false;
                return it.facts.push((eq(me, one), self.by(K::PowNone, &[c])));
                return None;
                return;
                Some(it)
                Todo::Atom(x) if atoms.insert(x) => {
                Todo::Ex(e) if exs.insert(e) => match *self.known.exs.node(e) {
                Todo::Met(x) => found.push(x),
                Todo::Says(it) => {
                true => self.top(v).head,
                View::Con(c, fields) if c == self.kit.suc => v = fields.get(0),
                }
                }
                }
                }
                }
                }
                }
                },
                },
                };
            *had = &*had + &k;
            .contains(&self.successors(e, SUCCESSORS, true))
            .then_some(())?;
            _ => (K::Pow, Vec::new(), [c, c]),
            _ => None,
            _ => vec![it],
            _ => {}
            Atom(Atom),
            d == it.kit.def(K::Pow) && args.len() == 2 && {
            d == self.kit.def(K::Add)
            Ex(Ex),
            false => None,
            false if how.wide >= 3 => self.shape_of_exponent(c, e),
            if let Some((says, proof)) = first.filter(|it| it.0.eq) {
            is => is,
            Is::Monomial(_) => {}
            Is::Monomial(all) => all.to_vec(),
            Is::Monomial(all) if how.wide >= 2 => self.of_a_monomial(cx, &all, how, &mut it),
            Is::Op(K::Div | K::Mod, a, b) => self.of_a_division(cx, x, (a, b), how, &mut it),
            Is::Op(K::Mul, ..) => from[0] = true,
            Is::Op(K::Pow, c, e) => self.of_a_power(cx, me, (c, e), how, &mut it),
            Is::Op(K::Pow, c, e) => {
            Is::Op(op, a, b) => {
            Is::Plain => from[1] = self.computes_to_a_predecessor(cx, x).is_some(),
            Is::Plain if how.wide >= 1 => {
            Is::Plain | Is::Op(K::Mul, ..) => {}
            Is::Pred(a) => {
            it @ Shape::Numeral(n) if *self.numeral(n)? <= Int::from(i128::from(WRITTEN)) => {
            it @ Shape::Op(K::Add, ..) => Some(it),
            it.cases = Some((K::ModCases, vec![a, b], cases));
            it.facts
            it.facts
            it.facts.push((eq(me, whole), self.by(k, &args)));
            it.facts.push((le(one, me), self.by(K::PowPos, &args)));
            let (less, whole) = (self.pf(P::Tm(less, 0)), self.ex(Node::Mul(t, q)));
            let (View::Call(d, _, args) | View::Rigid(d, _, args)) = it.tc.m.view(v) else {
            let args = [self.pf(P::Tm(less, 0)), self.written_number(cx, e)];
            let args = Vec::from_iter(args.into_iter().map(|v| self.written_number(cx, v)));
            let brings = is_a_power.then(|| self.brought_by(cx, x, how));
            let by_zero = vec![eq(t, zero), eq(q, zero), eq(r, s)];
            let cases = [by_zero, vec![le(next, t), le(q, s)]];
            let first = brings.and_then(|it| it.facts.first().copied());
            let had = todo.entry(e).or_insert(Int::ZERO);
            let is_a_power = matches!(self.class(x).is, Is::Op(K::Pow, ..));
            let less = self.tc.numeral(&(&n - &Int::ONE));
            let less = self.tc.numeral(&(&n - &Int::ONE));
            let top = match computed {
            let v = it.top(v).folded;
            let View::Call(d, ..) = self.tc.m.view(e) else {
            let whole = self.ex(Node::Add(whole, r));
            let whole = self.own_number(cx, K::Mul, [left, right], how);
            let zero = self.ex(Node::Num(Int::ZERO));
            match (x, form.a.last_mut()) {
            match next {
            match self.known.exs.node(e).clone() {
            match self.tc.m.view(top) {
            Met(Atom),
            return (1..=WRITTEN)
            return known.clone();
            return known.clone();
            return known.clone();
            return true;
            return x.or(y);
            return;
            return;
            return;
            Says(Says),
            self.toil(1);
            self.toil(words(&k));
            Some(Shape::Numeral(n)) => {
            Some(Shape::Numeral(n)) if self.numeral(n).is_some_and(Int::is_zero) => {
            Some(Shape::Op(_, a, b)) if [a, b].iter().all(|&v| self.is_narrow(&base, v)) => {
            Some(Shape::Suc(less)) => {
            true => Some(Shape::Suc(self.under_a_successor(e))),
            true if base.is_some() => Some(self.top(e).shape),
            unreachable!("an atom")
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
        (1..SUCCESSORS)
        (self.known.forms.closures).insert((it, how), found.clone());
        // (the quotient is met first)
        a * b
        all.into_iter().rev().reduce(last).expect("a factor")
        all.sort_unstable();
        bits.is_some_and(|n| n.saturating_mul(base.bits().into()) <= BITS.into())
        enum Todo {
        for (k, &x) in all.iter().enumerate() {
        for (x, k) in terms {
        for n in 0..most {
        form
        form.a.retain(|it| !it.1.is_zero());
        found
        found
        from
        how.past_the_counts = false;
        how.past_the_counts = false;
        if !how.products && how.wide == 0 {
        if is_the_remainder {
        if k != K::Pow {
        if let Some(known) = self.known.forms.brings.get(&(x, how)) {
        if let Some(known) = self.known.forms.closures.get(&(it, how)) {
        if let Some(known) = self.known.forms.forms.get(&it) {
        if let Some(n) = base.filter(|n| how.wide >= 3 && n.is_pos()) {
        if let Some(n) = numeral {
        if numeral.is_none() && !how.sums {
        if self.numeral_base(c).is_none() {
        it
        it
        it.facts.push((eq(whole, s), self.by(K::DivAny, &[of, by])));
        it.operands = vec![t, s];
        it.operands.extend(is_the_remainder.then_some(q));
        let (base, one) = (self.numeral_base(c), self.ex(Node::Num(Int::ONE)));
        let (c, a) = (Int::ZERO, Vec::new());
        let (k, args, [left, right]) = match shape {
        let (me, zero) = (self.ex(Node::At(x.0)), self.ex(Node::Num(Int::ZERO)));
        let (mut exs, mut atoms) = (Set::default(), Set::default());
        let (mut todo, mut found) = (BTreeMap::<Ex, Int>::new(), Terms::new());
        let (mut todo, mut found) = (vec![Todo::Says(it)], Vec::new());
        let (next, of) = (self.ex(Node::Suc(r)), self.written_number(cx, a));
        let (Some(base), Shape::Numeral(n)) = (base, self.top(e).shape) else {
        let (Some(x), Some(y)) = (x, y) else {
        let (whole, by) = (self.ex(Node::Add(whole, r)), self.written_number(cx, b));
        let [q, r] = [K::Div, K::Mod].map(|op| self.own_number(cx, op, [a, b], how));
        let [t, s] = [b, a].map(|v| self.number(cx, v, how.products));
        let add = |todo: &mut BTreeMap<Ex, Int>, e, k: Int| {
        let all = self.factors(it);
        let all = self.writings(x).to_vec();
        let all = Vec::from_iter(all.iter().map(|it| self.ex(Node::At(it.0))));
        let bits = self.numeral(n).and_then(Int::to_i128);
        let by = self.number(cx, b, false);
        let c = self.tc.m.force(c);
        let e = self.tc.fold(e);
        let form = Rc::new(form);
        let found = Rc::<[Atom]>::from(found);
        let is = match self.class(x).is.clone() {
        let is_the_remainder = r == self.ex(Node::At(x.0));
        let it = Rc::new(it);
        let it = self.number(cx, v, how.products);
        let last = |rest, it| self.ex(Node::Mul(it, rest));
        let mut all = [x, y].map(|it| self.factors(it)).concat();
        let mut form = Form { c, a };
        let mut from = [false; 4];
        let mut it = Brings::default();
        let mut terms = self.terms([(it.b, Int::ONE), (it.a, Int::from(-1))]);
        let Node::At(x) = *self.known.exs.node(me) else {
        let numeral = self.numeral(by).filter(|n| n.is_pos()).cloned();
        let outer = std::mem::replace(&mut self.known.atoms.writes, op != K::Div && op != K::Mod);
        let quotient = self.operation(cx, K::Div, &[a, b]);
        let read = self.numeral_base(c).is_some() || !e.waits() || {
        let shape = match steps {
        let steps = (self.steps_from(Atom(x), (c, e))).is_some_and(|from| from <= how.wide);
        let v = self.operation(cx, op, &args);
        let v = self.tc.m.open(v);
        let whole = self.own_number(cx, K::Mul, [b, quotient], how);
        let written = |it: &mut Self, v| {
        match &self.class(it).is {
        match is {
        match read.then(|| self.top(e).shape)? {
        match self.class(x).is {
        most
        of.into_iter().for_each(|(e, k)| add(&mut todo, e, k));
        self.brings.clear();
        self.closures.clear();
        self.known.atoms.writes = outer;
        self.known.forms.brings.insert((x, how), it.clone());
        self.known.forms.forms.insert(it, form.clone());
        self.pays_for(a, b);
        self.product_of(&all)
        self.tc.m.meter.probe();
        self.tc.m.meter.probe();
        self.tc.m.part(v, 0)
        self.tc.number(c)
        Some(self.monomial(all))
        Some(u8::from(!all.into_iter().any(|v| written(self, v))))
        terms.sort_by_key(|it| it.0);
        while let Some((e, k)) = todo.pop_last() {
        while let Some(next) = todo.pop() {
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
    /// `b - a`, multiplied out.
    /// A number of our own writing.
    /// A small numeral or a sum. An unknown's exponent is not computed.
    /// All atoms that come with the statement, in the order of reading: those of its sides, each after its operands and before
    /// An atom has shown what it is.
    /// From which of the wider readings on a power takes its step; 0: with the products.
    /// How many successors stand on the number, up to `most`, as it is written or as it computes.
    /// The facts come with both quotient and remainder, the cases with the remainder.
    /// The first factor that equals something is put in, on the rest.
    /// The first of the wider readings that has something to say of the atom.
    /// The numeral to which the base of a power in head form computes.
    /// The sum of these multiples. A node is gone into once, after all that stand over it.
    /// the theorem that splits on it, with its numbers, and what each case is handed
    /// What an unknown of the solver's stands for.
    /// what is read before it
    /// what it brings, and then its monomials. A product that is multiplied out stands after its factors.
    /// Whether the numeral's power at this exponent is short enough to be worked out, or is not worked out.
    brings: Map<(Atom, How), Rc<Brings>>,
    closures: Map<(Says, How), Rc<[Atom]>>,
    fn factors(&self, it: Atom) -> Vec<Atom> {
    fn is_narrow(&mut self, base: &Option<Int>, e: Val) -> bool {
    fn numeral_base(&mut self, c: Val) -> Option<Int> {
    fn of_a_division(&mut self, cx: Cx, x: Atom, (a, b): (Val, Val), how: How, it: &mut Brings) {
    fn of_a_monomial(&mut self, cx: Cx, all: &[Atom], how: How, it: &mut Brings) {
    fn of_a_power(&mut self, cx: Cx, me: Ex, (c, e): (Val, Val), how: How, it: &mut Brings) {
    fn own_number(&mut self, cx: Cx, op: K, args: [Val; 2], how: How) -> Ex {
    fn product(&mut self, x: Option<Atom>, y: Option<Atom>) -> Option<Atom> {
    fn product_of(&mut self, all: &[Atom]) -> Ex {
    fn shape_of_exponent(&mut self, c: Val, e: Val) -> Option<Shape> {
    fn steps_from(&mut self, x: Atom, (c, e): (Val, Val)) -> Option<u8> {
    fn successors(&mut self, mut v: Val, most: u32, computed: bool) -> u32 {
    fn terms(&mut self, of: impl IntoIterator<Item = (Ex, Int)>) -> Terms {
    fn times(&mut self, a: &Int, b: &Int) -> Int {
    fn under_a_successor(&mut self, v: Val) -> Val {
    forms: Map<Says, Rc<Form>>,
    operands: Vec<Ex>,
    pub a: Vec<(Atom, Int)>,
    pub c: Int,
    pub cases: Option<(K, Vec<Val>, [Vec<Says>; 2])>,
    pub facts: Vec<(Says, Pf)>,
    pub fn brought_by(&mut self, cx: Cx, x: Atom, mut how: How) -> Rc<Brings> {
    pub fn closure(&mut self, cx: Cx, it: Says, mut how: How) -> Rc<[Atom]> {
    pub fn forget(&mut self) {
    pub fn form(&mut self, it: Says) -> Rc<Form> {
    pub fn unknown(&mut self, it: Atom) -> Ex {
    pub fn wants_a_reading(&mut self, cx: Cx, x: Atom) -> [bool; 4] {
    Says { eq: false, a, b }
    Says { eq: true, a, b }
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
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Statements as linear forms over atoms, and what each atom brings with it.
/// A constant, and atoms with their coefficients, sorted, none of them 0.
/// A numeral's power is worked out up to so many bits.
/// A numeral's power takes its step under fewer successors than this; another's under so many written ones, or at such a numeral.
/// What comes with an atom.
const BITS: u64 = 4_096;
const SUCCESSORS: u32 = 64;
const WRITTEN: u32 = 3;
impl Call<'_, '_, '_> {
impl Forms {
pub fn eq(a: Ex, b: Ex) -> Says {
pub fn le(a: Ex, b: Ex) -> Says {
pub struct Brings {
pub struct Form {
pub struct Forms {
type Terms = Vec<(Option<Atom>, Int)>;
use antt_values::{Cx, Map, Set, Val, View};
use crate::int::Int;
use std::collections::BTreeMap;
use std::rc::Rc;
use super::atoms::{Atom, Is};
use super::Call;
use super::kit::{K, Numerals};
use super::proof::{Node as P, Pf};
use super::read::{Shape, words};
use super::solve::How;
use super::write::{Ex, Node, Says};
}
}
}
}
}
}
}
