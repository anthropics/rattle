// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linear arithmetic over the classes of numbers, the cases of `-`, `min`, `max`, division and `≢`, and the values.
//!
//! A class is one unknown, for which one of its terms *stands*: a numeral, else an atom, else a sum. A *row* is an order or an
//! equation with its proof. The values satisfy all rows that have been gone through, short of a run that used up its share, so only
//! what a new row touches is solved anew.

use super::proof::{Of, P, Pf, Under, V};
use super::says::St;
use super::sums::{Lin, a_law, bounds};
use super::terms::N;
use super::told::Count;
use super::trail::{Lists, Marks, Number, Once, Row as ByTerm, Stack, Table, Undo, undone};
use super::{Search, Stop, Try};
use crate::int::Int;
use crate::linear::{Answer, Constraint, Refutation, decide};
use crate::omega::kit::K;
use crate::omega::write::{Asked, Ex, Exs, Node, Plan, Says};
use antt_values::{Map, Name, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps of one run of the decision procedure, and the count of these cases in a search.
const A_RUN: u64 = 10_000;
const CASES: u64 = 20_000;
/// The steps that a run has more for each row.
const A_ROW: u64 = 64;
/// From so many cases on, the bounds of operations are rows.
const MANY: u64 = 12;
/// A number of which nothing is known gets a value of its own from here on.
const FREE: i128 = 1_000_003;
/// Up to so many pairs are kept apart one by one.
const FEW_APART: usize = 6;
/// How far above its value a number's bound is looked for.
const NEAR: i128 = 15;
/// A power is worked out at the values up to so many bits, and a product if one factor has no more.
const BITS: u32 = 1_024;

#[derive(Clone, Copy)]
enum By {
    Proof(P),
    /// the two terms are the same
    Same(N, N),
    /// a bound, by its place in [`bounds`], that holds of this operation in both its cases
    Bound(N, usize),
}

#[derive(Clone)]
struct Row {
    says: Says,
    /// `b - a`
    sum: Rc<Lin>,
    by: By,
}

undone! {
    /// What is undone after assumptions that the arithmetic makes for itself (`refuted_under`).
    pub struct Known {
        rows: Stack<Row>,
        rows_of: Lists<N, u32>,
        /// for a class, by its root: the term that stands for it, plus one
        stands: ByTerm<u32>,
        atoms: Once<N>,
        /// the atoms whose values go by cases
        by_cases: Stack<N>,
        /// those of which a case is assumed; where a run was too hard, the values may still break that case
        cased: Once<N>,
        /// rows that the values may break, and how many of them have been gone through
        doubtful: Stack<u32>,
        gone_through: Number,
        /// how many of those that go by cases have their bounds among the rows
        bounded: Number,
        /// how many rows there were when a run last used up its share
        given_up: Number,
        orders: Table<(N, N), P>,
    }
}

undone! {
    pub struct Numbers {
        known: Known,
        /// for atoms that stand, or stood, for their classes
        values: Table<N, Int>,
        /// changes whenever a value may change; `checked` is the version that was last solved
        version: Number,
        checked: Number,
        seen: Number,
        joined: Number,
        denied: Number,
        unequal: Stack<(N, N, P)>,
        pub back: super::returns::Returns,
    }
}

/// A refutation, with what the writer asks of it.
struct Refuted {
    it: Refutation,
    facts: Vec<Says>,
    rows: Map<usize, Vec<(usize, Int)>>,
    vars: Vec<Ex>,
}

impl Refuted {
    fn asked<'a>(
        &'a self,
        exs: &'a Exs,
        rows: &'a dyn Fn(usize) -> Vec<(usize, Int)>,
        goal: Option<(Says, usize)>,
    ) -> Asked<'a> {
        let (facts, vars) = (&self.facts[..], &self.vars[..]);
        Asked {
            exs,
            facts,
            rows,
            vars,
            goal,
        }
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// sums as the writer of proofs takes them; an atom is a term, by its number
    pub exs: Exs,
    pub sums: Map<N, (Ex, Rc<Lin>)>,
    /// each with the proofs of its facts, and its term or, until that is written, the order that it proves
    refuted: Vec<(Rc<Refuted>, Vec<By>, Result<Tm, Option<(Says, usize)>>)>,
    laws: Map<(u8, usize), Tm>,
    /// unknowns of a run that used up its share
    too_hard: Set<N>,
    /// the steps that went into keeping many pairs apart
    pub for_many: u64,
    versions: u64,
    /// values that were worked out at this version, with so many classes joined
    worked_out: ((u64, usize), Map<N, Int>),
    /// a case of `-`, `min`, `max` or a division has been made, or spared by working the operation out
    pub needed_a_case: bool,
}

/// Unknowns that the equations tell, as sums over the others.
pub type Solved = Map<N, Lin>;

/// What the values break.
#[derive(Clone, Copy)]
enum Broken {
    Operation(K, N),
    Unequal(N, N, P),
}

impl Search<'_, '_, '_> {
    /// `by` proves `a ≤ b`.
    pub fn know_an_order(&mut self, a: N, b: N, by: P) {
        self.see(a);
        self.see(b);
        self.catch_up();
        self.a_row(false, a, b, By::Proof(by));
        // (what is at most 0 is 0, and calls compute with that; not where the term is read, since a value carried along this path does not)
        if self.numeral(b).is_some_and(Int::is_zero)
            && self.summands(a).is_none()
            && self.call.is_as_any_other(self.tc)
        {
            let (least, of) = (self.tc.m.data(self.kit.le.0).first_con, self.order(b, a));
            let (it, of) = (self.term(a), Of::Type(self.ty(of)));
            let down = self.pf(Pf::Con(least, [it].into()), of);
            let path = self.both_ways(a, b, [by, down]);
            self.join(path);
        }
        let between = |&it: &N| {
            matches!(self.operation(it), Some(K::Sub | K::Min | K::Max))
                && self.kids(it).contains(&b)
        };
        let all = Vec::from_iter(self.users_of(a).filter(between));
        all.into_iter()
            .for_each(|it| self.numbers.back.ordered.push(it));
    }

    fn changed(&mut self) {
        self.of_numbers.versions += 1;
        self.numbers.version.0 = self.of_numbers.versions;
    }

    fn a_row(&mut self, eq: bool, a: N, b: N, by: By) {
        if let (false, By::Proof(p)) = (eq, by) {
            if self.numbers.known.orders.get(&(a, b)).is_some() {
                return;
            }
            self.numbers.known.orders.insert((a, b), p);
        }
        let [x, y] = [a, b].map(|n| self.summed(n));
        let sum = Rc::new(y.1.plus(&-Int::ONE, &x.1));
        self.row(Says { eq, a: x.0, b: y.0 }, sum, by);
    }

    fn row(&mut self, says: Says, sum: Rc<Lin>, by: By) {
        self.toil(1 + sum.terms.len() as u64 + sum.long_work(&Int::ONE));
        let known = &mut self.numbers.known;
        let at = known.rows.len() as u32;
        known.doubtful.push(at);
        sum.terms.iter().for_each(|it| known.rows_of.push(it.0, at));
        let atoms = Vec::from_iter(sum.terms.iter().map(|it| it.0));
        known.rows.push(Row { says, sum, by });
        self.changed();
        self.take_in(atoms);
    }

    fn stands(&self, n: N) -> Option<N> {
        let root = self.root(n);
        self.numbers.known.stands.get(root.0).checked_sub(1).map(N)
    }

    /// A numeral ranks first, then an atom that has a value, any atom, a sum.
    fn standing(&self, n: N) -> u8 {
        match self.summands(n) {
            Some([]) => 0,
            Some(_) => 3,
            None => 2 - u8::from(self.numbers.values.get(&n).is_some()),
        }
    }

    /// `n`, of the class of `root`, counts for the arithmetic from now on.
    fn meets(&mut self, root: N, n: N) {
        let had = self.numbers.known.stands.get(root.0).checked_sub(1).map(N);
        let Some(had) = had.filter(|&it| it != n) else {
            self.numbers.known.stands.set(root.0, n.0 + 1);
            return;
        };
        let (first, other) = match self.standing(n) < self.standing(had) {
            true => (n, had),
            false => (had, n),
        };
        self.numbers.known.stands.set(root.0, first.0 + 1);
        self.changed();
        if self.standing(other) == 3 {
            return self.a_row(true, first, other, By::Same(first, other));
        }
        let values = &self.numbers.values;
        if values.get(&other).is_some()
            && values.get(&other) != self.numeral(first).or(values.get(&first))
        {
            for x in self.class(root) {
                let known = &mut self.numbers.known;
                (known.rows_of.get(&x).to_vec().into_iter()).for_each(|it| known.doubtful.push(it));
            }
        }
    }

    /// These atoms count for the arithmetic from now on, with what their operations bring.
    fn take_in(&mut self, mut todo: Vec<N>) {
        self.probe();
        while let Some(x) = todo.pop() {
            if !self.numbers.known.atoms.insert(x) {
                continue;
            }
            self.meets(self.root(x), x);
            let op = self.operation(x);
            if let Some(K::Sub | K::Min | K::Max | K::Div | K::Mod) = op {
                for k in 0..2 {
                    todo.extend(self.lin(self.kid(x, k)).terms.iter().map(|it| it.0));
                }
            }
            match op {
                Some(K::Sub | K::Min | K::Max) => self.numbers.known.by_cases.push(x),
                Some(K::Mod) => todo.push(self.operate(K::Div, &[self.kid(x, 0), self.kid(x, 1)])),
                Some(K::Div) => self.divides(x),
                _ => {}
            }
        }
    }

    /// The rows that a quotient and its remainder bring.
    fn divides(&mut self, q: N) {
        let (a, b) = (self.kid(q, 0), self.kid(q, 1));
        let r = self.operate(K::Mod, &[a, b]);
        let product = self.operate(K::Mul, &[b, q]);
        let whole = self.operate(K::Add, &[product, r]);
        let seen = self.is_seen(q) || self.is_seen(r);
        for n in [q, r, product] {
            if seen { self.see(n) } else { self.add(n) }
        }
        let less = (self.numeral(b).filter(|k| k.is_pos())).map(|k| k - &Int::ONE);
        let x = self.term(a);
        let Some(less) = less else {
            let y = self.term(b);
            let by = self.by(K::DivAny, &[x, y], Of::Path(whole, a));
            self.numbers.known.by_cases.push(q);
            return self.a_row(true, whole, a, By::Proof(by));
        };
        let less = self.numeral_term(&less);
        let (k, above) = (self.term(less), self.suc(r));
        let by = self.by(K::DivFact, &[x, k], Of::Path(whole, a));
        self.a_row(true, whole, a, By::Proof(by));
        let by = self.by(K::ModFact, &[x, k], Of::Untold);
        self.a_row(false, above, b, By::Proof(by));
    }

    /// An atom in sight among the terms of the class.
    fn an_atom(&self, of: N) -> Option<N> {
        let atom = |it: &N| self.summands(*it).is_none() && self.is_seen(*it);
        self.class(of).into_iter().filter(atom).min()
    }

    /// Takes in the classes that were joined, the terms that came into sight and the equations that were denied.
    pub fn catch_up(&mut self) {
        while let Some(&(went, stayed)) = self.equal.joined.get(self.numbers.joined.at()) {
            self.numbers.joined.0 += 1;
            let [a, b] = [went, stayed].map(|it| self.numbers.known.stands.get(it.0));
            if let Some(n) = a.checked_sub(1) {
                self.meets(stayed, N(n));
            }
            if a != 0 || b != 0 {
                if let Some(k) = self.form(stayed).filter(|&it| self.numeral(it).is_some()) {
                    self.meets(stayed, k);
                }
                self.changed();
                self.numbers.back.joined.push(stayed);
            }
        }
        while let Some(&n) = self.equal.seen.get(self.numbers.seen.at()) {
            self.numbers.seen.0 += 1;
            if self.summands(n).is_some() {
                self.meets(self.root(n), n);
                self.numbers.back.joined.push(n);
            } else if (self.operation(n)).is_some_and(|it| it != K::Mul && it != K::Pow)
                || self.stands(n).is_some_and(|it| self.standing(it) == 3)
            {
                self.take_in(vec![n]);
            }
        }
        // (a sum that stands for a class with an atom in sight gives way to it)
        while let Some(&n) = (self.numbers.back.joined).get(self.numbers.back.gone_through.at()) {
            self.numbers.back.gone_through.0 += 1;
            if self.stands(n).is_some_and(|it| self.standing(it) == 3)
                && let Some(x) = self.an_atom(n)
            {
                self.take_in(vec![x]);
            }
        }
        while let Some(&(a, b, no, empty)) = self.denied().get(self.numbers.denied.at()) {
            self.numbers.denied.0 += 1;
            let bottom = matches!(self.view(empty), View::Data(d, ..) if d == self.kit.bottom.0);
            if bottom && self.is_a_number(a) {
                self.numbers.unequal.push((a, b, no));
                self.take_in_both(a, b);
                self.changed();
            }
        }
    }

    fn take_in_both(&mut self, a: N, b: N) {
        let [x, y] = [a, b].map(|n| self.lin(n));
        self.take_in(x.terms.iter().chain(&y.terms).map(|it| it.0).collect());
    }

    /// Finds values or a clash, if anything has changed, and hands back what follows at once. Whether anything was added.
    pub fn check_the_numbers(&mut self) -> Try<bool> {
        self.catch_up();
        if self.numbers.checked.0 != self.numbers.version.0 {
            self.bound_operations();
            if let Some(no) = self.solve(true)? {
                self.clashes(no, self.kit.absurd);
                return Ok(true);
            }
            self.numbers.checked = self.numbers.version;
        }
        self.hand_back()
    }

    // Values.

    pub fn version(&self) -> u64 {
        self.numbers.version.0
    }

    /// What a number comes to at the values of the case.
    pub fn value(&mut self, n: N) -> Int {
        self.catch_up();
        self.valued(n)
    }

    /// How often a value has been given on the way to the case: while it stays, so do the values.
    pub fn version_of_the_values(&mut self) -> u64 {
        self.catch_up();
        self.numbers.values.changes() as u64
    }

    /// Its value, if the facts of the case speak of it.
    pub fn told_value(&mut self, n: N) -> Option<Int> {
        let told = |s: &Self, x: N| s.stands(x).is_some_and(|it| s.standing(it) < 2);
        let all = self.lin(self.stands(n).unwrap_or(n));
        (all.terms.iter().all(|it| told(self, it.0))).then(|| self.value(n))
    }

    pub(super) fn valued(&mut self, n: N) -> Int {
        let sum = self.lin(n);
        self.sum_valued(&sum)
    }

    /// The product, paid for by the lengths of its factors.
    pub fn times(&mut self, a: &Int, b: &Int) -> Int {
        let [x, y] = [a, b].map(|it| u64::from(it.bits() / 64));
        self.toil(x * y / 2 + (x + y) / 4);
        a * b
    }

    fn sum_valued(&mut self, sum: &Lin) -> Int {
        self.toil(sum.terms.len() as u64 + u64::from(sum.c.bits() / 256));
        (sum.terms.iter()).fold(sum.c.clone(), |all, (x, k)| {
            let its = self.of_an_atom(*x);
            all + self.times(k, &its)
        })
    }

    fn of_an_atom(&mut self, x: N) -> Int {
        self.probe();
        let known = self.form(x).and_then(|it| self.numeral(it));
        let it = self.stands(x).unwrap_or(self.root(x));
        if let Some(k) = known.or(self.numbers.values.get(&it)) {
            return k.clone();
        }
        let version = (self.numbers.version.0, self.equal.joined.len());
        let kept = &mut self.of_numbers.worked_out;
        if kept.0 != version {
            *kept = (version, Map::default());
        }
        if let Some(k) = kept.1.get(&it) {
            return k.clone();
        }
        let free = Int::from(FREE + 1_009 * i128::from(it.0));
        // (working it out may come back to the same class)
        kept.1.insert(it, free.clone());
        let k = match self.summands(it) {
            Some(_) => self.valued(it),
            None => self.operated(it).unwrap_or(free),
        };
        self.of_numbers.worked_out.1.insert(it, k.clone());
        k
    }

    /// What an operation comes to at the values of its arguments.
    pub fn operated(&mut self, n: N) -> Option<Int> {
        let op = self.operation(n)?;
        let [a, b] = [0, 1].map(|k| self.valued(self.kid(n, k)));
        (op != K::Mul || a.bits().min(b.bits()) <= BITS).then_some(())?;
        self.toil(u64::from(a.bits() / 64 + 1) * u64::from(b.bits() / 64 + 1));
        Some(match op {
            K::Sub => (a - b).max(Int::ZERO),
            K::Min => a.min(b),
            K::Max => a.max(b),
            K::Mul => self.by_its_monomials(n).unwrap_or(a * b),
            K::Div if b.is_zero() => b,
            K::Mod if b.is_zero() => a,
            K::Div => a.div_floor(&b),
            K::Mod => a.rem_euclid(&b),
            _ => {
                let bits = |it: i128| it.saturating_mul(a.bits().into());
                let times = (b.to_i128()).filter(|&it| bits(it) <= BITS.into())?;
                (0..times.min(BITS.into())).fold(Int::ONE, |all, _| &all * &a)
            }
        })
    }

    fn what_is_broken(&mut self) -> Option<Broken> {
        let unvalued = |s: &Self, n| s.stands(n) == Some(n) && s.standing(n) == 2;
        // An operation with no value comes to what its arguments give, unless an equation may lead from them back to it.
        let tied = |&n: &N| unvalued(self, n) && !self.has_no_equal(n);
        let tied = self.numbers.known.by_cases.iter().any(tied);
        for k in 0..self.numbers.known.by_cases.len() {
            let n = self.numbers.known.by_cases[k];
            let op = self.operation(n).expect("an operation");
            self.toil(1);
            let free = op != K::Div && !tied && unvalued(self, n);
            let hard = self.of_numbers.too_hard.contains(&self.put_for(n));
            let known =
                self.numbers.known.cased.contains(&n) || self.numbers.back.settled.contains(&n);
            if hard {
                self.broken.at(Count::Arithmetic);
            }
            let holds = if free || hard || known {
                true
            } else if op == K::Div {
                let (a, b) = (self.kid(n, 0), self.kid(n, 1));
                let r = self.operate(K::Mod, &[a, b]);
                let hard = self.of_numbers.too_hard.contains(&self.put_for(r));
                let [a, b, q, r] = [a, b, n, r].map(|it| self.valued(it));
                match b.is_zero() {
                    _ if hard => true,
                    true => q.is_zero() && r == a,
                    false => r < b && q <= a,
                }
            } else {
                Some(self.valued(n)) == self.operated(n)
            };
            if !holds {
                return Some(Broken::Operation(op, n));
            }
        }
        (0..self.numbers.unequal.len()).find_map(|k| {
            let (a, b, no) = self.numbers.unequal[k];
            let open = |s: &mut Self, n| {
                (s.lin(n).terms.iter()).all(|it| !s.of_numbers.too_hard.contains(&s.put_for(it.0)))
            };
            (self.valued(a) == self.valued(b) && open(self, a) && open(self, b))
                .then_some(Broken::Unequal(a, b, no))
        })
    }

    // Solving.

    /// A proof of ⊥; else the values are mended so that they satisfy all rows and, with `cases`, respect all that goes by cases.
    fn solve(&mut self, cases: bool) -> Try<Option<P>> {
        self.descend();
        while let Some(&at) =
            (self.numbers.known.doubtful).get(self.numbers.known.gone_through.at())
        {
            if !(self.is_satisfied(at) || self.is_given_up(at) || self.filled_in(at))
                && let Some(no) = self.run_from(at)?
            {
                return Ok(Some(no));
            }
            self.numbers.known.gone_through.0 += 1;
        }
        match if cases { self.what_is_broken() } else { None } {
            Some(Broken::Operation(..)) if self.worked_through() => Ok(None),
            Some(it) => self.in_cases(it),
            None => Ok(None),
        }
    }

    /// It was there when a run used up its share, and names an unknown of such a run.
    fn is_given_up(&self, at: u32) -> bool {
        let hard = |it: &(N, Int)| self.of_numbers.too_hard.contains(&self.put_for(it.0));
        let known = &self.numbers.known;
        u64::from(at) < known.given_up.0 && known.rows[at as usize].sum.terms.iter().any(hard)
    }

    /// Whether the row holds once its unknowns that have no value yet get one: what they compute to, or 0.
    fn filled_in(&mut self, at: u32) -> bool {
        let (mut marks, sum) = (
            Marks::new(),
            self.numbers.known.rows[at as usize].sum.clone(),
        );
        self.numbers.values.mark(&mut marks);
        self.give_values(&sum);
        let holds = self.is_satisfied(at);
        if !holds {
            self.numbers.values.back(&mut &marks[..]);
        }
        self.changed();
        holds
    }

    fn give_values(&mut self, sum: &Lin) {
        self.descend();
        for (x, _) in &sum.terms {
            let x = self.put_for(*x);
            if self.standing(x) != 2 {
                continue;
            }
            self.numbers.values.insert(x, Int::ZERO);
            let known = |&n: &N| self.numbers.known.atoms.contains(&n);
            let computes = |&n: &N| {
                self.operation(n)
                    .is_some_and(|it| it != K::Pow && it != K::Mul)
            };
            if let Some(n) = self.class(x).into_iter().filter(known).find(computes) {
                for k in 0..2 {
                    let part = self.lin(self.kid(n, k));
                    self.give_values(&part);
                }
                self.of_numbers.needed_a_case |=
                    !matches!(self.operation(n), Some(K::Div | K::Mod));
                self.changed();
                let k = self.operated(n).expect("an operation");
                self.numbers.values.insert(x, k);
            }
        }
    }

    /// Whether all is respected once each operation but a power that has a value is worked out from its arguments, parts first.
    fn worked_through(&mut self) -> bool {
        let (mut marks, mut rows) = (Marks::new(), Vec::new());
        self.numbers.values.mark(&mut marks);
        let mut all = self.numbers.known.atoms.all().to_vec();
        all.retain(|&n| self.operation(n).is_some_and(|it| it != K::Pow));
        all.sort_unstable();
        self.toil(self.numbers.known.atoms.all().len() as u64);
