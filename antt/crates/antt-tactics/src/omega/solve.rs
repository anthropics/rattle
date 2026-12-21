// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One attempt at one statement: what is at hand is read within the counts, sorted into groups and decided, with splits on demand.
//! A split is dropped if the proof of a case does not rest on it (Gaschnig's backjumping).

use super::Call;
use super::atoms::Is;
use super::forms::{Form, eq, le};
use super::kit::{K, Numerals};
use super::proof::{End, Node as P, Own, Pf, Refuted};
use super::read::{Atom, Stated};
use super::write::{Ex, Node, Says};
use crate::int::Int;
use crate::linear::{Answer, Constraint, decide};
use antt_values::{Cx, Map, Set, Val};
use std::rc::Rc;

/// The first counts of atoms, facts and splits: for each group, and for all that is sorted into groups.
pub const FIRST: [usize; 3] = [64, 128, 24];
const SORTED: [usize; 3] = [512, 1_024, 256];
/// The cases that are not proved at once; the groups apart from the goal's that have splits.
const CASES: usize = 128;
const GROUPS: usize = 16;
/// Two sides that multiply out alike are compared as trees up to so many nodes; a refutation names what is shared.
const AS_A_TREE: u64 = 1_000;
/// The level of the goal's denial; those of cases come after it.
const DENIED: u32 = 1;
/// After so many questions that were left open a split is still tried.
const STOPS: usize = 8;
/// The steps of one question to the solver.
pub const QUESTION: u64 = 200_000;

/// What a hypothesis gives.
#[derive(Clone)]
pub enum Gives {
    Fact(Stated, Pf),
    Sum(Rc<Sum>),
}

/// A term of a sum's type, in head form, and what each side gives under the name of its field.
pub struct Sum {
    pub on: Pf,
    pub ty: Val,
    pub sides: [(Own, Vec<Gives>); 2],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum From {
    /// the list, the goal's binders, the context
    AtHand,
    Field,
    /// of a lemma
    Instance,
}

/// It is taken or left out whole, and counts once.
#[derive(Clone)]
pub struct Hyp {
    pub gives: Gives,
    pub from: From,
}

/// The means of an attempt that concern reading and solving.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct How {
    pub products: bool,
    /// division by an unknown is read; it comes with the sums, which are taken apart whenever they are handed in
    pub sums: bool,
    /// which of the wider readings are on, 0 to 3
    pub wide: u8,
    pub past_the_counts: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    Atoms(usize),
    Facts(usize),
    /// that the goal brings
    Splits(usize),
    Cases(usize),
    /// of one question to the solver
    Steps(u64),
}

/// What an attempt has read, for a refusal and for the choice of the next means.
#[derive(Clone, Default)]
pub struct Seen {
    pub read: usize,
    pub from_fields: usize,
    pub instances: usize,
    pub splits: usize,
    pub apart: usize,
    pub untried: usize,
    pub beyond: usize,
    pub a_product_was_left: bool,
    /// all atoms that were read, the goal's first, in the order met
    pub atoms: Vec<Atom>,
    /// what a further means could serve: a product or a numeral's power at a successor; a division by an unknown
    pub met_a_product: bool,
    pub met_a_division: bool,
}

pub enum Came {
    Proof(Pf),
    /// the atoms of the goal's group that a text has written, in the order met, with values
    Fails(Vec<(Atom, Int)>, Box<Seen>),
    Stopped(Stop, Box<Seen>),
}

/// A hypothesis as it is read.
struct Read<'x> {
    hyp: &'x Hyp,
    atoms: Rc<[Atom]>,
    /// its own facts and splits
    own: [usize; 2],
}

/// What has been let in under some counts.
#[derive(Default)]
struct Room {
    atoms: Set<Atom>,
    taken: [usize; 3],
}

#[derive(Clone)]
enum Split {
    Op(Atom),
    Apart([Val; 2], [Ex; 2], Pf),
    Sum(Rc<Sum>),
}

/// The question about one group, in the case at hand. A *level* counts the binders on the way to the case; what rests on none has level 0.
struct Run {
    cx: Cx,
    how: How,
    rows: Vec<Constraint>,
    facts: Vec<(Says, Pf, u32)>,
    unknown_of: Map<Atom, usize>,
    unknowns: Rc<Vec<Ex>>,
    /// the atoms whose facts and splits have been taken
    active: Vec<Atom>,
    is_active: Set<Atom>,
    brought: Set<Says>,
    /// with its level, and whether it has been made on the way here
    splits: Vec<(Split, u32, bool)>,
    /// a proof of ⊥ among the facts
    absurd: Option<(Pf, u32)>,
    made: usize,
    /// the questions that the solver has left open
    stops: usize,
    /// the goal, if it is an equation: it fails either way
    equation: Option<Says>,
}

/// The values of a run's unknowns, and of atoms that follow from them.
struct Values(Vec<Int>, Map<Atom, Int>);

enum Found {
    /// with the levels on which it rests, sorted
    Proof(Pf, Vec<u32>),
    Values(Values),
    Stopped(Stop),
}

impl Run {
    fn new(cx: Cx, how: How) -> Run {
        Run {
            cx,
            how,
            rows: Vec::new(),
            facts: Vec::new(),
            unknown_of: Map::default(),
            unknowns: Rc::default(),
            active: Vec::new(),
            is_active: Set::default(),
            brought: Set::default(),
            splits: Vec::new(),
            absurd: None,
            made: 0,
            stops: 0,
            equation: None,
        }
    }

    fn mark(&self) -> [usize; 3] {
        [self.rows.len(), self.active.len(), self.splits.len()]
    }

    fn back_to(&mut self, [rows, active, splits]: [usize; 3]) {
        self.rows.truncate(rows);
        (self.facts.drain(rows..)).for_each(|it| _ = self.brought.remove(&it.0));
        (self.active.drain(active..)).for_each(|it| _ = self.is_active.remove(&it));
        self.splits.truncate(splits);
        self.absurd = None;
    }
}

fn root(of: &mut [usize], mut k: usize) -> usize {
    while of[k] != k {
        of[k] = of[of[k]];
        k = of[k];
    }
    k
}

impl Call<'_, '_, '_> {
    fn both_numbers(&mut self, cx: Cx, [a, b]: [Val; 2], how: How) -> [Ex; 2] {
        [a, b].map(|v| self.number(cx, v, how.products))
    }

    /// What the statement says of its sides; of a denied equation, the equation.
    fn as_said(&mut self, cx: Cx, it: Stated, how: How) -> Option<Says> {
        let (Stated::Le(a, b) | Stated::Eq(a, b) | Stated::NotLe(a, b) | Stated::NotEq(a, b)) = it
        else {
            return None;
        };
        let [a, b] = self.both_numbers(cx, [a, b], how);
        Some(match it {
            Stated::Le(..) | Stated::NotLe(..) => le(a, b),
            _ => eq(a, b),
        })
    }

    /// `b < a`
    pub fn above(&mut self, a: Ex, b: Ex) -> Says {
        let next = self.numeral(b).map(|n| Node::Num(n + &Int::ONE));
        le(self.ex(next.unwrap_or(Node::Suc(b))), a)
    }

    /// Its atoms, those of all sides of a sum too, and its own facts and splits.
    fn read<'x>(&mut self, cx: Cx, hyp: &'x Hyp, how: How) -> Read<'x> {
        let (mut todo, mut own, mut all) = (vec![&hyp.gives], [0; 2], Vec::new());
        while let Some(next) = todo.pop() {
            match next {
                Gives::Fact(it, _) => {
                    own[usize::from(matches!(it, Stated::NotEq(..)))] += 1;
                    let says = self.as_said(cx, *it, how);
                    all.extend(says.map(|it| self.closure(cx, it, how)));
                }
                Gives::Sum(sum) => {
                    own[1] += 1;
                    todo.extend(sum.sides.iter().flat_map(|it| &it.1).rev());
                }
            }
        }
        let atoms = match all.len() {
            1 => all.swap_remove(0),
            _ => Rc::from(all.concat()),
        };
        self.toil(1 + atoms.len() as u64 / 2);
        Read { hyp, atoms, own }
    }

    /// Lets it in, unless it passes one of the counts: that one's place.
    fn let_in(
        &mut self,
        (cx, how): (Cx, How),
        room: &mut Room,
        (atoms, own): (&[Atom], [usize; 2]),
        most: [usize; 3],
    ) -> Result<(), usize> {
        let (mut taken, mut new) = (room.taken, Vec::new());
        (taken[1], taken[2]) = (taken[1] + own[0], taken[2] + own[1]);
        for &x in atoms {
            if room.atoms.insert(x) {
                new.push(x);
                let brings = self.brought_by(cx, x, how);
                // (a product that is multiplied out counts by its monomials, and a remainder's facts are its quotient's)
                let (whole, twice) = match self.class(x).is {
                    Is::Op(K::Mul, ..) => (how.products, false),
                    Is::Op(K::Mod, ..) => (false, true),
                    _ => (false, false),
                };
                taken[0] += usize::from(!whole);
                taken[1] += if twice { 0 } else { brings.facts.len() };
                taken[2] += usize::from(brings.cases.is_some());
            }
        }
        let passed = (0..3).find(|&k| taken[k] > most[k]);
        match passed.filter(|_| !how.past_the_counts) {
            Some(k) => {
                new.iter().for_each(|it| _ = room.atoms.remove(it));
                Err(k)
            }
            None => {
                room.taken = taken;
                Ok(())
            }
        }
    }

    /// A proof that needs no hypothesis, no split and no solver.
    pub fn at_sight(&mut self, cx: Cx, it: Stated) -> Option<Pf> {
        let how = How::default();
        let says = self.as_said(cx, it, how)?;
        let form = self.form(says);
        let signs = |sign: i32| form.a.iter().all(|it| it.1.signum() == sign);
        let holds = match it {
            Stated::Le(..) => signs(1) && !form.c.is_neg(),
            Stated::Eq(..) => form.a.is_empty() && form.c.is_zero(),
            Stated::NotLe(..) => signs(-1) && form.c.is_neg(),
            _ => false,
        };
        match holds.then(|| self.attempt(cx, it, &[], how))? {
            Came::Proof(it) => Some(it),
            _ => None,
        }
    }

    /// A proof of the statement. `hyps` stand in the order in which they are to be read.
    pub fn attempt(&mut self, cx: Cx, it: Stated, hyps: &[Hyp], how: How) -> Came {
        self.known.atoms.writes = false;
        let (goal, mut seen) = (self.as_said(cx, it, how), Box::<Seen>::default());
        if let (Stated::Eq(a, _), Some(says)) = (it, goal) {
            let form = self.form(says);
            if says.a == says.b {
                let a = self.written_number(cx, a);
                return Came::Proof(self.pf(P::Refl(a)));
            } else if form.a.is_empty()
                && form.c.is_zero()
                && [says.a, says.b]
                    .iter()
                    .all(|&e| self.extent(e)[0] <= AS_A_TREE)
            {
                return Came::Proof(self.pf(P::Same(says.a, says.b)));
            }
        }
        if let (Stated::Le(_, b), Some(says)) = (it, goal)
            && let Some(proof) = self.above_a_numeral(cx, says, b)
        {
            return Came::Proof(proof);
        }
        let of_the_goal = goal.map_or(Rc::from([]), |it| self.closure(cx, it, how));
        let (mut first, mut sorted) = (Room::default(), Room::default());
        let own = (&*of_the_goal, [usize::from(goal.is_some()), 0]);
        if let Err(k) = self.let_in((cx, how), &mut first, own, FIRST) {
            seen.atoms = of_the_goal.to_vec();
            let stop = [Stop::Atoms, Stop::Facts, Stop::Splits][k](FIRST[k]);
            return Came::Stopped(stop, self.seen(cx, seen, how));
        }
        _ = self.let_in((cx, how), &mut sorted, own, SORTED);
        let mut read = Vec::new();
        for hyp in hyps {
            if let Gives::Fact(its, proof) = hyp.gives
                && std::mem::discriminant(&its) == std::mem::discriminant(&it)
                && self.as_said(cx, its, how) == goal
            {
                return Came::Proof(proof);
            }
            let it = self.read(cx, hyp, how);
            match self.let_in((cx, how), &mut sorted, (&it.atoms, it.own), SORTED) {
                Ok(()) => read.push(it),
                Err(_) => seen.beyond += 1,
            }
        }
        let groups = self.groups(&of_the_goal, &read);
        let (mut rooms, mut taken) = (vec![first], vec![Vec::new()]);
        let mut met = Set::from_iter(of_the_goal.iter().copied());
        seen.atoms = of_the_goal.to_vec();
        for (it, group) in read.iter().zip(groups) {
            if group == rooms.len() {
                rooms.push(Room::default());
                taken.push(Vec::new());
            }
            let its = (&*it.atoms, it.own);
            if (self.let_in((cx, how), &mut rooms[group], its, FIRST)).is_err() {
                seen.beyond += 1;
                continue;
            }
            taken[group].push(it);
            seen.read += 1;
            seen.from_fields += usize::from(it.hyp.from == From::Field);
            seen.instances += usize::from(it.hyp.from == From::Instance);
            seen.apart += usize::from(group > 0);
            seen.atoms
                .extend(it.atoms.iter().filter(|x| met.insert(**x)));
        }
        // (what is false with no atom needs no case; a group may have lost all that it had)
        for one in (taken.iter().skip(1).flatten()).filter(|it| it.atoms.is_empty()) {
            let mut alone = Run::new(cx, how);
            self.take_in(&mut alone, &one.hyp.gives, 0);
            if let Found::Proof(no, _) = self.refute(&mut alone, DENIED + 1) {
                return Came::Proof(self.by_absurdity(cx, it, no));
            }
        }
        let mut run = Run::new(cx, how);
        self.numbered(&mut run, &of_the_goal, &taken[0]);
        let failed = match self.of_the_goal(&mut run, (it, goal), &taken[0]) {
            Found::Proof(it, _) => return Came::Proof(it),
            failed => failed,
        };
        seen.splits = run.made;
        let mut with_splits = 0;
        let apart = rooms.iter().zip(&taken).skip(1);
        for (room, hyps) in apart.filter(|it| !it.0.atoms.is_empty()) {
            with_splits += usize::from(room.taken[2] > 0);
            if room.taken[2] > 0 && with_splits > GROUPS && !how.past_the_counts {
                seen.untried += 1;
                continue;
            }
            let mut apart = Run::new(cx, how);
            self.numbered(&mut apart, &[], hyps);
            hyps.iter()
                .for_each(|it| self.take_in(&mut apart, &it.hyp.gives, 0));
            match self.refute(&mut apart, DENIED + 1) {
                Found::Proof(no, _) => return Came::Proof(self.by_absurdity(cx, it, no)),
                Found::Values(_) => {}
                Found::Stopped(_) => seen.untried += 1,
            }
        }
        match failed {
            Found::Values(mut values) => {
                let ours = |x: &&Atom| rooms[0].atoms.contains(x) && !self.class(**x).own;
                let shown = Vec::from_iter(seen.atoms.iter().filter(ours).copied());
                let value = |x| (x, self.value_shown(&run, &mut values, x));
                let shown = shown.into_iter().map(value).collect();
                Came::Fails(shown, self.seen(cx, seen, how))
            }
            Found::Stopped(stop) => Came::Stopped(stop, self.seen(cx, seen, how)),
            Found::Proof(..) => unreachable!("it was returned"),
        }
    }

    /// An order from 0 up, or between two numerals, by the native comparison.
    fn above_a_numeral(&mut self, cx: Cx, it: Says, above: Val) -> Option<Pf> {
        let a = self.numeral(it.a)?.clone();
        if a.is_zero() {
            let (zero_le, b) = (
                self.tc.m.data(self.kit.le.0).first_con,
                self.written_number(cx, above),
            );
            return Some(self.pf(P::Con(zero_le, b)));
        }
        let b = self.numeral(it.b).filter(|b| a <= **b)?.clone();
        let [a, b] = [&a - &Int::ONE, b].map(|n| self.tc.numeral(&n));
        let proof = self.kit.below(self.tc, a, b);
        Some(self.pf(P::Tm(proof, 0)))
    }

    /// The group of each hypothesis, numbered as they are met; the goal's is 0. A goal with no atom joins the nearest hypothesis that has one.
    fn groups(&mut self, goal: &[Atom], read: &[Read]) -> Vec<usize> {
        let (mut of, mut first) = (Vec::from_iter(0..=read.len()), Map::default());
        let all = [goal].into_iter().chain(read.iter().map(|it| &*it.atoms));
        for (k, atoms) in all.enumerate() {
            for &x in atoms {
                let other = *first.entry(x).or_insert(k);
                let (a, b) = (root(&mut of, k), root(&mut of, other));
                of[a.max(b)] = a.min(b);
            }
        }
        if let Some(k) =
            (read.iter().position(|it| !it.atoms.is_empty())).filter(|_| goal.is_empty())
        {
            of[k + 1] = 0;
        }
        let mut numbers = Map::from_iter([(0, 0)]);
        let number = |k| {
            let next = numbers.len();
            *numbers.entry(root(&mut of, k)).or_insert(next)
        };
        (1..=read.len()).map(number).collect()
    }

    /// Notes what a further means could serve.
    fn seen(&mut self, cx: Cx, mut seen: Box<Seen>, how: How) -> Box<Seen> {
        for x in seen.atoms.clone() {
            let wants = self.wants_a_reading(cx, x);
            seen.met_a_product |= wants[0];
            (0..3).for_each(|k| self.later.met_for_wide[k] |= wants[k + 1]);
            match self.class(x).is {
                Is::Op(K::Div | K::Mod, _, b) => {
                    let by = self.number(cx, b, false);
                    seen.met_a_division |= self.numeral(by).is_none_or(Int::is_zero);
                }
                Is::Op(K::Mul, ..) if how.products => {
                    seen.a_product_was_left |= self.multiplied(cx, x).is_none();
                }
                _ => {}
            }
        }
        (seen.atoms).retain(|&x| !matches!(self.class(x).is, Is::Monomial(_)));
        seen
