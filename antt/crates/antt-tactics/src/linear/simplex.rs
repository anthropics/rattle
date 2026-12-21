// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branch and bound (Land and Doig) over the dual simplex method. Where the least point has fractions, the means are, in turn: rows
//! rounded on the lattice of the equations; a few splits on variables; bounds in coordinates that suit the rows; splits on the narrow
//! forms, which come to an end. Now and then the narrowest of these are rounded, and those with one value left are set aside.

use super::front::Front;
use super::lattice::{Is, Lattice};
use super::narrow::{Bounds, Fact, Narrow, bounds, narrow};
use super::tableau::{Basis, Go, Line, STEP, TURN, Tableau, Terms, Work, collected};
use super::{Answer, Block, Constraint, Refutation, Spent};
use crate::int::Int;
use std::cmp::Ordering;
use std::rc::Rc;

pub fn decide(all: &[Constraint], vars: usize, most: u64) -> (Answer, Spent) {
    // (the first look at each row is paid by whoever has made it)
    let free = FREE * all.len() as u64;
    let whole = most.saturating_mul(STEP).saturating_add(free);
    let mut work = Work {
        left: whole,
        long: 0,
    };
    let fails = |row: &Constraint| row.c.is_neg() || row.eq && !row.c.is_zero();
    let asked = |work: &mut Work| {
        work.pay(all.len() as u64)?;
        if !all.iter().any(fails) {
            return Ok(Answer::Values(vec![Int::ZERO; vars]));
        }
        let front = Front::of(all, vars, work)?;
        let answer = answer(&front.rows, front.least.len(), work)?;
        front.back(all, answer, work)
    };
    let answer = asked(&mut work).unwrap_or(Answer::Stopped);
    let steps = (whole - work.left).saturating_sub(free).div_ceil(STEP);
    let long = steps.min(work.long / STEP);
    (answer, Spent { steps, long })
}

/// A split has two sides, `2·split` and `2·split + 1`, which are also the places of their rows in `Tableau::more`.
type Side = usize;

struct Split {
    under: Option<Side>,
    /// the proofs of its sides
    done: [Option<usize>; 2],
    /// what it stands under has been refuted
    idle: bool,
    /// how many splits it stands under
    depth: usize,
    /// One side has been refuted, so the other holds under this side, which may lie further up.
    holds: Option<Option<Side>>,
    /// of each side, the sides that so hold under it
    known: [Vec<Side>; 2],
    /// of a fact: the columns that refute its denial, and whether a later fact says more
    why: Terms,
    spare: bool,
    /// the narrow form on which it is
    on: Option<usize>,
}

enum Why {
    Clash(Terms),
    Split(usize),
}

struct Proof {
    why: Why,
    /// the sides on which it rests, in order
    rests_on: Vec<Side>,
    /// how deep its blocks nest
    nests: u32,
}

struct Search<'a> {
    given: usize,
    vars: usize,
    t: Tableau<'a>,
    splits: Vec<Split>,
    proofs: Vec<Proof>,
    open: Vec<Open>,
    /// the basis at which the given rows first held
    root: Basis,
    /// the sides that hold under none
    known: Vec<Side>,
    /// the least point at whole numbers so far
    best: Option<Basis>,
}

/// A side to look at, or the whole.
struct Open {
    side: Option<Side>,
    /// It has no point below that of this basis. If a variable is named, each of its points is greater in a later variable.
    from: Basis,
    past: Option<usize>,
    /// it is split without a look at the others
    due: bool,
}

/// The order of two such lower bounds.
fn order(a: (&Basis, Option<usize>), b: (&Basis, Option<usize>), work: &mut Work) -> Go<Ordering> {
    let (last, past) = (a.1.cmp(&b.1), a.1.max(b.1));
    let counts = |it: &&(usize, Rc<Line>)| !it.1.c.is_zero() && Some(it.0) > past;
    let [mut a, mut b] = [a, b].map(|it| it.0.iter().rev().filter(counts));
    loop {
        work.pay(2)?;
        let order = match (a.next(), b.next()) {
            (Some(a), Some(b)) if a.0 == b.0 && Rc::ptr_eq(&a.1, &b.1) => continue,
            (Some(a), Some(b)) if a.0 == b.0 => (work
                .times(&a.1.d, &b.1.c)?
                .cmp(&work.times(&b.1.d, &a.1.c)?))
            .reverse(),
            (None, None) => return Ok(last),
            (a, b) => a.map(|it| it.0).cmp(&b.map(|it| it.0)),
        };
        if order.is_ne() {
            return Ok(order);
        }
    }
}

fn values(at: &Basis, vars: usize) -> Answer {
    let mut all = vec![Int::ZERO; vars];
    (at.iter()).for_each(|(x, line)| all[*x] = line.c.div_floor(&line.d));
    Answer::Values(all)
}

/// Where to branch.
struct Forms {
    lattice: Lattice,
    rows: Vec<usize>,
    /// the columns of the variables, then of the inequalities, by the first coordinates
    items: Vec<(usize, Int, Terms)>,
    /// a column whose value is `rest + g·form`, with `rest` below `g`
    rounded: Vec<(usize, [Int; 2], Terms)>,
    bounds: Option<Bounds>,
    narrow: Option<Narrow>,
}

enum On {
    Rounds(Fact),
    /// the place of a narrow form, the second side, and the side on which the point lies, if it does
    Narrow(usize, Constraint, Option<usize>),
    Last(usize),
}

/// The work for each row that is not counted.
const FREE: u64 = 32;
/// How many splits on variables are tried, at most, before the bounds are looked at, and before the narrow forms are sought.
const FIRST: [usize; 2] = [3, 12];
/// How many splits on narrow forms, beside one for each, are made before these are chosen anew.
const PATIENCE: usize = 24;
/// After how many of those splits the narrowest forms are first rounded, and after how many more again.
const PEELED: [usize; 2] = [8, 20];
/// The steps that may go into smaller values: so many, and as many as were spent to find the first, up to so many.
const SMALLER: [u64; 2] = [100, 400];

/// The refutation by an equation whose constant is no multiple of the common divisor of its coefficients. It is sought first where
/// these are long, and pivots dear; but not so long that the divisor is.
fn indivisible(all: &[Constraint], work: &mut Work) -> Go<Option<Refutation>> {
    let long = |it: &Constraint| it.a.iter().map(|it| it.1.bits()).max() >= Some(64);
    let may_be = |it: &Constraint| {
        it.eq && long(it) && it.a.iter().all(|it| (2..4096).contains(&it.1.bits()))
    };
    for (i, row) in all.iter().enumerate().filter(|it| may_be(it.1)) {
        let g = (row.a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        work.product(&row.c, &g)?;
        if g > Int::ONE && !row.c.rem_euclid(&g).is_zero() {
            let a = row.a.iter().map(|(x, k)| (*x, k.div_exact(&g))).collect();
            let (c, given) = (row.c.div_floor(&g), all.len());
            let block = |claims, k| Block {
                claims,
                clash: vec![(i, Int::from(k)), (given, g.clone())],
            };
            let claim = Constraint { c, a, eq: false };
            let blocks = vec![block(vec![(claim, 1)], -1), block(Vec::new(), 1)];
            return Ok(Some(Refutation { given, blocks }));
        }
    }
    Ok(None)
}

fn answer(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Answer> {
    if let Some(it) = indivisible(all, work)? {
        return Ok(Answer::Refuted(it));
    }
    let (whole, t) = (work.left, Tableau::new(all, vars, work)?);
    let (splits, proofs, open, root, known, best) = Default::default();
    let given = all.len();
    let mut s = Search {
        given,
        vars,
        t,
        splits,
        proofs,
        open,
        root,
        known,
        best,
    };
    if let Some(clash) = s.t.settle(work)? {
        return Ok(Answer::Refuted(
            s.closed(None, clash, work)?.expect("the whole"),
        ));
    }
    if s.fractions().next().is_none() {
        return Ok(values(&s.t.basis, vars));
    }
    s.root = s.t.basis.clone();
    let (before, mut forms) = (work.left, s.forms(work)?);
    let soon = 2 * (before - work.left) + 40 * TURN;
    if let Some(done) = s.search(&mut forms, soon, work)? {
        return Ok(Answer::Refuted(done));
    }
    let share = (whole - work.left).min(SMALLER[1] * TURN) + SMALLER[0] * TURN;
    work.within(share, |work| s.search(&mut forms, 0, work));
    Ok(values(&s.best.expect("values"), vars))
}

impl Search<'_> {
    /// Until all is refuted, or the first values are found; after that, until none can be smaller. `soon`: the work after which the
    /// bounds are looked at.
    fn search(&mut self, forms: &mut Forms, soon: u64, work: &mut Work) -> Go<Option<Refutation>> {
        let first = self.best.is_none();
        let free = forms.lattice.is.iter().filter(|it| **it == Is::Free);
        let share = 3 * TURN * (free.count() as u64).pow(2);
        let (mut here, mut tried, began) = (first.then_some(None), 0, work.left);
        // (the splits on narrow forms since they were chosen, how often they were, and when they are next rounded)
        let (mut narrowly, mut chosen, mut peel) = (0, 0, PEELED[0]);
        loop {
            if let Some(mut side) = here {
                if let Some(narrow) = &mut forms.narrow
                    && narrowly >= peel
                {
                    // (first for the whole, then for the side in hand)
                    if (chosen, peel) == (0, PEELED[0]) {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        (side, self.open) = (None, Vec::new());
                    }
                    peel = narrowly + PEELED[1];
                    if let done @ Some(_) = self.peeled(side, narrow, &forms.lattice, work)? {
                        return Ok(done);
                    }
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    here = None;
                    continue;
                }
                if let Some(narrow) = &mut forms.narrow
                    && narrowly >= (narrow.forms.len() + PATIENCE) << chosen
                {
                    (narrowly, chosen, peel) = (0, chosen + 1, PEELED[0]);
                    // (by turns for the whole, and for the side in hand)
                    if chosen % 2 == 1 {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        (side, self.open) = (None, Vec::new());
                    }
                    let (before, it) = (work.left, &forms.lattice);
                    let middle = narrow.sharpen(&mut self.t, it, work)?;
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    let share = (before - work.left) / 8;
                    self.best = work.within(share, |work| self.far(forms, middle, work));
                    if self.best.is_some() {
                        self.is_due(side);
                        return Ok(None);
                    }
                }
                let spent = began - work.left;
                let to_bounds =
                    forms.bounds.is_none() && (tried >= FIRST[0] || tried > 0 && spent > soon);
                let to_narrow =
                    forms.bounds.is_some() && (tried >= FIRST[1] || spent > share + 2 * work.long);
                match (self.form(forms, first, work)?, &forms.narrow) {
                    (None, _) => self.best = Some(self.t.basis.clone()),
                    (Some(On::Last(_)), Some(_)) if first => {
                        self.best = Some(self.far(forms, Vec::new(), work)?)
                    }
                    (Some(On::Last(_)), None) if first && to_bounds => {
                        self.is_due(side);
                        if let Some(clash) = self.bounded(forms, work)? {
                            return self.closed(None, clash, work);
                        }
                    }
                    (Some(On::Last(_)), None) if first && to_narrow => {
                        if let Some(clash) = self.anew(work)? {
                            return self.closed(None, clash, work);
                        }
                        self.open.clear();
                        self.is_due(None);
                        let bounds = forms.bounds.take().expect("they come first");
                        let it = narrow(bounds, &mut self.t, &mut forms.lattice, work)?;
                        forms.narrow = Some(it);
                    }
                    (Some(On::Rounds(fact)), _) => {
                        self.knows(fact);
                        self.is_due(side);
                    }
                    (Some(On::Narrow(j, row, holds)), _) => {
                        narrowly += 1;
                        self.split(side, row, holds.map(|it| (it, usize::MAX)));
                        self.splits.last_mut().expect("just made").on = Some(j);
                    }
                    (Some(On::Last(x)), _) => {
                        tried += 1;
                        let row = self.above(vec![(x, Int::ONE)], work)?;
                        self.split(side, row, Some((1, x)));
                    }
                }
                if first && self.best.is_some() {
                    return Ok(None);
                }
            }
            let Some((side, due)) = self.next(first && forms.narrow.is_some(), work)? else {
                return Ok(None);
            };
            here = None;
            match self.t.settle(work)? {
                Some(clash) if first => {
                    if let done @ Some(_) = self.closed(side, clash, work)? {
                        return Ok(done);
                    }
                }
                Some(_) => {}
                None if due => here = self.is_less((&self.t.basis, None), work)?.then_some(side),
                None => self.is_due(side),
            }
        }
    }

    /// The side is to be split, from the basis in hand.
    fn is_due(&mut self, side: Option<Side>) {
        let (from, past, due) = (self.t.basis.clone(), None, true);
        self.open.push(Open {
            side,
            from,
            past,
            due,
        });
    }

    /// Takes in what the bounds say in good coordinates, which may be a clash.
    fn bounded(&mut self, forms: &mut Forms, work: &mut Work) -> Go<Option<Terms>> {
        let items = std::mem::take(&mut forms.items);
        let mut bounds = bounds(&self.t, &forms.rows, items, &forms.lattice, work)?;
        let (lattice, next) = (&mut forms.lattice, self.given + 2 * self.splits.len());
        let (facts, clash) = bounds.facts(lattice, self.t.column(next), work)?;
        facts.into_iter().for_each(|it| self.knows(it));
        forms.bounds = Some(bounds);
        (clash.map(|it| self.t.completed(collected(it), work))).transpose()
    }

    /// The bounds of the narrowest form on the side are rounded, and while that leaves it one value, those of the narrowest in the slice.
    /// The side is then to be looked at again, unless it was refuted.
    fn peeled(
        &mut self,
        side: Option<Side>,
        it: &mut Narrow,
        lattice: &Lattice,
        work: &mut Work,
    ) -> Go<Option<Refutation>> {
        let (from, before) = (self.t.basis.clone(), it.held);
        // (how many forms were held when the others were chosen)
        let mut sliced = if side.is_none() { before } else { usize::MAX };
        'all: while let Some(form) = it.forms.get(it.held).cloned() {
            let (turned, mut width) = (form.iter().map(|(x, k)| (*x, -k)).collect(), Int::ZERO);
            for a in [turned, form] {
                if self.t.raise(&a, work)?.is_some() {
                    break 'all;
                }
                let (broken, above) = (self.t.is_a_fraction(&a, work)?, self.above(a, work)?);
                width = &(&width - &above.c) - &Int::ONE;
                if broken {
                    let denial = self.sides(side, above) + 1;
                    self.t.in_force.push(self.given + denial);
                    let Some(clash) = self.t.settle(work)? else {
                        break 'all;
                    };
                    let mut done = self.closed(Some(denial), clash, work)?;
                    let mut stands = done.is_none() && self.takes_up(side, from.clone(), work)?;
                    if stands && let Some(clash) = self.t.settle(work)? {
                        (done, stands) = (self.closed(side, clash, work)?, false);
                    }
                    if !stands {
                        it.held = before;
                        return Ok(done);
                    }
                }
            }
            if width.is_zero() {
                it.held += 1;
            } else if std::mem::replace(&mut sliced, it.held) != it.held {
                it.slice(&mut self.t, lattice, work)?;
            } else {
                break;
            }
        }
