



































                        atoms: Vec::new(),
                        number: zero,
                    (n + k).saturating_sub(of)
                    // (two levels that are written out differ as any two terms do)
                    // (what is to equal a blank with a bound gets the join)
                    let (at, origin) = self.level_origin(p);
                    let (one, other) = (self.show_level(a), self.show_level(b));
                    let bound = self.m.level(rest.least(), rest.atoms.clone());
                    let by = self.at_least(by, false);
                    let by = self.m.level(by.number.unwrap_or(0), by.atoms);
                    let by = self.m.level(rest.least(), rest.atoms);
                    let copy = self.levels.of_a_copy.iter().find(|it| it.0 == p).copied();
                    let new = rest.atoms[rest.atoms.len() - 1].0;
                    let new = self.level_blank(at, origin);
                    let old = self.bound(p).unwrap_or_default();
                    let why = open.then(|| Box::new(Solvers::Levels { one, other }));
                    rest.atoms.extend(old.atoms);
                    rest.atoms.extend(self.sum(new).atoms);
                    rest.number = rest.number.max(old.number);
                    return Compared::Differs(why);
                    return Compared::Waits;
                    self.bound_level(new, bound);
                    self.inherit_age(On::Level(new), On::Level(p));
                    self.levels.left_out.push(own);
                    self.levels.of_a_copy.extend(copy.map(|it| (new, it.1)));
                    self.m.solve_level(p, by);
                    self.m.solve_level(p, by);
                    self.park_levels(a, b, &on);
                    side.drop_under(&bound, k);
                    Step::Raise(p, rest)
                    Sum {
                    x.0,
                    },
                && !done.contains(x)
                && !self.m.terms.fits_in(least, l)
                && !self.m.terms.has_blank(l)
                && done.iter().filter(|it| it.0 == x.0).count() <= most
                && free(self, x)
                (x.1, !under_y.covers(&under_x), y.0) < (y.1, !under_x.covers(&under_y), x.0)
                ),
                .bound(x.0)
                .filter(|it| b.less(x.1).as_ref() == Some(it))
                // (what is read later may say it outright)
                0
                _ if itself || open && b.single().is_none() => Step::Waits,
                all = self.m.level_max(all, raised);
                bounds.extend(self.written_over(p));
                if let Some(bound) = self.bound(p).filter(|it| it.open().next().is_none()) {
                if self.is_left_out(p) {
                let (at_least, needed) = (self.show_level(least), self.show_level(l));
                let (bound, moved) = (self.m.solved_level(bound), |n: u64| {
                let [under_x, under_y] = [x, y].map(|it| self.bound(it.0).unwrap_or_default());
                let low = TypeMismatch::WrittenLevelAboveWhatIsNeeded { at_least, needed };
                let n = moved(self.m.terms.level_constant(bound));
                let pairs = self.m.terms.level_pairs(bound).map(|(q, j)| (q, moved(j)));
                let raised = self.m.level(n, pairs.collect());
                None => Step::Fails,
                None => Step::Waits,
                None if open => Step::Waits,
                return Compared::Held;
                return Err(LevelTooLarge::InferredBeyondTheBound { least, most }.at(at));
                return Err(low.at(at));
                return Step::Solve(x.0, bound);
                self.levels.of_a_copy.push((p, self.ambient(cx).copied));
                self.levels.written.len()
                Some(rest) => Step::Solve(p, rest),
                Some(rest) if itself && !open && (late || self.bound(p).is_some()) => {
                Some(x) => Step::Solve(
                Step::Fails => {
                Step::Holds => return Compared::Held,
                Step::Raise(p, mut rest) => {
                Step::Solve(p, by) => {
                Step::Waits => {
                }
                }
                }
                }
                }
                }
                }
                });
            && y.is_none_or(|y| {
            (&[x], _) if free(self, x) => beside_rigid(&a, x, &b),
            (self.m.meter).walk(1 + (read + (done.len() + most) / 16) as u64);
            (several, Some(c)) => match several.iter().find(|&&x| x.1 == c && free(self, x)) {
            .any(|&(least, k)| terms.level_scope(least) > 0 || terms.level_constant(least) > k)
            .clone()
            .filter(|it| it.0 == UNMADE)
            .filter(|x| new(x, &done))
            .fold(side.number.unwrap_or(0), |n, x| n.max(x.1)),
            .for_each(|it| it.0 = new);
            .iter_mut()
            .max()
            // (a part of a blank belongs where the blank does)
            [x] if self.number.is_none() => Some(x),
            _ => (self.levels.of_a_copy.iter()).all(|&(q, its)| q != p || around(its)),
            _ => None,
            _ => Step::Waits,
            all.extend(least.zip(atom.map(|it| it.1.into())));
            Argument { .. } | StatedByCon { .. } | Written
            atoms: self.atoms.iter().map(|x| (x.0, x.1 - n)).collect(),
            b.atoms.retain(|x| x.0 != p);
            done.push((p, k));
            for (bound, of) in bounds {
            for (p, k) in Vec::from_iter(side.open()) {
            here.is_none() || std::iter::successors(here, out).any(|it| it == its)
            if !self.sketch && self.sum(own).open().next().is_some() {
            if a == b {
            if least > most {
            if let Some(bound) = self
            if let Some(least) = least.map(|it| self.m.solved_level(it))
            if written {
            kept.extend(a.open().chain(b.open()).map(|x| x.0));
            kept.retain(|&p| p != SOUGHT && !self.m.level_is_frozen(p) && !self.is_in_its_copy(p));
            let (least, most) = (self.m.terms.level_constant(l), MAX_WRITTEN);
            let (open, late) = (b.open().next().is_some(), self.stage() > Stage::Walk);
            let (x, y) = (self.sum(a), self.sum(b));
            let atom = self.m.terms.atom(l).filter(|it| it.0 == p);
            let bounds = self.levels.bounds.iter().filter(|it| it.0 == p);
            let here = self.compared_in().map(|cx| self.ambient(cx).copied);
            let itself = b.atoms.contains(&(p, n));
            let l = self.m.solved_level(l);
            let l = self.m.solved_level(l);
            let mut bounds = Vec::from_iter(bounds.map(|it| (it.1, 0)));
            let on = Vec::from_iter(x.open().chain(y.open()).map(|x| On::Level(x.0)));
            let out = |&it: &u32| Some(self.levels.copies[it.checked_sub(1)? as usize]);
            let own = self.m.level_param(p);
            let read = if written {
            LevelOrigin::UniverseOf(b) => around(self.ambient(self.origin(BlankId(b.0)).cx).copied),
            match self.step(x, y) {
            number: self.number.map(|c| c - n),
            open |= !on.is_empty();
            p == SOUGHT || p >= FIRST_BLANK && !el.m.level_is_frozen(p) && !kept.contains(&p)
            return inside;
            return match b.less(n) {
            return None;
            return Step::Fails;
            return Step::Holds;
            return Step::Waits;
            self.level_origin(p).1,
            self.levels.left_out.push(l);
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut a, &mut b);
            x.0 >= FIRST_BLANK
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
            } else {
            })
            },
            };
            };
        (!low).then(|| Sum {
        (0..left_out).all(|k| self.sum(self.levels.left_out[k]).offset(p).is_none())
        (bound.is_none() && self.levels.copies.is_empty()).then_some([old, new.0].map(On::Level))
        (self.atoms).retain(|x| bound.offset(x.0).is_none_or(|j| j + k < x.1));
        (self.atoms).retain(|x| other.offset(x.0).is_none_or(|j| j <= x.1));
        (self.atoms.iter()).fold(self.number.unwrap_or(0), |n, x| n.max(x.1))
        (self.m).level(self.m.terms.level_constant(l), pairs.collect())
        (self.written_over(p).iter())
        )
        // (a blank rises once for each bound at most, unless the bounds go round)
        // (the universe of a type is in no term)
        // a blank whose bound is known is the whole join
        [self.written.len(), self.bounds.len(), of_a_copy, left_out]
        all
        all
        all.extend(blanks.into_iter().map(each));
        at.ok().map(|at| self.atoms[at].1)
        before != (self.number, self.atoms.len())
        beside
        for &x in &open {
        for (l, least, _) in self.levels.written.clone() {
        for (l, least, at) in all {
        for p in FIRST_BLANK + since..FIRST_BLANK + self.mark().levels {
        for side in [&mut a, &mut b] {
        if !self.levels.copies.is_empty() && self.m.terms.has_blank(l) && !self.sketch {
        if !self.levels.copies.is_empty() {
        if a == b {
        if a.open().next().is_none() {
        if b.open().next().is_some() {
        if empty(&a) || empty(&b) || a.open().chain(b.open()).next().is_none() {
        if inside || self.is_left_out(p) {
        if let (Some(x), y) = (atom(self, &b), atom(self, &a))
        if let Some((p, n)) = atom(self, &a) {
        left == Sum::default()
        left.drop_under(self, 0);
        let (mut all, mut done) = (self.m.solved_level(l), Vec::new());
        let (mut x, y, new) = (self.sum(a), self.sum(b), SOUGHT);
        let (of_a_copy, left_out) = (self.of_a_copy.len(), self.left_out.len());
        let (open, zero) = (Vec::from_iter(a.open()), Some(0));
        let around = |its: u32| {
        let at = self.atoms.binary_search_by_key(&p, |x| x.0);
        let atom = |el: &Self, s: &Sum| s.single().filter(|&x| free(el, x));
        let atoms = Vec::from_iter(self.m.terms.level_pairs(l));
        let before = (self.number, self.atoms.len());
        let blanks = FIRST_BLANK + mark.levels..FIRST_BLANK + self.mark().levels;
        let blanks = Vec::from_iter(blanks.filter(|&p| written(p)));
        let bound = self.bound(old).or(self.bound(new.0));
        let bound = self.levels.bounds.iter().find(|it| it.0 == p)?.1;
        let by = self.at_least(by, false);
        let by = self.m.level(by.number.unwrap_or(0), by.atoms);
        let copy = self.levels.copies.len() as u32;
        let each = |p| (self.m.level_param(p), None, self.level_origin(p).0);
        let empty = |s: &Sum| s.number.is_none() && s.atoms.is_empty();
        let free = |el: &Self, (p, _): (u32, u64)| {
        let inside = match self.level_origin(p).1 {
        let l = self.m.solved_level(l);
        let l = self.with_bounds(own);
        let left_out = self.levels.left_out.len();
        let low = self.number.is_some_and(|c| c < n) || self.atoms.iter().any(|x| x.1 < n);
        let most = self.levels.bounds.len();
        let mut all = self.levels.written.clone();
        let mut all = Vec::new();
        let mut kept = Vec::new();
        let mut left = other.clone();
        let mut open = false;
        let n = self.m.terms.level_constant(l);
        let new = (self.sum(own).single()).filter(|it| it.0 >= FIRST_BLANK && it.1 == 0)?;
        let new = |x: &(u32, u64), done: &[(u32, u64)]| {
        let News::Level(old) = news else { return None };
        let number = (atoms.is_empty() || atoms.iter().all(|x| x.1 < n)).then_some(n);
        let own = self.m.level_param(old);
        let own = self.m.level_param(p);
        let pairs = self.m.terms.level_pairs(l).filter(|it| it.0 < FIRST_BLANK);
        let step = self.step(x, y);
        let Step::Solve(SOUGHT, by) = step else {
        let terms = self.m.terms;
        let written = |p| !matches!(self.level_origin(p).1, UniverseOf(_) | OfAForm(_));
        loop {
        match (&open[..], b.number.filter(|_| b.atoms.is_empty())) {
        match self.atoms[..] {
        matches!(
        Ok(())
        return Step::Fails;
        return Step::Waits;
        rigid.least(),
        self.at_least(l, true)
        self.atoms.iter().copied().filter(|x| x.0 >= FIRST_BLANK)
        self.bounds.truncate(bounds);
        self.left_out.truncate(left_out);
        self.levels.bounds.extend(bound.map(|l| (new, l)));
        self.levels.bounds.pop_if(|it| it.0 == new);
        self.levels.bounds.push((p, bound));
        self.levels.copies.push(self.ambient(cx).copied);
        self.levels.written.push((l, least, at));
        self.m.meter.walk(left_out as u64);
        self.number = self.number.filter(|&n| n > bound.least() + k);
        self.number = self.number.filter(|&n| n >= other.least());
        self.of_a_copy.truncate(of_a_copy);
        self.with_ambient(cx, |it| it.copied = copy)
        self.written.truncate(written);
        Some(bound.map_or(by, |l| self.m.level_max(l, by)))
        Some(self.sum(bound))
        Sum { number, atoms }
        use LevelOrigin::{Argument, StatedByCon, Written};
        use LevelOrigin::{OfAForm, UniverseOf};
        while a.drop_below(&b) | b.drop_below(&a) {}
        while let Some((p, k)) = (self.m.terms.level_pairs(all))
        x.atoms
        x.atoms.sort_unstable();
        {
        {
        || least > top
        || top < k
        || wanted.iter().any(|x| x.1 < k)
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
        };
        };
        };
        };
        };
    );
    /// `a ≡ b`: solves what is forced, and parks the equation if it must wait. It guards no term.
    /// `written`: the least of a written level counts as a bound of its blank.
    /// a blank that stands only in its join with this bound
    /// A level that is left out was found to be `l`, with no blank made for it.
    /// A universe stays in its copy only if a level that is left out has been solved by it.
    /// a written level with a blank in it, what it must be at least, and its place
    /// Drops what lies strictly below the other side at every valuation.
    /// For each written level that is the blank `p` at an offset: its least, and the offset.
    /// From now on only what is compared in the copy around decides the levels that its text has left out since so many were made,
    /// If the level was solved by another open level, with no bound and outside copies: the two.
    /// Its value where all parameters are 0.
    /// Less `n`, if each summand is so much at least.
    /// of each copy of a case, the one around it; the blanks that a copy has left open
    /// since later text could give each copy another.
    /// The blank `p` stands only in its join with this bound.
    /// The blank stands for a level that is written as a join with something known.
    /// the join of this with a new blank
    /// The least that the blank can be, as far as that names no blank.
    /// The level is held to the kernel's bound, and to `least`, when it is known; `least` solves nothing.
    /// The level with the bounds of its blanks written out, for a reader who does not know them.
    /// The text beneath is one copy of a case.
    /// What `a ≡ b` forces for the unknown that `a` names as the parameter `UNMADE`, joined with its bound.
    /// What a horizon asks of the levels that are known.
    /// what stands for levels that are left out, from the first copy on
    /// Without what `bound + k` covers.
    atoms: Vec<(u32, u64)>,
    bounds: Vec<(u32, Level)>,
    copies: Vec<u32>,
    Fails,
    fn at_least(&mut self, l: Level, written: bool) -> Level {
    fn bound(&mut self, p: u32) -> Option<Sum> {
    fn covers(&self, other: &Sum) -> bool {
    fn drop_below(&mut self, other: &Sum) -> bool {
    fn drop_under(&mut self, bound: &Sum, k: u64) {
    fn is_in_its_copy(&mut self, p: u32) -> bool {
    fn is_left_out(&self, p: u32) -> bool {
    fn least(&self) -> u64 {
    fn less(&self, n: u64) -> Option<Sum> {
    fn offset(&self, p: u32) -> Option<u64> {
    fn open(&self) -> impl Iterator<Item = (u32, u64)> {
    fn single(&self) -> Option<(u32, u64)> {
    fn step(&mut self, mut a: Sum, mut b: Sum) -> Step {
    fn sum(&mut self, l: Level) -> Sum {
    fn written_over(&mut self, p: u32) -> Vec<(Level, u64)> {
    Holds,
    if beside.clone().any(|x| rigid.offset(x.0) != Some(x.1))
    if beside.clone().any(|x| x.1 >= k) || least == top && theirs < top - k {
    left_out: Vec<Level>,
    let (top, least) = (
    let atoms = Vec::from_iter(wanted.iter().map(|x| (x.0, x.1 - k)));
    let beside = side.atoms.iter().filter(|x| x.0 != blank);
    let number = Some(top - k);
    let own = |x: &(u32, u64)| side.offset(x.0) == Some(x.1);
    let theirs = atoms.iter().fold(0, |n, x| n.max(x.1));
    let wanted = Vec::from_iter(rigid.atoms.iter().filter(|x| !own(x)));
    number: Option<u64>,
    of_a_copy: Vec<(u32, u32)>,
    pub fn back_to(&mut self, [written, bounds, of_a_copy, left_out]: [usize; 4]) {
    pub fn bound_level(&mut self, p: u32, bound: Level) {
    pub fn forced_level(&mut self, a: Level, bound: Option<Level>, b: Level) -> Option<Level> {
    pub fn hold_written_level(&mut self, l: Level, least: Option<Level>, at: Place) {
    pub fn is_written_above(&mut self, p: u32) -> bool {
    pub fn least_level(&mut self, p: u32) -> Level {
    pub fn left_out_as(&mut self, l: Level) {
    pub fn levels_equal(&mut self, a: Level, b: Level) -> Compared {
    pub fn levels_hold(&mut self, mark: Mark) -> Res {
    pub fn mark(&self) -> [usize; 4] {
    pub fn one_copy(&mut self, cx: Cx) -> Cx {
    pub fn only_renames(&mut self, news: News) -> Option<[On; 2]> {
    pub fn stay_in_their_copy(&mut self, cx: Cx, since: u32) {
    pub fn with_bounds(&mut self, l: Level) -> Level {
    Raise(u32, Sum),
    Solve(u32, Sum),
    Step::Solve(blank, Sum { number, atoms })
    Waits,
    written: Vec<(Level, Option<Level>, Place)>,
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
#[derive(Clone, PartialEq, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Equations between levels (s5 §5.5).
/// `side ≡ rigid`, where `blank + k` is the one open summand of `side`, beside others.
/// A blank that is not made, and would be the youngest.
/// A parameter that no declaration has.
/// The summands of a level, whose parameters ascend. The number is one only if it lies above every offset.
const SOUGHT: u32 = u32::MAX;
enum Step {
fn beside_rigid(side: &Sum, (blank, k): (u32, u64), rigid: &Sum) -> Step {
impl El<'_, '_> {
impl State {
impl Sum {
pub const UNMADE: u32 = FIRST_BLANK - 1;
pub struct State {
struct Sum {
use antt_tree::finding::parts::Solvers;
use antt_tree::finding::{LevelOrigin, LevelTooLarge, TypeMismatch};
use antt_tree::Place;
use antt_values::{BlankId, FIRST_BLANK, Level, MAX_WRITTEN, News};
use crate::unify::Compared;
use crate::wait::{Mark, On, Stage};
use crate::{Cx, El, Res};
}
}
}
}
}
}
}
