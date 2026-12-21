// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion. It is typed, but a type is made only where η asks for it or a variable is bound.
//!
//! Two calls of one definition are first compared by their arguments (an attempt, whose no is never the answer); else
//! the later definition is unfolded. The last premise of a rule is taken up in a loop, and what may still decide
//! after a no waits on a stack of goals.

use crate::cube::{FIELDS, INDICES, SORTS};
use crate::globals::{DataId, DefId};
use crate::limit::Grown;
use crate::limit::{Limit, filled, limit};
use crate::machine::{FEW, Machine};
use crate::reads::{Read, Reads};
use crate::term::{Node, Tm};
use crate::value::*;
use std::cmp::Ordering;

/// Attempts on a path beneath one that failed.
const TRIES: u8 = 64;
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
const AT_ONCE: u64 = 64;
/// From so many goals on, not every unfolded pair is remembered.
const MANY: usize = 1 << 12;
/// The room for goals, and for types to make.
const MOST: usize = 1 << 26;
/// How many binders in a row are gone under at once.
const RUN: usize = 32;
/// The work from which a yes, and an attempt's no, is remembered.
const WORTH: [u64; 2] = [8, 8];
/// The work from which the sides of a yes are found again until the task ends.
const DEAR: u64 = 1 << 11;

/// A table keyed by two words. It forgets all when it is full.
pub struct Pairs {
    rows: Grown<[Val; 3]>,
    taken: usize,
    by: [u64; 2],
}

impl Default for Pairs {
    fn default() -> Pairs {
        let rows = Grown(vec![[Val::NONE; 3]; Self::FIRST]);
        let by = crate::hash::drawn();
        Pairs { rows, taken: 0, by }
    }
}

impl Pairs {
    const FIRST: usize = 1 << 8;
    const MOST: usize = 1 << 22;

    fn clear(&mut self, rows: usize) {
        self.rows.clear();
        self.rows.resize(rows, [Val::NONE; 3]);
        self.taken = 0;
    }

    #[inline]
    fn row(&self, a: Val, b: Val) -> usize {
        let h = (a.0.wrapping_mul(self.by[0])).wrapping_add(b.0.wrapping_mul(self.by[1]));
        let mut at = (crate::hash::spread(h) >> (64 - self.rows.len().ilog2())) as usize;
        while self.rows[at][0] != Val::NONE && self.rows[at][..2] != [a, b] {
            at = (at + 1) & (self.rows.len() - 1);
        }
        at
    }

    #[inline]
    pub fn get(&self, a: Val, b: Val) -> Option<Val> {
        if self.taken == 0 || cfg!(antt_plain_way) {
            return None;
        }
        let row = self.rows[self.row(a, b)];
        (row[0] != Val::NONE).then_some(row[2])
    }

    pub fn put(&mut self, a: Val, b: Val, v: Val) {
        kept(a.flags() | b.flags(), v);
        if 2 * self.taken >= self.rows.len() {
            let old = std::mem::take(&mut self.rows);
            self.clear(Self::MOST.min(2 * old.len()));
            let kept = old
                .iter()
                .filter(|r| r[0] != Val::NONE && old.len() < Self::MOST);
            kept.for_each(|r| self.write(r[0], r[1], r[2]));
        }
        self.write(a, b, v);
    }

    fn write(&mut self, a: Val, b: Val, v: Val) {
        let at = self.row(a, b);
        self.taken += usize::from(self.rows[at][0] == Val::NONE);
        self.rows[at] = [a, b, v];
    }
}

/// A set of pairs of objects, keyed by their two offsets in the heap.
struct Places {
    rows: Grown<u64>,
    taken: usize,
    by: u64,
}

impl Default for Places {
    fn default() -> Places {
        let (rows, [by]) = (Grown(vec![0; Pairs::FIRST]), crate::hash::drawn());
        Places { rows, taken: 0, by }
    }
}

impl Places {
    #[inline]
    fn row(&self, key: u64) -> usize {
        let h = crate::hash::spread(key.wrapping_mul(self.by));
        let mut at = (h >> (64 - self.rows.len().ilog2())) as usize;
        while self.rows[at] != 0 && self.rows[at] != key {
            at = (at + 1) & (self.rows.len() - 1);
        }
        at
    }

    fn put(&mut self, key: u64) {
        if 2 * self.taken >= self.rows.len() {
            let wider = Grown(filled(Pairs::MOST.min(2 * self.rows.len()), 0));
            let old = std::mem::replace(&mut self.rows, wider);
            self.taken = 0;
            let kept = old.iter().filter(|&&it| it != 0 && old.len() < Pairs::MOST);
            kept.for_each(|&it| self.write(it));
        }
        self.write(key);
    }

    fn write(&mut self, key: u64) {
        let at = self.row(key);
        self.taken += usize::from(self.rows[at] == 0);
        self.rows[at] = key;
    }
}

/// Where the type of a judgment is to be had.
#[derive(Clone, Copy)]
enum How<'h> {
    Given(Val),
    /// the domain at argument k of an application or a constant
    Arg(Val, u32),
    /// entry k of a telescope of the type, at these entries
    Entry(Ty, Tele, u32, Run<'h>),
    /// what is left of the function type after these arguments
    Cod(Ty, Run<'h>),
}

/// Which telescope, and of a constructor's fields its declaration.
type Tele = (u32, Option<DataId>);

/// A place in `State::types_to_make`.
#[derive(Clone, Copy, PartialEq)]
struct Ty(u32);

/// The two sides are types.
const SORT: Ty = Ty(u32::MAX);

#[derive(Clone, Copy)]
struct Cx {
    /// no variable in hand has this level or a greater one
    depth: u32,
    /// the flags of the dimension and cofibration variables in hand
    used: u32,
    tries: u8,
    /// the same for two recursions on constructors
    calls: u8,
    /// inside an attempt; one in which two calls that are refused are unfolded where they stand, while tries are left
    flex: bool,
    exact: bool,
    /// inside `functions`, which the comparison can do without
    apart: bool,
}

#[derive(Clone, Copy)]
struct Judgment {
    cx: Cx,
    ty: Ty,
    a: Val,
    b: Val,
    /// the type has been looked at, and η does not act yet
    looked: bool,
    /// how often the sides have been unfolded side by side, and from when on their head forms are tried again
    layers: u32,
    wait: u32,
    /// `as_functions` has not decided these sides
    asked: bool,
    /// an attempt on these sides is not made again
    resumed: bool,
    /// how often it has been made again for arguments that both roads need
    rounds: u8,
}

fn judge(cx: Cx, ty: Ty, a: Val, b: Val) -> Step {
    let (looked, layers, wait, asked, resumed, rounds) = (false, 0, 0, false, false, 0);
    Next(Judgment {
        cx,
        ty,
        a,
        b,
        looked,
        layers,
        wait,
        asked,
        resumed,
        rounds,
    })
}

enum Step {
    Done(bool),
    Next(Judgment),
}
use Step::*;

#[derive(Clone, Copy, PartialEq)]
enum Then {
    Nothing,
    /// the sides are stuck, and η may still make them equal
    Eta,
    Unfold,
    /// the same after the arguments of two fields that are equal as functions
    Layer,
}

/// A judgment that holds if the one in hand does, and what to do if that one fails.
struct Goal {
    it: Judgment,
    then: Then,
    work: u64,
    judged: u64,
}

/// How many formers a look for a type's one element goes through.
const FORMERS: u32 = 256;
const UNTYPED: Val = Val(1);
/// The work that a look at a type may take where it may turn out not to be needed.
const GLANCE: u64 = 1 << 12;
/// The work after which an attempt is given up. The unfoldings then get twice as much; if they do not answer, the
/// attempt is taken up again, under the cap.
const ATTEMPT: u64 = 1 << 18;
const CAP: u64 = 1 << 30;
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: soon if the sides are
/// closed, later if not, since these may meet above what the head forms would open.
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
/// The work that a first trial of head forms may take.
const TRIAL: u64 = 1 << 14;

#[derive(Default)]
pub struct State<'h> {
    /// the attempt of the goal on top has been given up
    gave_up: bool,
    /// in this attempt a pair was refused that was not unfolded
    soft: bool,
    /// the work before which that is not looked at again, after it was in vain
    rest: u64,
    /// this run has taken one up again; in this run `dear` dies with its goal; in this run none is
    resumed: bool,
    dies: bool,
    for_good: bool,
    /// the arguments at which it stood, and the same if the unfoldings have come to them too, and when
    stood: [Val; 2],
    joined: ([Val; 2], u64),
    /// the arguments on which the attempt may then work without end, and their goal while it does
    needed: ([Val; 2], Option<usize>),
    /// the work of looks through a whole type for one element that were in vain
    sought: u64,
    /// the same of fields compared as functions, and of the attempts on their arguments
    compared: u64,
    /// a glance may take so many times twice as much; if one was cut short, the work at which it is made again
    glances: u32,
    unseen: Option<u64>,
    /// the pair at which the last one was given up, which other attempts refuse
    dear: [Val; 2],
    /// this run has had one
    marked: bool,
    /// the pairs at which half an allowance went in vain, and the work of the other roads since
    found: Pairs,
    /// the work of moves that were cut in attempts, and of fields compared in vain; how much of it came before the last attempt
    wasted: [u64; 2],
    /// after a trial that was cut short: the work before which none begins, and the least that the next may take
    trials: (u64, u64),
    /// the outermost attempt's goal, and the work at which it is given up
    attempt: (usize, u64),
    /// the types of neutrals that wait
    pub types: Pairs,
    /// what `greatest_atom` found, and under ⊤ what `least_atom` found
    pub atoms: Pairs,
    /// what `ground` found
    pub grounds: Pairs,
    /// `ground` computes what it meets; the work from which it may again, and how much it may take
    pub grounding: bool,
    pub trees: (u64, u64),
    /// what `clauses` found, and under `*` how far `holds_under` reads a long face
    pub clauses: Pairs,
    /// of record types, whether they were seen to have one element; types that were not cheap
    units: Pairs,
    /// fields of calls that were met applied: the application's place, or ⊥ once they have been tried as functions
    met: Pairs,
    /// what `under_frames` found under many
    piles: Pairs,
    /// what `descend` came to
    landed: Pairs,
    /// equal values; 1 if the comparison read the type, and then `typed` has the second with that type; two objects that
    /// are equal without the type are in `equal` instead
    yes: Pairs,
    equal: Places,
    typed: Pairs,
    /// values that were found different; 1 if an attempt found that
    no: Pairs,
    /// stuck values that congruence does not make equal; 1 if an attempt found that
    apart: Pairs,
    types_to_make: Grown<(How<'h>, Val)>,
    goals: Grown<Goal>,
    /// the goals below this place are not at a type that is seen to have one element
    looked: usize,
    /// the goal at this place holds, or its attempt is given up, whatever is under way above it
    cut: Option<(usize, bool)>,
    judged: u64,
    /// when the sides of a yes were last kept, and what it had cost
    kept: (u64, u64),
}

impl State<'_> {
    pub fn reset(&mut self) {
        for table in [
            &mut self.types,
            &mut self.atoms,
            &mut self.grounds,
            &mut self.clauses,
            &mut self.landed,
            &mut self.piles,
            &mut self.met,
            &mut self.units,
            &mut self.yes,
            &mut self.typed,
            &mut self.no,
            &mut self.apart,
            &mut self.found,
        ] {
            if table.taken > 0 {
                table.clear(Pairs::FIRST);
                table.rows.shrink_to(FEW);
            }
        }
        if self.equal.taken > 0 {
            self.equal.rows.truncate(Pairs::FIRST);
            self.equal.rows.shrink_to(FEW);
            self.equal.rows.fill(0);
            self.equal.taken = 0;
        }
        (self.grounding, self.trees) = (false, (0, 0));
        self.types_to_make.clear();
        self.types_to_make.shrink_to(FEW);
        self.goals.clear();
        self.goals.shrink_to(FEW);
        (self.looked, self.cut, self.trials) = (0, None, (0, 0));
        (self.glances, self.unseen, self.rest) = (0, None, 0);
        (self.gave_up, self.resumed, self.dear) = (false, false, [Val::NONE; 2]);
        (self.stood, self.sought, self.wasted) = (self.dear, 0, [0; 2]);
        (self.needed, self.joined) = ((self.dear, None), (self.dear, 0));
        (self.marked, self.compared, self.kept) = (false, 0, (0, 0));
    }

    /// The goal that would have come back to that pair is answered. What attempts found may rest on its refusal.
    fn done_with_dear(&mut self) {
        if self.dies && std::mem::take(&mut self.dear) != [Val::NONE; 2] {
            self.no.clear(Pairs::FIRST);
            self.apart.clear(Pairs::FIRST);
        }
    }
}

#[inline(always)]
fn same(a: Val, b: Val) -> bool {
    a == b && (!cfg!(antt_plain_way) || a.tag() < Tag::Con)
}

/// 0, which is no key, unless both offsets have 32 bits.
fn places(a: Val, b: Val) -> u64 {
    let [a, b] = [a, b].map(|it| it.offset() as u64);
    if (a | b) >> 32 == 0 { a << 32 | b } else { 0 }
}

fn is_frame(kind: Kind) -> bool {
    kind.tag() == Tag::Flex
}

impl<'h> Machine<'h> {
    /// `a ≡ b : ty`, where every variable in hand has a level below `depth`.
    pub fn conv(&mut self, depth: usize, ty: Val, a: Val, b: Val) -> bool {
        let equal = same(a, b) || self.eq_at(Self::outermost(depth, [ty, a, b]), ty, a, b);
        self.meter.lift();
        self.conv.trials = (0, 0);
        self.conv.done_with_dear();
        (self.conv.glances, self.conv.unseen) = (0, None);
        equal
    }

    /// As types, pretypes or binder sorts.
    pub fn conv_ty(&mut self, depth: usize, a: Val, b: Val) -> bool {
        let equal = self.eq(Self::outermost(depth, [a, a, b]), SORT, a, b);
        self.meter.lift();
        self.conv.trials = (0, 0);
        self.conv.done_with_dear();
        (self.conv.glances, self.conv.unseen) = (0, None);
        equal
    }

    /// `env` is on top of the stack; the caller puts `sp` back.
    pub fn conv_tele(
        &mut self,
        depth: usize,
        mut env: Env,
        tele: &[Tm],
        a: Run<'h>,
        b: Run<'h>,
    ) -> bool {
        self.meter.words(tele.len());
        tele.iter()
            .zip(a.iter().zip(b.iter()))
            .all(|(&ty, (x, y))| {
                let ok = same(x, y) || {
                    let ty = self.later(env, ty);
                    self.conv(depth, ty, x, y)
                };
                env = self.bind(env, x);
                ok
            })
    }

    fn outermost(depth: usize, all: [Val; 3]) -> Cx {
        let used = all.iter().fold(0, |used, v| used | v.flags()) as u32;
        Cx {
            depth: depth as u32,
            used,
            tries: TRIES,
            calls: TRIES,
            flex: false,
            exact: false,
            apart: false,
        }
    }

    fn will_make(&mut self, how: How<'h>) -> Ty {
        self.conv.types_to_make.push((how, Val::NONE));
        Ty(self.conv.types_to_make.len() as u32 - 1)
    }

    /// The head form of the type.
    fn made(&mut self, ty: Ty) -> Val {
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        if known != Val::NONE {
            return known;
        }
        let v = self.folded(how);
        let v = self.force(v);
        self.conv.types_to_make[ty.0 as usize].1 = v;
        v
    }

    /// The same if it is cheap; else a type that waits.
    fn glance(&mut self, ty: Ty) -> Val {
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        if known != Val::NONE {
            return known;
        }
        let v = self.folded(how);
        let v = self.cheaply(v);
        if !v.waits() {
            self.conv.types_to_make[ty.0 as usize].1 = v;
        }
        v
    }

    /// The head form of a type, if it is cheap beside the work on the sides.
    fn cheaply(&mut self, ty: Val) -> Val {
        if !ty.waits() {
            return ty;
        }
        let work = GLANCE << self.conv.glances;
        let dear =
            self.cell(ty) == Val::NONE && self.conv.units.get(ty, ty) == Some(Val::nat(work));
        let form = (!dear).then(|| self.trial(work, |m| m.force(ty))).flatten();
        form.unwrap_or_else(|| {
            self.conv.units.put(ty, ty, Val::nat(work));
            let again = self.meter.spent().saturating_add(4 * work);
            let from = self.conv.unseen.filter(|_| dear);
            self.conv.unseen = from.or((self.conv.glances < 40).then_some(again));
            ty
        })
    }

    /// The types that were dear have their next turn, with four times as much.
    fn look_again(&mut self, mut j: Judgment) -> Step {
        self.conv.glances += 2;
        (self.conv.unseen, self.conv.looked, j.looked) = (None, 0, false);
        Next(j)
    }

    fn folded(&mut self, how: How<'h>) -> Val {
        self.meter.probe();
        let v = match how {
            How::Given(v) => v,
            How::Arg(f, k) => {
                let (ty, args) = self.function(f);
                self.along(ty, args.to(k as usize), true)
            }
            How::Entry(of, (which, owner), k, entries) => {
                let of = self.made(of);
                if let Some(d) = owner {
                    self.as_kind(of, SORTS);
                    assert!(self.aux(of) == d.0);
                }
                self.entry_type(of, which, k as usize, |_, j| entries.get(j))
            }
            How::Cod(pi, xs) => {
                let pi = self.made(pi);
                self.along(pi, xs, false)
            }
        };
        self.open(v)
    }

    fn next(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Step {
        let ty = self.will_make(how);
        judge(cx, ty, a, b)
    }

    fn eq_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> bool {
        same(a, b) || {
            let ty = self.will_make(how);
            let it = self.eq(cx, ty, a, b);
            self.conv.types_to_make.truncate(ty.0 as usize);
            it
        }
    }

    fn eq_at(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> bool {
        self.eq_by(cx, How::Given(ty), a, b)
    }

    #[inline]
    fn eq(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> bool {
        same(a, b) || self.decide(judge(cx, ty, a, b))
    }

    fn decide(&mut self, step: Step) -> bool {
        self.decide_above(self.conv.goals.len(), step)
    }

    /// The same of a step that has left goals from `base` on.
    fn decide_above(&mut self, base: usize, mut step: Step) -> bool {
        self.meter.probe();
        let (types, mark) = (self.conv.types_to_make.len(), self.sp);
        let mut first = true;
        let answer = loop {
            step = match step {
                Next(j) => self.take_up(j, std::mem::take(&mut first)),
                Done(_)
                    if self
                        .conv
                        .needed
                        .1
                        .is_some_and(|at| at >= base && at + 1 >= self.conv.goals.len()) =>
                {
                    self.conv.needed = ([Val::NONE; 2], None);
                    self.conv.attempt.1 = self.meter.spent() + ATTEMPT;
                    step
                }
                Done(_) if self.conv.cut.is_some_and(|(at, _)| at < base) => {
                    self.conv.goals.truncate(base);
                    break false;
                }
                Done(_) if let Some((at, answer)) = self.conv.cut.take() => {
                    self.conv.goals.truncate(at + 1);
                    self.conv.gave_up = !answer;
                    Done(answer)
                }
                Done(answer) if self.conv.goals.len() == base => break answer,
                Done(answer) => {
                    let goal = self.conv.goals.pop().expect("a goal");
                    self.conv.looked = self.conv.looked.min(self.conv.goals.len());
                    self.settle(goal, answer)
                }
            };
            self.sp = mark;
        };
        self.conv.types_to_make.truncate(types);
        answer
    }

    fn wait(&mut self, it: Judgment, then: Then) {
        self.hold(size_of_val(&self.conv.goals[..]) + size_of_val(&self.conv.types_to_make[..]));
        if self.conv.goals.len().max(self.conv.types_to_make.len()) >= MOST {
            limit(Limit::Rows)
        }
        let (work, judged) = (self.meter.spent(), self.conv.judged);
        self.conv.goals.push(Goal {
            it,
            then,
            work,
            judged,
        });
    }

    /// The judgment that the goal waited for is decided.
    fn settle(&mut self, goal: Goal, answer: bool) -> Step {
        let Goal {
            it: mut j, then, ..
        } = goal;
        let work = self.meter.spent() - goal.work;
        if answer {
            if j.resumed {
                self.conv.rest = 0;
            }
            // (the tables forget by counts: made again, a call would have another word; what was given up is no such work)
            let (now, (at, last)) = (self.meter.spent(), self.conv.kept);
            // (a closed call is soon computed again, and then to a numeral where this walk has left a chain)
            let lasts = |v: &Val| v.waits() && v.flags() & OPEN != 0;
            let due = now - at >= DEAR / 2 || work >= 2 * last;
            if work >= DEAR && !j.resumed && due && (lasts(&j.a) || lasts(&j.b)) {
                let before = self.rows_kept();
                self.conv.kept = (now, work);
                for v in [j.a, j.b].into_iter().filter(lasts) {
                    self.keep(v, (now - at).min(8 * DEAR));
                }
                self.charge(5 * (self.rows_kept() - before));
            }
            if work >= WORTH[0] {
                let typed = !j.a.neutral() && !j.b.neutral() && j.ty != SORT;
                let ty = if typed {
                    self.conv.types_to_make[j.ty.0 as usize].1
                } else {
                    Val::NONE
                };
                if ty != Val::NONE {
                    let typed = self.mk_tuple([j.b, ty]);
                    self.conv.typed.put(j.a, typed, Val::NONE);
                }
                self.note_yes(j.a, j.b, Val::nat((ty != Val::NONE).into()));
            }
            return Done(true);
        }
        // (or the arguments were compared only because two fields are equal as functions)
        let at_once = self.conv.judged - goal.judged <= AT_ONCE
            || then == Then::Unfold
                && (self.applied_fields(j)).is_some_and(|(_, f, g)| self.was_yes(f, g).is_some());
        match then {
            Then::Eta => {
                self.conv.apart.put(j.a, j.b, Val::nat(j.cx.flex.into()));
                self.conv.goals.push(Goal {
                    then: Then::Nothing,
                    ..goal
                });
                self.eta(j)
            }
            Then::Unfold
                if let gave_up = std::mem::take(&mut self.conv.gave_up)
                    && (gave_up
                        || self.conv.soft
                            && !j.cx.flex
                            && self.meter.spent() >= self.conv.rest)
                    && !j.resumed =>
            {
                self.other_road(goal, gave_up)
            }
            Then::Layer => {
                self.conv.gave_up = false;
                self.conv.compared += work;
                self.conv.goals.push(Goal {
                    then: Then::Nothing,
                    ..goal
                });
                self.unfold_pair(j, true)
            }
            Then::Unfold if !j.cx.flex || (at_once || j.cx.exact) && j.cx.tries > 0 => {
                self.conv.goals.push(Goal {
                    then: Then::Nothing,
                    ..goal
                });
                match !j.cx.flex && self.recurs(j.a) {
                    true => j.cx.calls = j.cx.calls.saturating_sub(1),
                    false => j.cx.tries = j.cx.tries.saturating_sub(1),
                }
                self.unfold_pair(j, true)
            }
            _ => {
                self.conv.soft |= then == Then::Unfold;
                if work >= WORTH[1] && (j.cx.flex || j.a.neutral() || j.b.neutral()) {
                    self.conv.no.put(j.a, j.b, Val::nat(j.cx.flex.into()));
                }
                Done(false)
            }
        }
    }

    #[inline(always)]
    fn was_yes(&self, a: Val, b: Val) -> Option<Val> {
        let (marks, key) = (self.marks_of(a), places(a, b));
        if marks & 1 == 1 && self.conv.equal.rows[self.conv.equal.row(key)] != 0 {
            return Some(UNTYPED);
        }
        (marks & 2 == 2).then(|| self.conv.yes.get(a, b))?
    }

    fn note_yes(&mut self, a: Val, b: Val, how: Val) {
        let key = places(a, b);
        if how == UNTYPED && key >> 32 != 0 && key as u32 != 0 && !cfg!(antt_plain_way) {
            self.mark(a, 1);
            return self.conv.equal.put(key);
        }
        self.mark(a, 2);
        self.conv.yes.put(a, b, how);
    }

    fn held_at_its_type(&mut self, j: Judgment) -> bool {
        let ty = self.made(j.ty);
        let typed = self.mk_tuple([j.b, ty]);
        self.conv.typed.get(j.a, typed).is_some()
    }

    fn recall(&mut self, j: Judgment) -> Option<bool> {
        match self.was_yes(j.a, j.b) {
            Some(UNTYPED) => Some(true),
            Some(_) if j.ty != SORT && self.held_at_its_type(j) => Some(true),
            _ => {
                let tried = self.conv.no.get(j.a, j.b)? != Val::nat(0);
                self.conv.soft |= tried && j.cx.flex;
                (j.cx.flex || !tried).then_some(false)
            }
        }
    }

    fn take_up(&mut self, mut j: Judgment, first: bool) -> Step {
        self.tick();
        self.conv.judged += 1;
        if j.a.tag() == Tag::Cell && j.b.tag() == Tag::Cell {
            let text = |m: &mut Self, v| {
                if m.kind(v) == Kind::Thunk {
                    m.uncover(v)
                } else {
                    v
                }
            };
            if same(text(self, j.a), text(self, j.b)) {
                return Done(true);
            }
        }
        (j.a, j.b) = (self.open(j.a), self.open(j.b));
        let (a, b) = (j.a, j.b);
        if same(a, b) {
            return Done(true);
        }
        if Self::is_literal(a) && Self::is_literal(b) {
            let numeral = |v: Val| v.tag() == Tag::Nat || self.kind_of(v) == Some(Kind::Big);
            assert!(numeral(a) == numeral(b) && (a.tag() == Tag::Imm) == (b.tag() == Tag::Imm));
            return Done(self.same_literal(a, b));
        }
        if let Some(known) = self.recall(j) {
            return Done(known);
        }
        if self.conv.unseen.is_some_and(|at| self.meter.spent() > at) {
            return self.look_again(j);
        }
        if j.cx.flex && ([a, b], None) == self.conv.needed {
            (self.conv.needed.1, self.conv.attempt.1) = (Some(self.conv.goals.len()), u64::MAX);
            self.wait(j, Then::Nothing);
        }
        if j.cx.flex && [a, b] == self.conv.dear {
            return Done(false);
        }
        if j.cx.flex && self.meter.spent() > self.conv.attempt.1 {
            return self.give_up(j);
        }
        if !j.cx.flex && !j.cx.apart && [a, b] == self.conv.stood {
            self.conv.joined = ([a, b], self.conv.judged);
        }
        // of a long chain of last premises some are remembered, the same ones each time
        let some = first
            || ((a.offset() ^ b.offset()) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 61 == 0;
        if a.waits() || b.waits() {
            let known = |v: Val| if v.waits() { self.cell(v) } else { v };
            if known(a) != Val::NONE && same(known(a), known(b)) {
                return Done(true);
            }
            self.wait(j, Then::Nothing);
            let alike = a.waits() && b.waits() && self.alike(a, b);
            if !alike && self.conv.goals.len() > MANY && !some {
                self.conv.goals.pop();
            }
            let may = |m: &mut Self| {
                if m.recurs(a) {
                    j.cx.calls > 0
                } else {
                    j.cx.tries > 0
                }
            };
            if alike && (j.cx.flex || may(self)) {
                let goal = self.conv.goals.last_mut().expect("a goal");
                (goal.then, goal.it.resumed) = (Then::Unfold, self.conv.for_good);
                let cx = self.begin_attempt(j.cx);
                return self.spines(cx, a, b);
            }
            return self.unfold_pair(j, alike);
        }
        if a.stuck() && b.stuck() {
            if !self.alike(a, b) {
                return self.eta(j);
            }
            self.wait(j, Then::Eta);
            return self.spines(j.cx, a, b);
        }
        if some {
            self.wait(j, Then::Nothing);
        }
        self.heads(j)
    }

    /// What a frame eliminates.
    fn below(&mut self, frame: Val) -> Val {
        self.open(self.part(frame, 0))
    }

    /// One head under the same kinds of frame. The head may be what an eliminator is about to take apart. Beneath eliminators
    /// of empty types any heads do.
    fn alike(&mut self, mut a: Val, mut b: Val) -> bool {
        while a != b {
            if !a.neutral() || !b.neutral() {
                return !a.neutral() && !b.neutral();
            }
            let like = self.one_layer(a, b);
            if !like || !is_frame(self.kind(a)) || self.take_nothing([a, b]) {
                return like;
            }
            self.tick();
            (a, b) = (self.below(a), self.below(b));
        }
        true
    }

    /// Two neutrals have the same outermost frame, or are the same head, but for their parts.
    fn one_layer(&self, a: Val, b: Val) -> bool {
        match self.kind(a) {
            kind @ (Kind::Cap | Kind::StuckHCom | Kind::HCom) => kind == self.kind(b),
            _ if self.header(a) != self.header(b) => false,
            Kind::Rigid | Kind::Call | Kind::Op => self.one_instance(a, b),
            _ => true,
        }
    }

    /// Two references to one item at the same levels, and under the same symbols, as all that is in hand is.
    fn one_instance(&self, a: Val, b: Val) -> bool {
        self.part(a, 0) == self.part(b, 0)
    }

    /// What the frames that wait stand on, and whether an eliminator or a projection is among them.
    fn under_frames(&mut self, start: Val) -> (Val, bool) {
        let (mut v, mut elim, mut walked) = (start, false, 0);
        while v.tag() == Tag::Flex {
            self.tick();
            elim |= matches!(self.kind(v), Kind::Elim | Kind::Proj);
            walked += 1;
            let known = (elim && walked > 4).then(|| self.conv.piles.get(v, v));
            v = known.flatten().unwrap_or_else(|| self.below(v));
        }
        // (a pile grows by a few frames at a time)
        let (head, mut v) = (v, start);
        for _ in 0..if walked > 32 { 8 } else { 0 } {
            self.conv.piles.put(v, v, head);
            v = self.below(v);
        }
        (head, elim)
    }

    /// Of a value that waits: the definition at its head, if it is one, and whether an eliminator or a projection waits.
    fn head_call(&mut self, v: Val) -> (Option<DefId>, bool) {
        let (v, elim) = self.under_frames(v);
        ((v.tag() == Tag::Call).then(|| DefId(self.aux(v))), elim)
    }

    /// Its frames stand on what an eliminator is about to take apart.
    fn recurs(&mut self, v: Val) -> bool {
        !self.under_frames(v).0.neutral()
    }

    /// The greater unfolds first.
    fn precedence(&mut self, d: DefId, e: DefId) -> Ordering {
        if d == e {
            return Ordering::Equal;
        }
        let [x, y] = [d, e].map(|d| self.first.binary_search(&d).is_ok());
        x.cmp(&y).then_with(|| self.rank(d).cmp(&self.rank(e)))
    }

    fn rank(&mut self, d: DefId) -> ([u64; 2], u32, DefId) {
        self.reads.note(Read::Rank, d.0);
        let (rank, outer) = self.g.rank(d);
        (rank, outer, d)
    }

    /// The task; and after a limit of steps, bytes, stack or room again: as soon as a run has taken an attempt up again, with attempts
    /// given up for good; if it found a pair dear, or half of its work went in vain in attempts, with the pair refused no
    /// longer than its goal lasts. From that run on a run has an eighth of the steps, and such a limit is not told.
    /// `last`: no larger room is to be had. With the answer, its cost.
    pub fn in_some_way<T>(
        &mut self,
        last: bool,
        mut task: impl FnMut(&mut Self) -> Result<T, Limit>,
    ) -> (Result<T, Limit>, (u64, u64)) {
        let ended = |answer: &Result<T, Limit>| match answer {
            Err(Limit::Memory) => last,
            Err(Limit::Full) => true,
            _ => matches!(answer, Err(Limit::Steps | Limit::Bytes | Limit::Stack)),
        };
        let mut said = (task(self), self.cost());
        let wasted = self.conv.wasted[0].max(self.conv.compared) > self.meter.spent() / 2;
        let mut due = [self.conv.marked || wasted, self.conv.resumed];
        let (early, mut earlier) = (due[1], None);
        for for_good in [early, !early] {
            if due[usize::from(for_good)] && ended(&said.0) {
                let whole = early && for_good;
                let rest = if whole { 0 } else { self.meter.narrow() };
                earlier.get_or_insert_with(Reads::new).add(&self.reads);
                self.reset();
                (self.conv.dies, self.conv.for_good) = (!for_good, for_good);
                let answer = task(self);
                self.meter.widen(rest);
                due[1] |= self.conv.resumed;
                if whole || !ended(&answer) {
                    said = (answer, self.cost());
                }
            }
        }
        (self.conv.dies, self.conv.for_good) = (false, false);
        // (that a later run is made rests on what the earlier ones have read)
        if let Some(earlier) = &earlier {
            self.reads.add(earlier);
        }
        said
    }

    fn give_up(&mut self, j: Judgment) -> Step {
        let first = self.conv.goals.get(self.conv.attempt.0 + 1);
        let it = first.map_or(j, |goal| goal.it);
        self.conv.stood = [it.a, it.b];
        self.conv.cut = Some((self.conv.attempt.0, false));
        Done(false)
    }

    /// The goal's attempt has spent its allowance, or has failed for a reason that more unfolding might remove.
    /// Not in line, as `decide_above` recurses.
    #[inline(never)]
    fn other_road(&mut self, goal: Goal, gave_up: bool) -> Step {
        self.meter.probe();
        let (mut j, goals, stood) = (goal.it, self.conv.goals.len(), self.conv.stood);
        match self.recurs(j.a) {
            true => j.cx.calls = j.cx.calls.saturating_sub(1),
            false => j.cx.tries = j.cx.tries.saturating_sub(1),
        }
        let (began, [a, b]) = (self.conv.judged, self.conv.dear);
        let net = |m: &Self| m.meter.spent().saturating_sub(m.conv.wasted[0]);
        let from = net(self);
        let answer = self.aside(2 * ATTEMPT, |m| {
            let step = m.unfold_pair(j, true);
            m.decide_above(goals, step)
        });
        if let Some(work) = self.conv.found.get(a, b).and_then(Val::as_nat) {
            let more = net(self).saturating_sub(from);
            self.conv.found.put(a, b, Val::nat(work + more));
        }
        let then = if answer.is_some() {
            Then::Nothing
        } else {
            Then::Unfold
        };
        let came = self.conv.joined.0 == stood && (self.conv.joined.1 > began || !self.conv.dies);
        let joined = gave_up && came && j.rounds < TRIES;
        let it = Judgment {
            resumed: !joined,
            rounds: j.rounds + u8::from(joined),
            ..goal.it
        };
        self.conv.goals.push(Goal { it, then, ..goal });
        self.conv.done_with_dear();
        if answer.is_some() || self.conv.cut.is_some() {
            return Done(answer == Some(true));
        }
        let mut until = self.meter.spent() + ATTEMPT;
        self.conv.needed = (if joined { stood } else { [Val::NONE; 2] }, None);
        if !self.conv.dies {
            self.conv.joined.0 = [Val::NONE; 2];
        }
        if gave_up && !joined {
            until = u64::MAX;
        } else if !gave_up {
            self.conv.rest = until + 32 * ATTEMPT;
        }
        self.conv.resumed |= gave_up;
        if gave_up && (!joined || self.conv.dies) {
            self.meter.cap(CAP);
        }
        self.conv.attempt = (goals, until);
        self.conv.dear = [Val::NONE; 2];
        self.conv.no.clear(Pairs::FIRST);
        self.conv.apart.clear(Pairs::FIRST);
        let (flex, exact, tries) = (true, !gave_up, TRIES);
        self.spines(
            Cx {
                flex,
