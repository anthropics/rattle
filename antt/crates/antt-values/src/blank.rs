// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blanks: stuck heads with the environment at which they stand, and levels that are not known yet.

use crate::conv::On;
use crate::eval::Mode;
use crate::globals::DefId;
use crate::hash::Map;
use crate::hash::Set;
use crate::level::{FIRST_BLANK, GONE};
use crate::limit::A_STEP;
use crate::machine::{Exact, FEW, Machine};
use crate::native::{arity, made_of, takes};
use crate::place::{At, Given, Texts};
use crate::read::Ren;
use crate::scope::{Cx, Scope};
use crate::term::{BlankId, Level, Levels, Node, Tm};
use crate::value::*;
use crate::view::View;
use std::rc::Rc;

/// A blank for want of which a comparison went on, with the counts of work at which that began and ended.
pub type Lacked = (BlankId, u64, u64);

/// How many of those are kept. One of under 16 steps is not.
const MOST_LACKED: usize = 1 << 16;

/// A solution that takes so many steps to write is noted.
pub const LARGE_SOLUTION: u64 = 400;

pub struct Blank {
    /// where it was made; what it may not mention is dead there
    pub cx: Cx,
    /// the same with nothing dead
    pub(crate) born: Cx,
    /// `Machine::age`
    age: u32,
    pub ty: Val,
    /// it stands in for a value whose check waits: no reading that solves goes past it
    pub guard: bool,
    /// words of the elaborator's own
    pub origin: u32,
    pub waiting: u32,
    /// its value in its own context, as it was made
    pub(crate) head: Val,
    value: Val,
    pub(crate) texts: Texts,
    /// what it costs to write that (share.rs), and the move up to which this holds
    pub(crate) cost: (u64, u32),
    /// it was made by a trial that failed
    pub(crate) void: bool,
    /// it only names the value of a let
    pub(crate) of_a_let: bool,
    /// that let's entry, by which it is written where the let is not given
    pub(crate) entry: Val,
    /// it is among those that have hidden a type
    hides: bool,
    /// the levels of its context that it may not read, ascending
    dead: Vec<u32>,
    /// the move that last pruned it; 0: none
    pub(crate) pruned: u32,
    /// it stands in a solution
    named: bool,
    /// for each kind of walk that is inside its solution, how deep; else 0
    entered: [u32; 5],
    /// those whose supports rest on it
    users: Vec<BlankId>,
    /// something that takes it apart was stuck on it
    pub(crate) taken_apart: bool,
    /// it was made as a name for its value
    pub(crate) a_name: bool,
    /// its term is being read, so that nothing in that is written by it
    pub(crate) busy: bool,
    /// its place among what is lacking, if it stands there
    lacked: u32,
}

impl Blank {
    pub(crate) fn solved(&self) -> Val {
        self.value
    }

    /// A place may give what it does not read.
    fn is_narrow(&self) -> bool {
        self.pruned != 0 || !self.dead.is_empty()
    }

    /// Its value where it was made.
    pub fn own_value(&self) -> Val {
        self.head
    }

    pub fn dead(&self) -> &[u32] {
        &self.dead
    }
}

/// An age that nothing open in a value or text exceeds, now or when more is solved; what was open in it, if that is little.
type Aged = (u32, Option<[Option<Opening>; 2]>);

type Parts = (Vec<Result<Val, Tm>>, (Levels, Option<Level>));

/// What has happened to a blank or a level blank.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum News {
    Solved(BlankId),
    Pruned(BlankId),
    Level(u32),
}

#[derive(Default)]
pub struct Blanks {
    rows: Vec<Blank>,
    levels: Vec<Level>,
    /// of each level blank, as of a blank
    ages: Vec<u32>,
    /// a solution hands its blank's age on
    hands_on: bool,
    aged: Map<u64, Aged>,
    /// of solved blanks, blanks through which they name all that is open in them, if those are few
    behind: Map<BlankId, Option<Vec<BlankId>>>,
    listed: Vec<BlankId>,
    /// blanks, and level blanks, below these ages may not be solved
    frozen: [u32; 2],
    open: [u32; 2],
    /// how often one has been solved or pruned
    pub(crate) moves: u32,
    /// how often `names_open` has met an open blank
    met_open: u64,
    news: Vec<News>,
    /// those that have hidden a type
    hide: Vec<BlankId>,
    /// what a stuck value came to, or the number of the move up to which it stayed
    resolved: Exact<1>,
    /// where a long run of `peek` has ended
    pub(crate) ended: Exact<1>,
    /// of long spines, the head; of stuck operations, the blank for which they wait and the move up to which they did
    heads: Exact<1>,
    blocked: Exact<1>,
    /// values that hold an open blank (with the move up to which they did), or none
    scanned: Exact<1>,
    pub(crate) sorts: Exact<2>,
    /// the levels that solutions name
    pub(crate) supports: Map<(BlankId, bool), Rc<[u32]>>,
    pub(crate) lacking: Exact<2>,
    /// the levels that a blank may read, and for which one of its places gives nothing
    pub(crate) short: Set<(BlankId, u32)>,
    /// in the order of their solving; how many of them have been walked, and the values and texts met; the guards among these
    pub(crate) solved: Vec<BlankId>,
    walked: usize,
    /// how many have been solved that were taken apart
    pub(crate) taken: u32,
    /// the solutions that walks are inside, and the least depth of one that was met again
    ring: (Vec<(usize, BlankId)>, u32),
    named: Exact<2>,
    stamp: u32,
    guards: Vec<BlankId>,
    /// an `@` or an `out_s` was put on what had no type yet, so that a solution may let its face fire
    pub(crate) hidden: bool,
    lacked: Vec<Lacked>,
    /// solutions that took long to write, with the steps
    large: Vec<(BlankId, u64)>,
}

impl Blanks {
    pub(crate) fn value_of(&self, id: BlankId) -> Val {
        self.rows[id.0 as usize].value
    }

    pub(crate) fn words(&self) -> usize {
        let tables = self.resolved.words() + self.scanned.words() + self.named.words();
        let tables = tables + self.ended.words();
        tables + self.sorts.words() + self.rows.len() * size_of::<Blank>() / 8
    }

    pub(crate) fn holds_much(&self) -> bool {
        self.rows.len() > 16 * FEW
    }

    pub(crate) fn reset(&mut self) {
        self.rows.clear();
        self.levels.clear();
        self.news.clear();
        self.hide.clear();
        self.lacked.clear();
        self.large.clear();
        self.resolved.clear();
        self.ended.clear();
        self.heads.clear();
        self.blocked.clear();
        self.scanned.clear();
        self.sorts.clear();
        self.supports.clear();
        self.supports.shrink_to(FEW);
        self.lacking.clear();
        self.short.clear();
        self.solved.clear();
        self.guards.clear();
        self.named.clear();
        self.rows.shrink_to(FEW);
        self.levels.shrink_to(FEW);
        self.news.shrink_to(FEW);
        self.solved.shrink_to(FEW);
        self.guards.shrink_to(FEW);
        (self.walked, self.hidden, self.taken) = (0, false, 0);
        self.ring.1 = u32::MAX;
        self.ring.0.clear();
        (self.frozen, self.open, self.moves) = ([0; 2], [0; 2], 0);
        self.ages.clear();
        self.hands_on = false;
        self.aged.clear();
        self.behind.clear();
        self.behind.shrink_to(FEW);
        self.listed.clear();
        self.aged.shrink_to(FEW);
    }
}

const UNKNOWN: Level = Level(0);

/// What is open in a value.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Open {
    Nothing,
    Levels,
    Terms,
}

/// An open blank, or an open level blank by its number as a parameter.
pub type Opening = Result<BlankId, u32>;

/// What `freeze` hands to `thaw`.
#[derive(Clone, Copy)]
pub struct Frozen([u32; 2]);

/// In the place of the blank that `names_open` looks for: all that are named are listed.
const LISTS: BlankId = BlankId(u32::MAX);
const FEW_OPEN: usize = 8;

impl<'h> Machine<'h> {
    /// A blank of this type, and its value in the context. Numbers are not used again within a task.
    pub fn new_blank(&mut self, cx: Cx, ty: Val, origin: u32) -> (BlankId, Val) {
        let ty = self.kept_for(cx, ty, Val::NONE, None);
        let (id, mut cx) = (BlankId(self.blanks.rows.len() as u32), cx);
        cx.env.lv = Self::for_blank(cx.env.lv);
        let dead = self.dead_in(cx);
        self.blanks.rows.push(Blank {
            cx,
            born: cx,
            age: id.0 + self.blanks.levels.len() as u32,
            ty,
            guard: false,
            origin,
            waiting: u32::MAX,
            head: Val::NONE,
            value: Val::NONE,
            texts: Texts::default(),
            cost: (0, 0),
            void: false,
            of_a_let: false,
            entry: Val::NONE,
            hides: false,
            dead,
            pruned: 0,
            named: false,
            entered: [0; 5],
            users: Vec::new(),
            taken_apart: false,
            a_name: false,
            busy: false,
            lacked: 0,
        });
        self.blanks.open[0] += 1;
        self.meter.charge(8);
        let head = self.blank(id, cx.env);
        self.row_mut(id).head = head;
        (id, head)
    }

    #[inline]
    pub fn row(&self, id: BlankId) -> &Blank {
        &self.blanks.rows[id.0 as usize]
    }

    #[inline]
    pub fn row_mut(&mut self, id: BlankId) -> &mut Blank {
        &mut self.blanks.rows[id.0 as usize]
    }

    /// How many blanks and level blanks have been made.
    pub fn blanks_made(&self) -> [u32; 2] {
        [self.blanks.rows.len(), self.blanks.levels.len()].map(|n| n as u32)
    }

    /// How many of each are not solved.
    pub fn open_blanks(&self) -> [u32; 2] {
        self.blanks.open
    }

    /// How often one has been solved or pruned: what was found of an open value holds until this changes.
    #[inline]
    pub fn moves(&self) -> u32 {
        self.blanks.moves
    }

    /// What `news` will give.
    pub fn news_so_far(&self) -> &[News] {
        &self.blanks.news
    }

    /// What has happened since the last call.
    pub fn news(&mut self, into: &mut Vec<News>) {
        into.append(&mut self.blanks.news);
    }

    /// The entries of a place from a level on. A let is no part of it.
    pub fn placed(&self, id: BlankId, list: Val, from: u32) -> Vec<(u32, Val)> {
        let cx = self.row(id).cx;
        if self.count(cx.lets) <= from {
            return Vec::from_iter((from..).zip(self.entries_from(list, from)));
        }
        let entry = |l: u32| (l, self.last(self.cut(list, l + 1), l + 1));
        Vec::from_iter(self.bound_from(cx, from).into_iter().map(entry))
    }

    /// Its value at an environment with as many entries as its context has, or had.
    pub fn blank(&mut self, id: BlankId, at: Scope) -> Val {
        let (mut list, lv) = (at.list, Self::for_blank(at.lv));
        if self.row(id).is_narrow() && list != self.row(id).cx.env.list {
            list = self.cut(list, self.row(id).cx.depth);
            let dead = self.row(id).dead.clone();
            list = self.deaden(list, &dead);
        }
        let row = self.row(id);
        let (own, ty) = (row.cx.env == Scope { list, lv }, row.ty);
        if own && let Some(value) = self.solution(id) {
            return value;
        }
        let v = self.make(Kind::Blank, Tag::Ne, id.0, META | SYM, [list, lv.word()]);
        if own {
            self.set_cell(v, ty);
        }
        v
    }

    /// Of a blank's value: the environment at which it stands.
    #[inline]
    #[track_caller]
    pub fn place_of(&self, v: Val) -> Scope {
        self.assert_kind_in_tests(v, |it| it == Kind::Blank);
        Scope {
            list: self.part(v, 0),
            lv: Lenv::of(self.part(v, 1)),
        }
    }

    /// A blank's node, met in a frame.
    pub(crate) fn blank_in(&mut self, env: Env, id: BlankId, t: Tm) -> Val {
        let at = self.place_in(env, t);
        self.blank(id, at)
    }

    /// Its solution, in its own context.
    #[inline]
    pub fn solution(&self, id: BlankId) -> Option<Val> {
        self.row(id).value.some().filter(|&v| v != Val::DEAD)
    }

    /// It has neither been solved nor given up.
    #[inline]
    pub fn is_wanted(&self, id: BlankId) -> bool {
        self.row(id).value == Val::NONE
    }

    fn moved_on(&mut self, news: News) {
        if let News::Solved(id) | News::Pruned(id) = news {
            self.supports_go(id);
        }
        self.blanks.moves += 1;
        self.blanks.news.push(news);
    }

    fn place_among_the_lacking(&self, id: BlankId) -> Option<usize> {
        let k = self.row(id).lacked as usize;
        (self.conv.lacking.get(k)?.0 == id).then_some(k)
    }

    /// Notes that a comparison has unfolded two calls, or waits, for want of this blank, from the work `since` on.
    pub(crate) fn lacks(&mut self, on: On, since: u64) {
        let On::Blank(id) = on else { return };
        match self.place_among_the_lacking(id) {
            Some(k) => self.conv.lacking[k].1 = since.min(self.conv.lacking[k].1),
            None if self.is_wanted(id) => {
                self.row_mut(id).lacked = self.conv.lacking.len() as u32;
                self.conv.lacking.push((id, since, u64::MAX));
            }
            None => {}
        }
    }

    /// The comparison that began with so many lacking has ended.
    pub(crate) fn lacks_no_more(&mut self, from: usize) {
        let (now, all) = (self.meter.spent(), &mut self.blanks.lacked);
        let ended = self.conv.lacking.drain(from..);
        let room = MOST_LACKED.saturating_sub(all.len());
        let some = ended.map(|(b, since, until)| (b, since / A_STEP, until.min(now) / A_STEP));
        all.extend(some.filter(|it| it.1 + 16 <= it.2).take(room));
    }

    /// Notes a solution that took long to write: `since` is the count of steps when the writing began.
    pub fn was_written(&mut self, id: BlankId, since: u64) {
        let steps = self.meter.steps().saturating_sub(since);
        if steps >= LARGE_SOLUTION {
            self.blanks.large.push((id, steps));
        }
    }

    pub fn large_solutions(&self) -> &[(BlankId, u64)] {
        &self.blanks.large
    }

    /// For how long comparisons went on without a blank, in steps.
    pub fn lacked(&self) -> &[Lacked] {
        &self.blanks.lacked
    }

    /// `value` is of the blank's own context, and `term` a text of it, if that is in hand.
    pub fn solve(&mut self, id: BlankId, value: Val, term: Option<At>) {
        assert!(!self.is_frozen(id) && self.row(id).value == Val::NONE);
        let term = term.map(|it| self.give_text(id, it));
        let value = self.kept_for(self.row(id).cx, value, self.row(id).ty, term);
        let text = (self.kind_of(value) == Some(Kind::Clo)).then(|| self.text_in(value));
        // (a large function keeps its type, so that what applies it may be written by its blank)
        let value = match text.is_some_and(|t| self.is_large(t)) {
            true => Val(self.typed(value, self.row(id).ty).0 | META),
            false => value,
        };
        self.row_mut(id).value = value;
        if let Some(k) = self.place_among_the_lacking(id) {
            self.conv.lacking[k].2 = self.meter.spent();
        }
        self.blanks.taken += u32::from(self.row(id).taken_apart);
        if let (Some(t), cx, ty) = (term, self.row(id).cx, self.row(id).ty) {
            self.audit(
                "a solution",
                cx.depth,
                ty,
                |m| [m.later_in(cx.env, t), value],
                &[t],
            );
        }
        self.audit_scope(id, value);
        self.let_is_solved(self.row(id).head, value);
        self.names(id, value);
        self.moved_on(News::Solved(id));
        self.hands_on_its_age(id, value);
    }

    /// The blanks that are open in its solution become as old as it is, so that what freezes it freezes them.
    pub(crate) fn hands_on_its_age(&mut self, id: BlankId, v: Val) {
        if !self.blanks.hands_on {
            return;
        }
        self.no_younger_than(Ok(v), self.row(id).age);
    }

    fn no_younger_than(&mut self, it: Result<Val, Tm>, age: u32) -> Aged {
        self.meter.probe();
        let (open, key) = match it {
            Ok(v) => (v.meta(), v.0),
            Err(t) => (self.terms.hole(t), u64::from(t.0) << 1 | 1),
        };
        let still = |it: &Opening| match *it {
            Ok(id) => self.is_wanted(id),
            Err(p) => self.level_is_open(p),
        };
        let (mut own, mut more, mut most) = (Vec::new(), Vec::new(), 0);
        match self.blanks.aged.get(&key) {
            _ if !open || self.blanks.open == [0; 2] => return (0, Some([None; 2])),
            Some(&known) if known.0 <= age => return known,
            Some((_, Some(few))) if few.iter().flatten().all(still) => {
                own.extend(few.iter().flatten())
            }
            _ => {
                self.blanks.aged.insert(key, (age, None));
                self.deeper();
                let levels;
                (more, levels) = self.open_parts(it, false, &mut own);
                self.open_levels_of(levels, &mut own);
            }
        }
        for &it in &own {
            self.is_as_old_as(it, age);
            most = most.max(self.age(it));
        }
        let mut many = false;
        for it in more {
            let (its, few) = self.no_younger_than(it, age);
            (most, many) = (most.max(its), many || few.is_none());
            own.extend(few.into_iter().flatten().flatten());
        }
        own.sort_unstable();
        own.dedup();
        let few = (!many && own.len() < 3).then(|| [0, 1].map(|k| own.get(k).copied()));
        self.blanks.aged.insert(key, (most, few));
        (most, few)
    }

    /// What is kept for a context: the value, or that of its text if it holds a variable that is not the context's. `term`:
    /// that text, if it is in hand.
    pub fn kept_for(&mut self, cx: Cx, v: Val, ty: Val, term: Option<Tm>) -> Val {
        if v.flags() & (OPEN | ATOMS) == 0 || !self.strays(cx, v) {
            return v;
        }
        // (if it has none, no later reading gets past that variable)
        let t = term.or_else(|| self.read_at(&Ren::own(cx), v, ty, cx.depth).ok());
        t.map_or(v, |t| self.later_in(cx.env, t))
    }

    /// From now on the blank reads nothing at these levels, which its type does not mention.
    pub fn prune(&mut self, id: BlankId, levels: &[u32]) {
        assert!(!self.is_frozen(id) && self.row(id).value == Val::NONE);
        let mut dead = [&self.row(id).dead, levels].concat();
        dead.sort_unstable();
        dead.dedup();
        let cx = self.restate(self.row(id).cx, &dead);
        self.pruned(id, cx, dead);
    }

    /// The same of all levels from this one on.
    pub fn prune_from(&mut self, id: BlankId, level: u32) {
        assert!(self.is_wanted(id) && !self.is_frozen(id) && !self.row(id).guard);
        let cx = self.outer(self.row(id).cx, level);
        let (cx, mut dead) = (
            self.outer(cx, cx.bound),
            std::mem::take(&mut self.row_mut(id).dead),
        );
        dead.retain(|&l| l < cx.depth);
        self.pruned(id, cx, dead);
    }

    fn pruned(&mut self, id: BlankId, cx: Cx, dead: Vec<u32>) {
        let (row, moves) = (&mut self.blanks.rows[id.0 as usize], self.blanks.moves);
        row.pruned = moves + 1;
        (row.cx, row.dead, row.texts) = (cx, dead, Texts::default());
        self.moved_on(News::Pruned(id));
    }

    /// The open blanks that a term names, through those that are solved.
    pub fn open_blanks_of(&mut self, t: Tm, into: &mut Vec<BlankId>) {
        let (mut seen, mut found) = (Set::default(), Vec::new());
        self.what_is_open(
            Err(t),
            (Open::Terms, false),
            &mut |it| seen.insert(it),
            &mut found,
        );
        into.extend(found.into_iter().flatten());
    }

    /// No blank or level blank that has been made so far may be solved until `thaw`.
    pub fn freeze(&mut self) -> Frozen {
        let [blanks, levels] = self.blanks_made();
        self.freeze_below([blanks + levels; 2])
    }

    /// For a task that freezes below an earlier age than the present one.
    pub fn hand_ages_on(&mut self) {
        self.blanks.hands_on = true;
    }

    /// Blanks, and level blanks, below these ages are frozen, in place of what is now.
    pub fn freeze_below(&mut self, ages: [u32; 2]) -> Frozen {
        Frozen(std::mem::replace(&mut self.blanks.frozen, ages))
    }

    /// How many blanks and level blanks had been made before it, or before the first of which it is a part.
    #[inline]
    pub fn age(&self, it: Opening) -> u32 {
        match it {
            Ok(b) => self.row(b).age,
            Err(p) => self.blanks.ages[(p - FIRST_BLANK) as usize],
        }
    }

    /// Makes `new` as old as that, if it is younger.
    pub fn is_as_old_as(&mut self, new: Opening, age: u32) {
        let its = match new {
            Ok(b) => &mut self.row_mut(b).age,
            Err(p) => &mut self.blanks.ages[(p - FIRST_BLANK) as usize],
        };
        *its = age.min(*its);
    }

    pub fn thaw(&mut self, before: Frozen) {
        self.blanks.frozen = before.0;
    }

    pub fn frozen_below(&self) -> [u32; 2] {
        self.blanks.frozen
    }

    #[inline]
    pub fn is_frozen(&self, id: BlankId) -> bool {
        self.row(id).age < self.blanks.frozen[0] || self.row(id).value == Val::DEAD
    }

    pub fn level_is_frozen(&self, p: u32) -> bool {
        self.age(Err(p)) < self.blanks.frozen[1]
    }

    /// The blanks from these numbers on were made by a trial that failed: they no longer count as open.
    pub fn give_up(&mut self, from: [u32; 2]) {
        let rows = &mut self.blanks.rows[from[0] as usize..];
        // (what names a let's value may stand in the text of an older one, which was read meanwhile)
        rows.iter_mut().for_each(|r| r.void = !r.of_a_let);
        let open = rows.iter_mut().filter(|r| r.value == Val::NONE);
        self.blanks.open[0] -= open.map(|r| r.value = Val::DEAD).count() as u32;
        let levels = self.blanks.levels[from[1] as usize..].iter();
        let open = levels.filter(|&&l| l == UNKNOWN).count();
        let gone = self.level_param(GONE);
        let levels = self.blanks.levels[from[1] as usize..].iter_mut();
        levels.filter(|l| **l == UNKNOWN).for_each(|l| *l = gone);
        self.blanks.open[1] -= open as u32;
        self.blanks.moves += 1;
    }

    pub fn is_given_up(&self, id: BlankId) -> bool {
        self.row(id).void || self.row(id).value == Val::DEAD
    }

    /// Gives up one blank: an open one, or one that `take_up_blank` gave a value.
    pub fn give_up_blank(&mut self, id: BlankId) {
        assert!(self.row(id).age >= self.blanks.frozen[0]);
        let was = std::mem::replace(&mut self.row_mut(id).value, Val::DEAD);
        self.blanks.open[0] -= u32::from(was == Val::NONE);
        self.blanks.moves += 1;
        if was != Val::NONE {
            self.blanks.ended.clear();
        }
    }

    /// Takes back a blank that was given up: open again, or with this value. No move is counted.
    /// Returns the blank's own value.
    pub fn take_up_blank(&mut self, id: BlankId, value: Val) -> Val {
        self.blanks.open[0] += u32::from(value == Val::NONE);
        let row = self.row_mut(id);
        assert!(row.value == Val::DEAD);
        (row.value, row.void) = (value, value != Val::NONE);
        row.head
    }

    /// `least`: its bound.
    pub fn give_up_level(&mut self, p: u32, least: Level) {
        assert!(!self.level_is_frozen(p));
        let gone = self.level_param(GONE);
        self.blanks.levels[(p - FIRST_BLANK) as usize] = self.level_max(least, gone);
        self.blanks.open[1] -= 1;
        self.blanks.moves += 1;
    }

    fn solution_at(&mut self, id: BlankId, at: Scope) -> Val {
        let row = self.row(id);
        let fixed = row.value.flags() & !SYM == 0 && row.cx.env.lv == at.lv;
        if fixed || row.cx.env == at {
            return row.value;
        }
        let t = self.bare(id);
        self.at_place(id, t, at)
    }

    /// Notes the blank on which this type is stuck: the type of something cannot be told without it.
    pub(crate) fn hides_a_type(&mut self, ty: Val) {
        if let Some(id) = self.blocker(ty)
            && !std::mem::replace(&mut self.row_mut(id).hides, true)
        {
            self.blanks.hide.push(id);
        }
    }

    /// The blanks that were noted so and are still open; the others are dropped.
    pub(crate) fn hide_types(&mut self) -> Vec<BlankId> {
        let mut all = std::mem::take(&mut self.blanks.hide);
        all.retain(|&id| self.is_wanted(id));
        self.blanks.hide.clone_from(&all);
        all
    }

    /// The type of a blank's value.
    pub fn blank_type(&mut self, v: Val) -> Val {
        self.blank_type_at(BlankId(self.aux(v)), self.place_of(v))
    }

    /// The type of a blank, solved or not, at an environment.
    pub fn blank_type_at(&mut self, id: BlankId, at: Scope) -> Val {
        let (row, lv) = (self.row(id), Self::for_blank(at.lv));
        if row.cx.env == (Scope { lv, ..at }) || row.ty.flags() == 0 {
            return row.ty;
        }
        let t = self.bare_type(id);
        self.at_place(id, t, at)
    }

    #[inline(always)]
    pub(crate) fn peek_blank(&mut self, v: Val) -> Val {
        if v.stale() && self.kind(v) == Kind::Blank {
            self.peek(v)
        } else {
            v
        }
    }

    /// What a stuck value has come to, now that blanks have been solved; itself if it is stuck still.
    pub(crate) fn resolved(&mut self, v: Val) -> Val {
        self.meter.probe();
        let head = self.stuck_head(v);
        let hidden = self.blanks.hidden && head != v;
        match self.kind(head) {
            Kind::Var | Kind::Rigid if hidden => {}
            Kind::Var => return v,
            Kind::Blank => {
                let row = self.row(BlankId(self.aux(head)));
                // (one that was given up may still be shown; taking it up is no move, so nothing is noted of what waits on it)
                let unsolved = row.value == Val::NONE || row.value == Val::DEAD;
                if unsolved && !row.is_narrow() || row.value == Val::DEAD && head != v {
                    return v;
                }
                if head == v && row.cx.env == self.place_of(v) {
                    return if unsolved { v } else { row.value };
                }
            }
            Kind::Rigid if self.def_row(DefId(self.aux(head))).op == 0 => return v,
            _ => {}
        }
        if head != v && !hidden && self.resolved(head) == head {
            return v;
        }
        let since = match self.view(v) {
            View::Blank(id, _) if self.solution(id).is_none() => self.row(id).pruned,
            _ => self.blanks.moves,
        };
        let still = Val::imm(Imm::None, since + 2);
        match Val(self.blanks.resolved.get([v.0 & !META])) {
            known if known == still => return v,
            known if matches!(known.as_imm(), Some((Imm::None, n)) if n != 1) => {}
            known => return known,
        }
        self.meter.probe();
        self.meter.walk(1);
        let (p, mark) = (self.parts(v), self.sp);
        let new = match self.kind(v) {
            Kind::Blank => {
                let (id, at) = (BlankId(self.aux(v)), self.place_of(v));
                match self.row(id).value {
                    Val::NONE | Val::DEAD => self.blank(id, at),
                    _ => self.solution_at(id, at),
                }
            }
            Kind::StuckCoe => self.compute_coe(v),
            Kind::StuckHCom => self.compute_hcom(v),
            Kind::StuckTCoe => self.compute_tcoe(p.get(0), p.get(1), p.get(2), p.from(4), p.get(3)),
            Kind::Rigid if p.len() == 1 + arity(self.def_row(DefId(self.aux(v))).op) => {
                let next = self.operate(v, Mode::Folded);
                self.finish(next, Mode::Folded)
            }
            Kind::Rigid | Kind::Unmet => v,
            kind => match self.resolved(p.get(0)) {
                on if on == p.get(0) && !matches!(kind, Kind::ExtApp | Kind::OutS) => v,
                on => self.replay(v, on),
            },
        };
        self.sp = mark;
        let kept = if new == v { still } else { new };
        self.blanks.resolved.put([v.0 & !META], kept.0);
        new
    }

    /// What the frames of a stuck value stand on.
    #[inline]
    pub fn stuck_head(&mut self, mut v: Val) -> Val {
        for _ in 0..4 {
            match v.tag() == Tag::Ne && self.kind(v).tag() == Tag::Flex {
                true => v = self.part(v, 0),
                false => return v,
            }
        }
        self.far_head(v)
    }

    #[cold]
    fn far_head(&mut self, v: Val) -> Val {
        let (mut head, mut known) = (v, 0);
        while known == 0 && head.tag() == Tag::Ne && self.kind(head).tag() == Tag::Flex {
            self.meter.walk(1);
            known = self.blanks.heads.get([head.0]);
            head = if known == 0 { self.part(head, 0) } else { head };
        }
        let (end, mut frame) = (head, v);
        let head = if known == 0 { head } else { Val(known) };
        while frame != end {
            self.blanks.heads.put([frame.0], head.0);
            frame = self.part(frame, 0);
        }
        head
    }

    /// The open blank whose solution a stuck value waits for.
    #[inline]
    pub fn blocker(&mut self, v: Val) -> Option<BlankId> {
        if !v.stale() {
            return None;
        }
        self.meter.probe();
        if self.blanks.hidden
            && let Some(on) = self.hides_a_face(v)
        {
            return Some(on);
        }
        let v = self.stuck_head(v);
        match self.kind(v) {
            Kind::Blank => return Some(BlankId(self.aux(v))),
            Kind::Rigid if self.def_row(DefId(self.aux(v))).op == 0 => return None,
            _ if !v.stale() => return None,
            _ => {}
        }
        let now = u64::from(self.blanks.moves + 1) << 32;
        let known = self.blanks.blocked.get([v.0]);
        if known == 1 || known >> 32 << 32 == now {
            return (known != 1).then_some(BlankId(known as u32));
        }
