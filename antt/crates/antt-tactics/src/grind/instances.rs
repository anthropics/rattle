// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where and when lemmas are taken, and how often.
//!
//! A key is tried on a term again only if the term is *fresh*: it came into sight, or a class under it grew, since the key's
//! last round.

use super::facts::From;
use super::keys::{Fit, Key, Lemma};
use super::matching::{Lets, Symbol, Top, WAYS, Way};
use super::proof::{Of, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::trail::kept;
use super::trail::{Flag, Lists, Number, Once, Row, Stack, Table, undone};
use super::{Search, Try};
use crate::omega::kit::K;
use antt_values::{Map, Name, Set, Val};
use std::rc::Rc;

/// The most instances on the way to one case: at first, with the late keys, and at terms that were there before the first instance.
const INSTANCES: [u64; 3] = [300, 400, 1_500];
/// The last of these counts is for a case with fewer terms in sight than this.
const FEW_TERMS: u64 = 12_000;
/// The most instances of the laws of large records far from the goal.
const FAR: u64 = 60;
/// A lemma may have so many instances, however many functions are still to come into use.
const SHARE: u32 = 6;
/// So few do not crowd one another out.
const FEW_LEMMAS: u32 = 4;
/// A chain of so many instances waits once half of the first count is used.
const LONG: u8 = 3;
/// The most fits of one key in a round.
const FITS: usize = 200;
/// Fits that took more steps to find are not left for a later round.
const A_CHEAP_ROUND: u64 = 20_000;

/// In the place of a call that has not been fitted yet.
const NO_TERM: N = N(u32::MAX);

/// A lemma, and the roots of the terms at which it was taken, with marks behind them (`met`, `take`).
type Taken = (u32, Rc<[Option<N>]>);

/// The most arguments to which two equal functions are applied.
const POINTS: usize = 8;

undone! {
    pub struct Instances {
        /// the terms in sight by their tops, and how far the lists of equal.rs have been gone through
        by_top: Lists<Top, N>,
        seen: Number,
        joined: Number,
        round: Number,
        /// for each term, the round in which it was last fresh, and that in which it was last new (`key_is_flat`)
        fresh: Row<u32>,
        /// the same for any term with this top
        latest: Table<(Top, bool), u32>,
        moved: Number,
        /// for each term, the part of the goal to which it came near, plus one
        near: Row<u32>,
        neared: Number,
        /// how far the terms in sight have been joined with their writings
        written: Number,
        wide: Number,
        spelled: Once<(N, u64)>,
        /// how many definitions the keys call
        called: Number,
        paired: Once<(N, N)>,
        /// pairs of numbers whose equation was put to the arithmetic, each with the count of facts
        pub asked: Once<(N, N, usize)>,
        /// by lemma, key and the part of the goal to which the terms were near: its last round
        last: Table<(u32, u32, Option<St>), u32>,
        /// each as it was first noted, and under which root
        taken: Stack<Taken>,
        taken_at: Lists<N, u32>,
        /// the same by the present roots
        known: Once<Taken>,
        count: Number,
        /// how many terms had been read before the first instance
        before: Number,
        /// up to which stage keys are in use, less 1
        pub stage: Number,
        /// the keys of stage 6 are in use ahead of their stage
        pub others: Flag,
        /// the third count is in use
        more: Number,
        used_up: Flag,
        regrouped: Number,
        /// how many instances each lemma has; while functions are still to come into use, it leaves some for them
        of_each: Row<u32>,
        put_off: Flag,
        /// instances at the end of long chains were left for later
        long_wait: Flag,
        /// the laws of large records are taken far from the goal too
        far: Flag,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// `called_in_keys` for the lemmas that were in use, told by their count and the last of them
    called: ((usize, Option<u32>), Rc<Set<u32>>),
    /// Lemmas that were run forward, or taken by a key which asks for a value or repeats a number: in the late stages under way, and
    /// in one that closed its case. The other cases take the latter by such keys at once.
    pub by_a_value: Vec<u32>,
    pub served: Set<u32>,
    /// for each part of the goal, its terms
    near: Map<St, Rc<[N]>>,
    /// how many instances the laws of large records have had far from the goal
    far: u64,
    /// the round in hand may take instances at the goal's own terms alone
    at_the_goal: bool,
    /// the sides of the goal, if the round in hand is near it
    sides: Vec<N>,
    peels: Map<N, bool>,
    flat: Map<(N, usize), bool>,
    /// the tops that stand in keys, below their calls
    inner: Set<Top>,
    /// how tall the tallest key is
    tallest: u32,
    /// the lemmas of which an instance was taken
    taken: Set<u32>,
    /// those that a dead end has taken by a key that was cut short, which the cases to come have from their start
    short: Set<u32>,
}

/// A key that goes by a known value fits only once the value is known, and does not wait for its stage.
/// `others`: the other calls of a lemma's end are keys ahead of their stage.
fn has_its_turn(key: &Key, (stage, others): (u8, bool)) -> bool {
    key.stage <= stage || key.stage == 3 && !key.is.is_empty() || key.stage == 6 && others
}

/// The key is made of a listed lemma's premises, from which the lemma is run forward.
fn runs_forward(lemma: &Lemma, key: &Key) -> bool {
    let plain = !key.by_values && key.known_equal.is_none() && key.settled.is_empty();
    lemma.listed && key.stage == 5 && plain
}

impl Search<'_, '_, '_> {
    /// A round near the goal, then at all terms in sight; then lemmas are read at instances, and one more function at hand comes into
    /// use. Whether that brought anything.
    pub fn take_lemmas(&mut self, goal: Goal) -> Try<bool> {
        self.probe();
        Ok(self.witnesses.by_name.0 && self.all_implications()?
            || self.a_round(goal, true)?
            || self.a_round(goal, false)?
            || self.has_to_follow()
            || self.at_instances()?
            || self.one_more_function()?
            || std::mem::take(&mut self.instances.put_off.0) && self.take_lemmas(goal)?)
    }

    /// The keys of stage 2.
    pub fn late_keys(&mut self, goal: Goal) -> Try<bool> {
        self.keys_up_to(2, goal)
    }

    /// From here on the keys up to this stage are in use. Whether that brought anything.
    pub fn keys_up_to(&mut self, stage: u8, goal: Goal) -> Try<bool> {
        if self.instances.stage.0 + 1 >= u64::from(stage) {
            return Ok(false);
        }
        self.instances.stage.0 = u64::from(stage) - 1;
        // (from stage 3 on keys fit more terms, from stage 6 on a power fits a numeral, and long chains wait no longer)
        if stage == 3 || stage == 6 || std::mem::take(&mut self.instances.long_wait.0) {
            self.mark_all_fresh();
        }
        Ok(stage == 3 && self.has_last_keys() || self.take_lemmas(goal)? || self.has_to_follow())
    }

    /// From here on the other calls of a lemma's end are keys too. Whether that brought anything.
    pub fn other_calls(&mut self, goal: Goal) -> Try<bool> {
        self.instances.others.0 = true;
        if !(self.lemmas.all.iter().flat_map(|it| &it.keys)).any(|it| it.stage == 6) {
            return Ok(false);
        }
        self.mark_all_fresh();
        Ok(self.take_lemmas(goal)? || self.has_to_follow())
    }

    /// The key's stage has come, or the lemma has served by such a key.
    pub fn may_bring_terms(&self, lemma: &Lemma, key: &Key) -> bool {
        u64::from(key.stage) <= self.instances.stage.0 + 1
            || self.of_instances.served.contains(&lemma.number)
    }

    /// Keys of stage 3 are in use, so a premise that was tried in vain is tried once more.
    pub fn has_last_keys(&self) -> bool {
        let mut keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        self.instances.stage.0 >= 2 && keys.any(|it| it.stage == 3)
    }

    /// From here on the laws of large records are taken far from the goal, and counted anew.
    pub fn far_laws_anew(&mut self) {
        (self.instances.far.0, self.of_instances.far) = (true, 0);
    }

    /// Takes the laws of large records far from the goal too.
    pub fn far_laws(&mut self, goal: Goal) -> Try<bool> {
        let some = self.lemmas.all.iter().any(|it| it.large);
        Ok(some
            && !std::mem::replace(&mut self.instances.far.0, true)
            && self.a_round(goal, false)?)
    }

    /// If the instances are used up: more of them, at the terms that were there before the first.
    pub fn more_instances(&mut self, goal: Goal) -> Try<bool> {
        let used_up = self.instances.used_up.0 && self.instances.more.0 == 0;
        if !used_up || self.tries > 0 || self.equal.seen.len() as u64 >= self.most(FEW_TERMS) {
            return Ok(false);
        }
        self.instances.more.0 = 1;
        self.mark_all_fresh();
        self.take_lemmas(goal)
    }

    /// Has each key tried on each term once more.
    pub fn mark_all_fresh(&mut self) {
        self.instances.round.0 += 1;
        for k in 0..self.instances.seen.at() {
            let n = self.equal.seen[k];
            self.is_fresh(n, self.instances.round.0 as u32, true);
        }
        self.toil(self.instances.seen.0 / 4);
    }

    /// Whether an instance of the lemma was taken, in any case or try.
    pub fn was_taken(&self, lemma: u32) -> bool {
        self.of_instances.taken.contains(&lemma)
    }

    /// The terms in sight that have this top, in the order in which they came.
    pub fn in_sight_at(&mut self, top: Top) -> &[N] {
        self.keep_up();
        self.instances.by_top.get(&top)
    }

    fn filed_at(&mut self, n: N) -> Top {
        match self.head(n) {
            Head::Num(_) => Top(Symbol::Numeral, 0),
            _ => self.top(n),
        }
    }

    /// Marks the term as fresh; with `new`, also for keys on which no equation bears.
    fn is_fresh(&mut self, n: N, round: u32, new: bool) {
        for flat in [false, true].into_iter().take(1 + usize::from(new)) {
            let at = 2 * n.0 + u32::from(flat);
            if self.instances.fresh.get(at) != round {
                self.instances.fresh.set(at, round);
                let top = (self.filed_at(n), flat);
                if self.instances.latest.get(&top) != Some(&round) {
                    self.instances.latest.insert(top, round);
                }
            }
        }
    }

    /// Under `Means::wide`, joins each term in sight with the calls that have computed to it, of definitions that keys call.
    /// Whether one was.
    fn join_writings(&mut self) -> bool {
        if !self.how.means.wide {
            return false;
        }
        let called = self.called_in_keys();
        let names = called.len() as u64;
        if std::mem::replace(&mut self.instances.called.0, names) != names {
            self.instances.written.0 = 0;
        }
        let new = self.instances.written.at()..self.equal.seen.len();
        self.instances.written.0 = new.end as u64;
        let mut todo = Vec::from_iter(self.equal.seen[new].iter().rev().copied());
        let (round, mut any) = (self.instances.round.0 as u32 + 1, false);
        while let Some(n) = todo.pop() {
            self.toil(1);
            if !self.instances.spelled.insert((n, names)) {
                continue;
            }
            for it in self.writings_by(n, Some(&called)) {
                if !(self.is_added(it) || self.node(it).holes) && self.is_in_scope(self.shown(it)) {
                    self.add(it);
                    let (top, same) = (self.top(it), self.converts(n, it));
                    self.join(same);
                    self.instances.by_top.push(top, it);
                    self.is_fresh(it, round, true);
                    todo.extend(self.spine(it).1);
                    any = true;
                }
            }
            if !self.is_seen(n) {
                todo.extend(self.kids(n));
            }
        }
        any
    }

    /// The definitions whose calls stand in the keys in use as they are written.
    fn called_in_keys(&mut self) -> Rc<Set<u32>> {
        let (lemmas, had) = (self.lemmas.all.len(), &self.of_instances.called);
        let last = self.lemmas.all.last().map(|it| it.number);
        if had.0 == (lemmas, last) {
            return had.1.clone();
        }
        let keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        let mut todo = Vec::from_iter(keys.flat_map(|it| it.calls.clone()));
        let (mut met, mut called) = (Set::default(), Set::default());
        while let Some(p) = todo.pop() {
            if !(self.node(p).holes && met.insert(p)) {
                continue;
            }
            todo.extend(self.kids(p));
            for it in self.writings(p) {
                let (f, args) = self.spine(it);
                if let Head::Const(d, _) = self.head(f) {
                    called.insert(d.0);
                }
                todo.extend(args);
            }
        }
        self.of_instances.called = ((lemmas, last), Rc::new(called));
        self.of_instances.called.1.clone()
    }

    /// Whether a call in a key has the function's head and more arguments.
    fn begins_a_key(&mut self, f: N) -> bool {
        let (Top(head, args), all) = (self.top(f), self.lemmas.all.so_far());
        let mut calls = all.iter().flat_map(|it| &it.keys).flat_map(|it| &it.calls);
        calls.any(|&it| matches!(self.top(it), Top(its, more) if its == head && more > args))
    }

    /// Under `Means::widest`, a λ and an equal function, which is a λ too or begins a key, give a function at hand that equates them at
    /// all their arguments. Whether a fact was added.
    pub fn pointwise(&mut self) -> Try<bool> {
        let (before, is) = (self.facts.all.len(), |s: &Self, n| {
            matches!(s.head(n), Head::Code(Code::Lam, _))
        });
        let mut met = Set::default();
        for k in 0..self.equal.joined.len() {
            let a = self.equal.joined[k].0;
            let Some(f) = self.form(a).filter(|&f| is(self, f) && met.insert(f)) else {
                continue;
            };
            for g in self.class(a) {
                let serves = f != g && (is(self, g) || self.begins_a_key(g));
                self.met.wants.widest |= serves;
                if !(serves && self.how.means.widest && self.instances.paired.insert((f, g))) {
                    continue;
                }
                let (mut ty, mut path) = (self.type_of(f), self.explain(f, g));
                let (cx, under, mut both) = (self.cx, self.a_place(), [f, g]);
                let (mut vars, mut doms) = (Vec::new(), Vec::new());
                while let Some((dom, pi)) = ty.some().and_then(|ty| self.tc.term_pi(ty))
                    && vars.len() < POINTS
                {
                    doms.push(quoted(self.tc.m, self.cx, dom, Val::NONE));
                    let (x, v) = self.bind(under, Name(0), dom);
                    let (cod, arg) = (self.tc.m.pi_cod(pi, v), self.read(v, dom));
                    let at = both.map(|it| self.tc.m.app(self.shown(it), v));
                    let applied = self.node_of(Head::App, &[both[0], arg], [at[0]; 2], cod);
                    both = at.map(|it| self.read(it, cod));
                    let step = Pf::Along(applied, [(0, path)].into(), both[1]);
                    let step = self.pf(step, Of::Path(applied, both[1]));
                    (ty, path) = (cod, self.as_path(step, both[0], both[1]));
                    vars.push(x);
                }
                let says = self.equation(both[0], both[1]);
                let end = quoted(self.tc.m, self.cx, self.ty(says), Val::NONE);
                self.cx = cx;
                let (Some(doms), Some(end)) = (
                    doms.into_iter().collect::<Option<Vec<_>>>(),
                    end.filter(|_| !vars.is_empty()),
                ) else {
                    continue;
                };
                let all = self.tc.m.out().pis(&doms, end);
                let all = self.tc.m.eval_in(cx.env, all);
                let (says, by) = (
                    self.stated(all),
                    self.lam(under, &vars, path, Of::Type(all)),
                );
                self.know(says, by, From::Case)?;
            }
        }
        self.toil(self.equal.joined.len() as u64);
        Ok(self.facts.all.len() > before)
    }

    /// Whether a key and a term in sight both came from calls of one definition.
    pub fn may_fit_wider(&mut self) -> bool {
        let names = |s: &mut Self, n| {
            let calls = s.terms.calls.get(&n).cloned().unwrap_or_default();
            let all = s.on_the_way(&calls).into_iter().map(|it| s.tc.m.aux(it));
            // (a sealed definition is the term's own head)
            let own = |&d: &u32| matches!(s.head(s.spine(n).0), Head::Const(it, _) if it.0 == d);
            Vec::from_iter(all.filter(|d| !own(d)))
        };
        let mut called = Map::default();
        for lemma in self.lemmas.all.so_far() {
            let calls = Vec::from_iter(lemma.keys.iter().flat_map(|it| it.calls.clone()));
            for p in self.over_holes(&calls) {
                if self.node(p).holes {
                    let top = self.top(p);
                    for it in names(self, p) {
                        called.entry(it).or_insert(top);
                    }
                }
            }
        }
        self.toil(self.equal.seen.len() as u64 / 4);
        let mut some = false;
        for n in (self.equal.seen.so_far().into_iter()).filter(|_| !called.is_empty()) {
            let (top, waits) = (
                self.top(n),
                self.node(n).of_the_text && self.node(n).val.stuck(),
            );
            for its in names(self, n).iter().filter_map(|it| called.get(it)) {
                some = true;
                self.met.a_call_fired |= waits && *its != top;
            }
        }
        some
    }

    /// Files the new terms in sight, and marks as fresh what stands over classes that grew.
    fn keep_up(&mut self) {
        let round = self.instances.round.0 as u32 + 1;
        let new = self.instances.seen.at()..self.equal.seen.len();
        self.instances.seen.0 = new.end as u64;
        self.toil(new.len() as u64 / 2);
        for k in new {
            let n = self.equal.seen[k];
            let top = self.filed_at(n);
            if !matches!(top, Top(Symbol::Head(Head::Var(..)) | Symbol::Itself(_), 0)) {
                self.instances.by_top.push(top, n);
                self.is_fresh(n, round, true);
            }
        }
        let new = self.instances.joined.at()..self.equal.joined_alike.len();
        self.instances.joined.0 = new.end as u64;
        for k in new {
            self.taken_anew(self.equal.joined_alike[k].0);
        }
        // What uses a term that has moved is fresh; so is what uses its class, if a key may go through the term.
        let new = self.instances.moved.at()..self.equal.moved.len();
        self.instances.moved.0 = new.end as u64;
        let (mut level, mut met) = (self.equal.moved[new].to_vec(), Set::default());
        let tallest = self.of_instances.tallest;
        for depth in (0..=tallest).filter(|_| tallest > 0) {
            let mut above = Vec::new();
            while let Some(n) = level.pop() {
                let top = self.filed_at(n);
                let inner = self.how.means.wide || self.of_instances.inner.contains(&top);
                let all = match inner && met.insert((self.root_alike(n), true)) {
                    true => self.class_alike(n),
                    false => vec![n],
                };
                for n in all {
                    let users = Vec::from_iter(self.users_of(n));
                    self.toil(1 + users.len() as u64 / 4);
                    for it in users {
                        // (an application is as tall as its function)
                        let applied = self.head(it) == Head::App && self.kid(it, 0) == n;
                        let goes_up = depth < tallest && (inner || depth == 0);
                        if (applied || goes_up) && met.insert((it, false)) {
                            self.is_fresh(it, round, false);
                            (if applied { &mut level } else { &mut above }).push(it);
                        }
                    }
                }
            }
            level = above;
        }
    }

    /// The terms that have become equal to one of the goal's count as new.
    fn come_near(&mut self, part: St, roots: &Set<N>) {
        let new = self.instances.neared.at()..self.equal.joined.len();
        self.instances.neared.0 = new.end as u64;
        let (round, mut met) = (self.instances.round.0 as u32, Set::default());
        for k in new {
            let root = self.root(self.equal.joined[k].1);
            if roots.contains(&root) && met.insert(root) {
                for n in self.class(root) {
                    self.owes(1);
                    if self.instances.near.get(n.0) != part.0 + 1 {
                        self.instances.near.set(n.0, part.0 + 1);
                        self.is_fresh(n, round, true);
                    }
                }
            }
        }
    }

    /// Notes the tops below the key's calls. Whether there are none and each variable stands once, so that no equation bears on the key.
    fn key_is_flat(&mut self, key: &Key) -> bool {
        let first = key.calls.first().copied().unwrap_or(NO_TERM);
        if let Some(&known) = self.of_instances.flat.get(&(first, key.calls.len())) {
            return known;
        }
        let (mut todo, mut met, mut flat) = (Vec::new(), Set::default(), true);
        for &call in &key.calls {
            let (f, args) = self.spine(call);
            todo.extend(self.kids(f).iter().copied().chain(args));
            self.of_instances.tallest = self.node(call).height.max(self.of_instances.tallest);
        }
        while let Some(p) = todo.pop() {
            let (new, hole) = (met.insert(p), matches!(self.head(p), Head::Hole(_)));
            flat &= new && hole || matches!(self.head(p), Head::Code(Code::Cases, _));
            if new && !hole {
                let top = self.filed_at(p);
                self.of_instances.inner.insert(top);
                if self.head(p) == Head::Suc {
                    self.of_instances.inner.insert(Top(Symbol::Numeral, 0));
                }
                todo.extend(self.kids(p));
            }
        }
        self.toil(met.len() as u64 / 4);
        (self.of_instances.flat).insert((first, key.calls.len()), flat);
        flat
    }

    /// Notes the instances at a root that has gone by their present roots.
    fn taken_anew(&mut self, gone: N) {
        let root = self.root_alike(gone);
        for k in self.instances.taken_at.get(&gone).to_vec() {
            let (lemma, terms) = self.instances.taken[k as usize].clone();
            let now = self.roots_alike(&terms);
            self.instances.known.insert((lemma, now));
            self.instances.taken_at.push(root, k);
            self.toil(terms.len() as u64);
        }
    }

    fn roots_alike(&self, terms: &[Option<N>]) -> Rc<[Option<N>]> {
        (terms.iter().map(|it| it.map(|n| self.root_alike(n)))).collect()
    }

    /// Whether it is new; from now on it is not.
    fn note_if_new(&mut self, lemma: u32, terms: &[Option<N>]) -> bool {
        let roots = self.roots_alike(terms);
        if !self.instances.known.insert((lemma, roots.clone())) {
            return false;
        }
        let k = self.instances.taken.len() as u32;
        for (j, &root) in roots.iter().enumerate() {
            if let Some(root) = root.filter(|_| !roots[..j].contains(&root)) {
                self.instances.taken_at.push(root, k);
            }
        }
        self.instances.taken.push((lemma, roots));
        true
    }

    fn tops_of(&mut self, part: St) -> Vec<N> {
        match self.says(part) {
            Says::Le(a, b) | Says::Eq(a, b) => vec![b, a],
            Says::Opaque | Says::Record | Says::Data => vec![self.type_term(part)],
            _ => Vec::new(),
        }
    }

    /// The terms of a part of the goal, if it is an order, an equation, or a type known as a whole.
    pub(super) fn terms_of_the_part(&mut self, part: St) -> Rc<[N]> {
        kept!(self.of_instances.near, part, {
            let tops = Vec::from_iter(self.tops_of(part).into_iter().rev());
            Rc::<[N]>::from(self.walk(&tops, Self::counts))
        })
    }

    /// Tries all keys in use on the terms that are fresh to them. What it finds does not feed the round itself.
    fn a_round(&mut self, goal: Goal, near: bool) -> Try<bool> {
        let near = near.then_some(goal.part);
        self.of_instances.at_the_goal = false;
        if self.lemmas.all.is_empty() {
            return Ok(false);
        }
        let wide = u64::from(self.how.means.wide) + u64::from(self.how.means.widest);
