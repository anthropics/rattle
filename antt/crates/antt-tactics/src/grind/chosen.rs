// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The choice of a lemma's keys: the calls at which it is taken. A call *shows* the variables that stand in it.

use super::Search;
use super::keys::{Key, Lemma, With};
use super::says::{Predicate, Says, St};
use super::terms::{Code, Head, N};
use crate::int::Int;
use antt_values::cube::FIELDS;
use antt_values::data::any_node;
use antt_values::{BitSet, Map, Node, Set, Tag, Val};

/// A call under more connectives than this is not found.
const CONNECTIVES: u32 = 16;

/// A lemma while its keys are chosen.
struct Choice<'l> {
    it: &'l Lemma,
    /// for each term, the arguments that stand in it, and what bars it
    shown: Map<N, (BitSet, Bar)>,
    /// the variables that a key has to show
    wanted: BitSet,
    /// the terms that the end states, and those that the premises state
    end: Vec<N>,
    premises: Vec<N>,
    /// its text hands a function a λ that names its variable
    writes_a_lambda: bool,
}

/// How often an unread value in a lemma is read further.
const STRETCHES: u32 = 25;

/// What keeps a call from being a key, the weakest first.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Bar {
    None,
    ALambda,
    /// a value that stands far down
    Far,
    Unread,
}

fn within(a: &BitSet, b: &BitSet) -> bool {
    a.less(b).is_empty()
}

/// The variables in `⦃ ⦄`.
fn marked(it: &Lemma) -> BitSet {
    BitSet::from_iter(it.variables().filter(|&k| it.args[k].in_brackets))
}

pub fn key(stage: u8, calls: &[N]) -> Key {
    let calls = calls.to_vec();
    Key {
        stage,
        calls,
        ..Key::default()
    }
}

impl Search<'_, '_, '_> {
    /// The arguments that the type names, of a lemma whose holes begin at `first`.
    pub(super) fn holes_of(&mut self, ty: Val, first: u32) -> BitSet {
        if !self.tc.names_a_rigid(ty) {
            return BitSet::default();
        }
        let ty = self.read(ty, Val::NONE);
        self.shown_in(ty, first, &mut Map::default()).0
    }

    fn shown_in(&mut self, n: N, first: u32, known: &mut Map<N, (BitSet, Bar)>) -> (BitSet, Bar) {
        let (mut todo, mut left) = (vec![n], STRETCHES);
        while let Some(&n) = todo.last() {
            let far = matches!(self.head(n), Head::Unread(_)) && left > 0;
            let further = far.then(|| self.read_on(n)).filter(|&it| it != n);
            let parts = Vec::from_iter(self.kids(n).iter().copied().chain(further));
            let open = |it: &&N| self.node(**it).holes && !known.contains_key(it);
            let before = todo.len();
            todo.extend(parts.iter().filter(open));
            if todo.len() > before {
                continue;
            }
            todo.pop();
            left -= u32::from(far);
            let mut all = (BitSet::default(), Bar::None);
            match self.head(n) {
                Head::Hole(l) if l >= first => all.0.add((l - first) as usize),
                Head::Unread(_) if further.is_some() => all.1 = Bar::Far,
                Head::Unread(_) => all.1 = Bar::Unread,
                Head::Code(Code::Lam, _)
                    if self.fields(n).iter().any(|&it| self.node(it).holes) =>
                {
                    all.1 = Bar::ALambda
                }
                _ => {}
            }
            for its in parts.iter().filter_map(|it| known.get(it)) {
                all = (all.0.or(&its.0), if its.1 > all.1 { its.1 } else { all.1 });
            }
            known.insert(n, all);
            self.toil(1);
        }
        known[&n].clone()
    }

    /// The terms that the statement compares or applies, as written.
    fn terms_stated(&mut self, it: St, deep: u32, into: &mut Vec<N>) {
        let (mut todo, mut seen) = (vec![(it, deep)], Set::default());
        while let Some((it, deep)) = todo.pop() {
            if deep > CONNECTIVES || !seen.insert(it) {
                continue;
            }
            self.owes(1);
            let apart = match self.says(it) {
                Says::Implies(..) | Says::Sum => true,
                Says::Each => self.predicate(it) != Some(Predicate::OfFunctions),
                _ => false,
            };
            match self.says(it) {
                _ if apart => todo.extend(self.inner(it).iter().rev().map(|&p| (p, deep + 1))),
                Says::Le(a, b) | Says::Eq(a, b) => into.extend([a, b]),
                Says::Empty | Says::Cube | Says::ForAll => {}
                _ => {
                    // (a type that is a match is known by what it waits on and by the parts of its cases, unless it is applied to a variable)
                    let ty = self.type_term(it);
                    let (head, args) = self.spine(ty);
                    let waits = matches!(self.head(head), Head::Elim(_))
                        && !args.iter().any(|&x| self.node(x).holes);
                    let on = waits.then(|| self.kid(head, 0));
                    let bare = |it| matches!(self.head(it), Head::Hole(_) | Head::Var(..));
                    let on = on.filter(|&it| !bare(it));
                    into.push(on.unwrap_or(ty));
                    if on.is_some() {
                        into.extend(self.kids(self.kid(head, 1)));
                    }
                }
            }
        }
    }

    /// Whether it is a call; and the parts in which further calls are sought.
    pub(super) fn as_a_call(&self, n: N) -> (bool, Vec<N>) {
        self.probe();
        match self.head(n) {
            Head::App => {
                let (f, mut args) = self.spine(n);
                let fixed = !matches!(self.head(f), Head::Hole(_));
                args.splice(..0, self.as_a_call(f).1);
                (fixed, args)
            }
            Head::Op(_) => (self.summands(n).is_none(), self.kids(n).to_vec()),
            Head::Elim(_) => (
                true,
                [&[self.kid(n, 0)], self.kids(self.kid(n, 1))].concat(),
            ),
            Head::Data(d, ..) => (d != self.kit.le.0, self.kids(n).to_vec()),
            Head::Record(..) | Head::Const(..) => (true, self.kids(n).to_vec()),
            Head::Suc | Head::Proj(_) => (false, self.kids(n).to_vec()),
            Head::Con(_) | Head::Rec(_) => (false, self.fields(n).to_vec()),
            Head::Path => (false, self.kids(n)[1..].to_vec()),
            _ => (false, Vec::new()),
        }
    }

    /// The calls in these terms that `takes` accepts, in the order of the text: the outermost, or with `inner` the innermost.
    fn calls_in(
        &mut self,
        all: &[N],
        inner: bool,
        takes: &mut dyn FnMut(&mut Self, N) -> bool,
    ) -> Vec<N> {
        let mut todo = Vec::from_iter(all.iter().rev().map(|&n| (n, None)));
        let mut seen = Set::default();
        let (mut found, mut met) = (Vec::new(), 0);
        while let Some((n, left)) = todo.pop() {
            self.toil(1);
            if let Some(before) = left {
                found.extend((met == before).then_some(n));
                met += 1;
                continue;
            } else if !self.node(n).holes {
                continue;
            } else if !seen.insert(n) {
                met += usize::from(found.contains(&n));
                continue;
            }
            let (call, parts) = self.as_a_call(n);
            match (call && takes(self, n), inner) {
                (true, false) => found.push(n),
                (taken, _) => {
                    todo.extend(taken.then_some((n, Some(met))));
                    todo.extend(parts.into_iter().rev().map(|it| (it, None)));
                }
            }
        }
        found
    }

    pub(super) fn keys_of(&mut self, it: &Lemma) -> Vec<Key> {
        let mut wanted = BitSet::from_iter(it.variables());
        // (a type variable is told by the type of a variable that has it)
        for k in it.variables().filter(|&k| it.args[k].a_type) {
            if (it.variables()).any(|j| !it.args[j].a_type && it.args[j].names.has(k)) {
                wanted.remove(k);
            }
        }
        let (mut end, mut premises) = (Vec::new(), Vec::new());
        self.terms_stated(it.end, 0, &mut end);
        // (a predicate whose fields state no term is known by its name)
        if end.is_empty() && self.predicate(it.end).is_some() {
            end.push(self.type_term(it.end));
        }
        for p in it.premises() {
            self.terms_stated(p, 0, &mut premises);
        }
        let (ty, terms) = (self.force(it.ty), self.tc.m.terms);
        let hands = |it: Node| match it {
            Node::App(f, args) if !matches!(terms.node(f), Node::Elim(..)) => (args.iter())
                .any(|&x| matches!(terms.node(x), Node::Lam(_, t) if terms.mentions(t, 0, 1))),
            _ => false,
        };
        let writes_a_lambda = ty.tag() == Tag::Pi
            && any_node(terms, self.tc.m.text_in(ty), &mut Set::default(), hands);
        let mut c = Choice {
            it,
            shown: Map::default(),
            wanted: wanted.clone(),
            end,
            premises,
            writes_a_lambda,
        };
        if it.variables().next().is_none() {
            return self.keys_for_levels(&mut c);
        }
        if it.inside {
            c.end = self.inside_the_end(it.end);
            return self.early_keys(&mut c);
        }
        let mut keys = self.early_keys(&mut c);
        let (end, last) = (c.end.clone(), self.last_keys(&mut c, &keys));
        // (calls that have computed away are keys as they are written)
        if keys.is_empty() && it.listed {
            let written = (end.iter()).filter_map(|&n| self.writings(n).first().copied());
            (c.end, c.wanted) = (written.collect(), wanted);
            let with = With::WiderFits;
            let more = match c.end.is_empty() {
                true => Vec::new(),
                false => self.early_keys(&mut c),
            };
            keys.extend(more.into_iter().map(|it| Key { with, ..it }));
        }
        keys.extend(last);
        // (a match whose cases name a variable is known by these too)
        if self.says(it.end) == Says::Opaque {
            let ty = self.type_term(it.end);
            let head = self.spine(ty).0;
            if matches!(self.head(head), Head::Elim(_))
                && self.node(self.kid(head, 1)).holes
                && within(&c.wanted.clone(), &self.shows(&mut c, ty).0)
                && keys.iter().all(|it| it.calls != [ty])
            {
                keys.push(key(2, &[ty]));
            }
        }
        // (where both sides are in sight, congruence joins them)
        if keys.iter().any(|it| it.calls.len() > 1) && self.is_a_congruence(it) {
            keys.retain(|it| it.calls.len() < 2);
        }
        keys
    }

    /// Its end is an equation whose sides differ only where premises equate them.
    fn is_a_congruence(&mut self, it: &Lemma) -> bool {
        let Says::Eq(a, b) = self.says(it.end) else {
            return false;
        };
        let (mut todo, mut met) = (vec![(a, b)], Set::default());
        for p in it.premises() {
            if let Says::Eq(a, b) = self.says(p) {
                met.extend([(a, b), (b, a)]);
            }
        }
        while let Some((a, b)) = todo.pop().filter(|_| !met.is_empty()) {
            self.toil(1);
            if a == b || !met.insert((a, b)) {
                continue;
            }
            let plain = |s: &mut Self, k| s.kid(a, k) == s.kid(b, k) || !s.is_leaned_on(a, k);
            let parts = self.kids(a).len();
            if self.head(a) != self.head(b)
                || parts != self.kids(b).len()
                || !(0..parts).all(|k| plain(self, k))
            {
                return false;
            }
            todo.extend(self.side_by_side(a, b));
        }
        !met.is_empty()
    }

    fn early_keys(&mut self, c: &mut Choice) -> Vec<Key> {
        let (it, stated) = (c.it, [&c.end[..], &c.premises].concat());
        let mut keys = Vec::new();
        if !it.listed {
            keys = self.innermost(c, &stated, 1);
            let repeats = keys.iter().filter(|it| self.repeats_a_number(it.calls[0]));
            let more = Vec::from_iter(repeats.map(|it| Key {
                by_values: true,
                ..key(3, &it.calls)
            }));
            keys.extend(more);
            if !keys.is_empty() {
                let first = self.calls_in(&c.end.clone(), false, &mut |_, _| true);
                keys.extend(self.looked_up(c, first.first()));
                keys.extend(self.as_a_known_value(c));
            }
        }
        if keys.is_empty() {
            let barred = |s: &mut Self, c: &mut Choice| {
                stated.iter().any(|&n| s.shows(c, n).1 == Bar::ALambda)
            };
            let bar = match it.listed && barred(self, c) {
                true => Bar::ALambda,
                false => Bar::Far,
            };
            keys = self.by_the_rules(c, &stated, bar);
            if bar == Bar::ALambda {
                let later = self.by_the_rules(c, &stated, Bar::Far).into_iter();
                let new =
                    Vec::from_iter(later.filter(|it| keys.iter().all(|had| had.calls != it.calls)));
                keys.extend(new.into_iter().map(|it| Key {
                    stage: it.stage.max(2),
                    ..it
                }));
            }
        }
        // (else a key need not show the variables in `⦃ ⦄`)
        if keys.is_empty() && c.wanted.meets(&marked(it)) {
            let whole = c.wanted.clone();
            c.wanted = whole.less(&marked(it));
            keys = self.by_the_rules(c, &stated, Bar::Far);
            c.wanted = whole;
        }
        if !it.listed {
            let (shorter, near) = (self.cut_short(&keys), self.near_numbers(&keys));
            keys.extend(shorter.into_iter().chain(near));
        }
        if keys.iter().all(|it| it.is.is_empty()) {
            let all = self.calls_in(&stated, false, &mut |s, n| s.shows(c, n).1 < Bar::Far);
            let late = self.by_values(c, &all).into_iter();
            keys.extend(
                late.filter(|it| !it.is.is_empty())
                    .map(|it| Key { stage: 5, ..it }),
            );
        }
        if stated.iter().any(|&n| self.shows(c, n).1 == Bar::Far) {
            let far = self.by_the_rules(c, &stated, Bar::Unread).into_iter();
            let with = With::WiderFits;
            let far = far.filter(|it| keys.iter().all(|had| had.calls != it.calls));
            let far = Vec::from_iter(far.map(|it| Key { with, ..it }));
            keys.extend(far);
        }
        keys
    }

    /// The keys of stages 3, 5 and 6, for late means.
    fn last_keys(&mut self, c: &mut Choice, had: &[Key]) -> Vec<Key> {
        let (mut keys, it, wanted) = (Vec::new(), c.it, c.wanted.clone());
        let settled = self.settled(c, None).0;
        let left = wanted.less(&BitSet::from_iter(settled.iter().map(|it| it.0 as usize)));
        if had.is_empty() || left.is_empty() {
            let values = c
                .premises
                .iter()
                .filter(|&&n| matches!(self.head(n), Head::Con(_)) && self.node(n).holes);
            let values = Vec::from_iter(values.copied());
            let calls = match left.is_empty() {
                true => Some(Vec::new()),
                false => self.covering(c, &values, &left),
            };
            keys.extend(calls.map(|calls| Key {
                settled,
                ..key(5, &calls)
            }));
            let whole = Vec::from_iter(it.premises().filter(|&p| self.says(p) == Says::ForAll));
            let whole = Vec::from_iter(whole.into_iter().map(|p| self.type_term(p)));
            keys.extend(
                whole
                    .into_iter()
                    .find(|&n| within(&wanted, &self.shows(c, n).0))
                    .map(|n| key(3, &[n])),
            );
        }
        if it.listed {
            let unmarked = it.args.iter().filter(|it| !it.in_brackets);
            let whole = |&p: &St| matches!(self.says(p), Says::Opaque | Says::Record);
            let stuck = Vec::from_iter(unmarked.filter_map(|it| it.premise).filter(whole));
            let mut stuck = Vec::from_iter(stuck.into_iter().map(|p| self.type_term(p)));
            stuck.retain(|&n| self.as_a_call(n).0);
            keys.extend(self.covering(c, &stuck, &wanted).map(|it| key(5, &it)));
        }
        if it.listed || it.args.iter().any(|it| it.in_brackets) {
            let end = c.end.clone();
            c.wanted = wanted.less(&marked(it));
            keys.extend(self.innermost(c, &end, 6));
            let first = self
                .calls_in(&end, false, &mut |s, n| s.shows(c, n).1 < Bar::Far)
                .first()
                .copied();
            if let Some(first) = first.filter(|&n| had.iter().all(|it| it.calls != [n])) {
                let settled = self.settled(c, Some(first)).0;
                let told = self
                    .shows(c, first)
                    .0
                    .or(&BitSet::from_iter(settled.iter().map(|it| it.0 as usize)));
                keys.extend(within(&c.wanted, &told).then(|| Key {
                    settled,
                    ..key(6, &[first])
                }));
            }
        }
        keys.retain(|it| had.iter().all(|had| had.calls != it.calls));
        keys
    }

    /// The variables that the term shows, and its bar. A term that names a field of the lemma's end is barred.
    fn shows(&mut self, c: &mut Choice, n: N) -> (BitSet, Bar) {
        let (shown, bar) = match self.node(n).holes {
            true => self.shown_in(n, c.it.first, &mut c.shown),
            false => (BitSet::default(), Bar::None),
        };
        let foreign = shown.last().is_some_and(|k| k >= c.it.args.len());
