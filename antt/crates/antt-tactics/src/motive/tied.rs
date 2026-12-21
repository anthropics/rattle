// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The occurrences that typing ties to the term. At first each occurrence is a variable of its own. As long as the body is refused as a type, the refusal
//! shows two values that have to be equal, and these tell which variables have to be one and which have to be the term again.

use super::Search;
use super::toll::{Mended, Toll};
use crate::Tc;
use antt_values::value::OPEN;
use antt_values::{
    Binder, Cx, FIELDS, Kind, Machine, Map, Puts, Reach, Run, Scope, Set, Tag, Tm, Val, View,
};

/// In place of an occurrence's number: the term.
const TIED: u32 = u32::MAX;

pub(super) struct Tied {
    root: Cx,
    /// the root, the motive's variable (number 0), and a variable for each occurrence
    cx: Cx,
    /// the term, in the root
    a: Tm,
    /// of each occurrence, another of its group, itself if it names the group, or `TIED`
    with: Vec<u32>,
}

/// Two values that have to be equal, at a type or (`NONE`) as types.
#[derive(Clone, Copy)]
struct Pair {
    sides: [Val; 2],
    ty: Val,
    depth: u32,
    /// the values of `Tied::cx`, and the term, under the faces around the pair
    env: Scope,
    a: Val,
    /// The term is stuck: it computes with nothing around it, so it differs from a variable by its name alone.
    stuck: bool,
}

/// What a look at both sides of a pair shows.
#[derive(Default)]
struct Shown {
    /// [`Pair::stuck`]
    stuck: bool,
    /// occurrences that stand opposite each other
    together: Vec<[u32; 2]>,
    /// those that have to be the term, whatever stands for the others
    tied: Vec<u32>,
    seen: Set<[Val; 2]>,
}

impl Tied {
    pub(super) fn new(tc: &mut Tc, search: &Search, n: u32) -> Tied {
        let (root, a, ty) = (search.root, search.target.a, search.target.ty);
        tc.spend(n.into());
        let cx = (0..n).fold(search.start, |cx, _| tc.m.assume(cx, ty).0);
        Tied {
            root,
            cx,
            a: tc.m.quote_at(root, a, ty),
            with: (0..=n).collect(),
        }
    }

    /// Where the body is to stand: occurrence number k, from 1, is the variable that lies k levels above the motive's.
    pub(super) fn cx(&self) -> Cx {
        self.cx
    }

    /// `body` has a variable for each of its `count` occurrences; those past the last number share that one. Gives the body under the motive's variable alone,
    /// and how many occurrences are the term again. None: all are, or the motive's own variable is tied, or no occurrence is to blame for a refusal.
    pub(super) fn freed(
        mut self,
        tc: &mut Tc,
        (body, count): (Tm, u64),
        priced: bool,
    ) -> Option<(Tm, u64)> {
        let n = self.with.len() as u64 - 1;
        let nodes = if priced { self.nodes(tc, body) } else { 0 };
        let price = n + 2 * nodes;
        let (mut tied, mut toll) = (0, Toll::new(n as u32 + 1));
        // (a charge above what is left ends the search, and counts as no more than it takes for that)
        let pays = |tc: &mut Tc, checks: u64, typing: u64| {
            let left = tc.m.meter.left() / crate::tc::UNITS + 1;
            tc.spend((price + typing).saturating_mul(checks).min(left));
        };
        pays(tc, 1, 0);
        while tied < count && self.of(0) != TIED {
            let candidate = self.written(tc, body, false);
            let began = tc.steps();
            if tc.sort(self.cx, candidate).is_ok() {
                return Some((self.written(tc, body, true), tied));
            }
            let typing = tc.steps() - began;
            let written = priced.then(|| self.written_in(tc, [body, candidate]));
            let Some(mut part) = self.mend(tc) else {
                pays(tc, 1, typing);
                return None;
            };
            for k in written.into_iter().flatten() {
                match k {
                    TIED => part.tied_before += 1,
                    k => part.shows.push(k),
                }
            }
            tied = (1..=n as u32).filter(|&k| self.of(k) == TIED).count() as u64;
            tied += count.saturating_sub(n) * u64::from(self.of(n as u32) == TIED);
            let checks = if priced {
                toll.of(part, tied < count)
            } else {
                1
            };
            pays(tc, checks, typing);
        }
        None
    }

    /// The size of the body. What holds an occurrence counts as a tree, and so does any other part of under 255 nodes; a larger one counts as a graph.
    fn nodes(&self, tc: &Tc, body: Tm) -> u64 {
        let (terms, n) = (tc.m.terms, self.with.len() as u32);
        let (mut all, mut todo, mut known) = (0, vec![(body, 0)], Map::default());
        // (no more can be paid)
        let most = tc.m.meter.left() / crate::tc::UNITS;
        while let Some((t, under)) = todo.pop().filter(|_| all <= most) {
            if terms.mentions(t, under, under + n) {
                all += 1;
                todo.extend(terms.kids(t).map(|it| (it.0, under + it.1)));
            } else {
                all += *known.entry(t).or_insert_with(|| match terms.weight(t) {
                    u8::MAX => terms.sizes(t, 1 << 20).0,
                    small => small.into(),
                });
            }
        }
        all
    }

    /// The number that names the group of `k`, or `TIED`.
    fn of(&mut self, mut k: u32) -> u32 {
        while k != TIED && self.with[k as usize] != k {
            let next = self.with[k as usize];
            self.with[k as usize] = *self.with.get(next as usize).unwrap_or(&TIED);
            k = next;
        }
        k
    }

    /// The body with the term at each tied occurrence and one variable for each group. `one`: under the motive's variable alone, which stands for all groups.
    fn written(&mut self, tc: &mut Tc, body: Tm, one: bool) -> Tm {
        let (root, from) = (self.root.depth, self.cx.depth);
        let to = if one { root + 1 } else { from };
        let all = Vec::from_iter((0..from - root).map(|k| self.of(k)));
        let a = tc.m.shift(self.a, to - root);
        let put = |m: &mut Machine, l: u32| match all[(l - root) as usize] {
            TIED => Some(a),
            k => Some(m.out().var(if one { 0 } else { to - 1 - root - k })),
        };
        (tc.m.moved_by(body, [from, to, root], &put)).expect("each variable has a place")
    }

    /// The number of the occurrence whose variable `v` is.
    fn number(&self, tc: &Tc, v: Val) -> Option<u32> {
        match tc.m.view(v) {
            View::Var(l) if l < self.cx.depth => l.checked_sub(self.root.depth),
            _ => None,
        }
    }

    /// The occurrences that stand in these values, ascending.
    fn named(&self, tc: &mut Tc, all: &[Val]) -> Vec<u32> {
        self.named_so(tc, all, false)
    }

    /// `types`: also those in the types of variables that the body binds.
    fn named_so(&self, tc: &mut Tc, all: &[Val], types: bool) -> Vec<u32> {
        let (mut todo, mut seen, mut found) = (all.to_vec(), Set::default(), Vec::new());
        while let Some(v) = todo.pop() {
            if v.flags() & OPEN == 0 || !seen.insert(v) {
                continue;
            }
            tc.m.meter.walk(1);
            match tc.m.view(v) {
                View::Var(l) if types && l >= self.cx.depth => todo.push(tc.m.type_of(v)),
                View::Var(_) => found.extend(self.number(tc, v)),
                View::Blank(..) => {}
                _ if tc.m.kind(v) == Kind::Link => {}
                _ => todo.extend(tc.m.parts(v).iter()),
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// The two values that the last refusal compared; `Err`: the one value that it shows. A constructor that is refused for its indices gives the type that
    /// it builds and the type that is asked of it.
    fn refused(&self, tc: &mut Tc) -> Result<Pair, Val> {
        let ((_, depth, mut sides), by) = (tc.m.refused, tc.m.refused_by());
        if let View::Data(d, sort, lv, _) = tc.m.view(by.at) {
            let (params, built) = (tc.m.params(by.at), tc.m.parts(sides[0]));
            let all = Vec::from_iter(params.iter().chain(built.iter()));
            sides = [tc.m.data_value(d, sort, lv, &all), by.at];
        }
        if sides[1] == Val::NONE {
            return Err(sides[0]);
        }
        let (list, lv) = (tc.m.refused_under(), self.cx.env.lv);
        // (an end of a bound path comes from its type, so it shows only in what has been computed)
        if self.named(tc, &sides).is_empty() {
            let x = tc.m.at_level(Scope { list, lv }, self.root.depth);
            sides = sides.map(|it| tc.m.replaced(it, &[(x, x)]));
        }
        let front = tc.m.cut(list, self.root.depth);
        let a = tc.m.eval_in(Scope { list: front, lv }, self.a);
        Ok(Pair {
            env: Scope { list, lv },
            a,
            stuck: tc.m.force(a).stuck(),
            sides,
            ty: by.compared.1,
            depth: depth.max(by.compared.0),
        })
    }

    /// Of each occurrence in the refused text, its group or `TIED`. The text is sought in the candidate, and the body beside it tells the occurrences.
    fn written_in(&mut self, tc: &Tc, both: [Tm; 2]) -> Vec<u32> {
        let (terms, n, (refused, depth, _)) = (tc.m.terms, self.with.len() as u32, tc.m.refused);
        let (mut todo, mut seen) = (vec![(both, 0)], Set::default());
        while let Some(([body, now], under)) = todo.pop() {
            if now == refused && self.cx.depth + under == depth {
                let all = terms.all_free(body).into_iter();
                let own = |x: u32| (n - 1).checked_sub(x.checked_sub(under)?);
                return all.filter_map(own).map(|k| self.of(k)).collect();
            }
            let form = |t| (terms.tag(t), terms.children(t).len());
            let holds = terms.mentions(body, under, under + n) && form(body) == form(now);
            if holds && seen.insert((body, under)) {
                let (from, kids) = (todo.len(), terms.kids(body).zip(terms.kids(now)));
                todo.extend(kids.map(|(a, b)| ([a.0, b.0], under + a.1)));
                todo[from..].reverse();
            }
        }
        Vec::new()
    }

    /// Joins or ties occurrences after a refusal. None: no occurrence is to blame for it.
    fn mend(&mut self, tc: &mut Tc) -> Option<Mended> {
        let (text, depth, _) = tc.m.refused;
        let pair = self.refused(tc);
        let [a, b, ty] = pair.map_or_else(|it| [it; 3], |it| [it.sides[0], it.sides[1], it.ty]);
        let [left, right] = [a, b].map(|it| self.named(tc, &[it, ty]));
        let mut named = [&left[..], &right[..]].concat();
        named.sort_unstable();
        named.dedup();
        let level = |x: u32| (depth - 1 - x).checked_sub(self.root.depth);
        let written = tc.m.terms.all_free(text).into_iter().filter_map(level);
        let written = Vec::from_iter(written.filter(|&k| (k as usize) < self.with.len()));
        let (tied, joined) = match pair {
            Ok(pair) if !named.is_empty() => {
                match self.cure(tc, pair, &named, left.is_empty() || right.is_empty()) {
                    Some(cure) => cure,
                    // (the types of bound variables bear on it too: all that may be to blame move together, and if they do already, are tied)
                    None => {
                        let mut all = self.named_so(tc, &[a, b, ty], true);
                        all.extend(written);
                        all.sort_unstable();
                        all.dedup();
                        if let [one] = all[..] {
                            (vec![one], Vec::new())
                        } else {
                            (all.iter()).for_each(|&k| self.with[k as usize] = all[0]);
                            (Vec::new(), all.iter().map(|&k| [all[0], k]).collect())
                        }
                    }
                }
            }
            // (a type that is stuck: the occurrence that it waits on, else all that it names)
            Err(_) if !named.is_empty() => {
                let ty = tc.m.force(ty);
                let head = tc.m.stuck_head(ty);
