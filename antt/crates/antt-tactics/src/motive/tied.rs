






















                            (all.iter()).for_each(|&k| self.with[k as usize] = all[0]);
                            (vec![one], Vec::new())
                            (Vec::new(), all.iter().map(|&k| [all[0], k]).collect())
                        all.dedup();
                        all.extend(written);
                        all.push([x.get(k + 1), y.get(j + 1)].map(|u| tc.m.app(u, Val::STAR)));
                        all.sort_unstable();
                        d,
                        firm,
                        frames.extend(zip(tc, heads, 0));
                        if let [one] = all[..] {
                        if whole && stuck { frames } else { Vec::new() },
                        let mut all = self.named_so(tc, &[a, b, ty], true);
                        tc,
                        |&j: &usize| tc.m.entails(face, y.get(j)) && tc.m.entails(y.get(j), face);
                        }
                        } else {
                    );
                    // (the types of bound variables bear on it too: all that may be to blame move together, and if they do already, are tied)
                    all.push([a, b].map(|it| tc.m.entry_type(it, FIELDS, k, |_, j| earlier[j])));
                    any.get_or_insert_with(Vec::new).extend(these);
                    break;
                    each(
                    each(tc, frames, d, firm && stuck);
                    each(tc, frames, d, firm);
                    earlier.push(tc.m.var(d as usize, all[k][0]));
                    false => return,
                    free.unwrap_or(k)
                    if alike(tc, heads[0], heads[1]) && heads[0].tag() != Tag::Var {
                    if let Some(j) = (0..y.len()).step_by(2).find(same) {
                    k => part.shows.push(k),
                    let face = x.get(k);
                    let same =
                    None => {
                    out.tied.push(k);
                    out.together.push([j, k]);
                    return;
                    self.number(tc, head).map_or(named.clone(), |it| vec![it]),
                    small => small.into(),
                    Some(cure) => cure,
                    TIED
                    TIED => part.tied_before += 1,
                    true => zip(tc, [a, b], 0),
                    u8::MAX => terms.sizes(t, 1 << 20).0,
                    Vec::new(),
                    x.iter().zip(y.iter()).map(|(x, y)| [x, y]).collect()
                    }
                    }
                    }
                && a.tag() == b.tag()
                && tc.m.header(a) == tc.m.header(b)
                && tc.m.kind(a) != Kind::ExtLam
                (
                (named.iter()).for_each(|&k| self.with[k as usize] = named[0]);
                (shown.together).retain(|it| !it.iter().any(|k| all.contains(k)));
                (true, [None, None]) => {
                (true, [Some(j), Some(k)]) => {
                (whole, [Some(k), None] | [None, Some(k)]) if firm => {
                )
                // (beneath a term that drops its argument the two may have different types)
                1
                [Some((c, x)), Some((e, y))] if c == e => {
                _ => return,
                _ => todo.extend(tc.m.parts(v).iter()),
                _ => {}
                _ if tc.m.kind(v) == Kind::Link => {}
                all += *known.entry(t).or_insert_with(|| match terms.weight(t) {
                all += 1;
                continue;
                for (k, d) in (0..x.len()).zip(d..) {
                for k in (0..x.len()).step_by(2) {
                frames.extend(zip(tc, heads, 1));
                heads = heads.map(|it| tc.m.force(tc.m.part(it, 0)));
                if ![a, b].into_iter().all(|it| takes_a_term(tc, it)) {
                if !next_choice(&mut chosen, rest.len()) {
                if [a, b].iter().all(|it| it.tag() == Tag::Lam || it.stuck()) =>
                if serves(self, tc, &these) {
                if tied.contains(&k) {
                labels.map(|&l| [a, b].map(|it| tc.m.proj(it, l))).collect()
                let (from, kids) = (todo.len(), terms.kids(body).zip(terms.kids(now)));
                let (mut all, mut earlier) = (Vec::new(), Vec::new());
                let [a, b] = [a, b].map(|it| tc.m.part(it, 0));
                let [j, k] = [j, k].map(|it| self.of(it));
                let [x, y] = [a, b].map(|it| tc.m.boundary(it, dims));
                let all = terms.all_free(body).into_iter();
                let bodies = [a, b].map(|it| tc.m.app(it, x));
                let bodies = [a, b].map(|it| tc.m.ext_at(it, &[Val::dim(d)]));
                let cods = [a, b].map(|it| m.pi_cod(it, x));
                let dims = tc.m.new_dims(d, a);
                let dom = m.force(doms[0]);
                let doms = [a, b].map(|it| m.pi_dom(it));
                let head = tc.m.stuck_head(if a.stuck() { a } else { b });
                let head = tc.m.stuck_head(ty);
                let labels = tc.m.terms.labels(labels).iter();
                let mut all = vec![[a, b].map(|it| tc.m.family(it, dims))];
                let own = |x: u32| (n - 1).checked_sub(x.checked_sub(under)?);
                let these = chosen.iter().map(|&k| rest[k]);
                let these = Vec::from_iter(tied.iter().copied().chain(these));
                let ty = tc.m.force(ty);
                let x = m.variable(d, dom).1;
                let x = tc.m.var(d as usize, Val::NONE);
                match alike(tc, a, b) && tc.m.is_closure(a) {
                match k {
                match self.cure(tc, pair, &named, left.is_empty() || right.is_empty()) {
                out.tied.extend(self.number(tc, head).filter(|_| firm));
                pair.a
                pays(tc, 1, typing);
                return all.filter_map(own).map(|k| self.of(k)).collect();
                return each(tc, all, d + n, firm);
                return each(tc, all, d + x.len() as u32, firm);
                return each(tc, vec![bodies], d + 1, firm);
                return each(tc, vec![bodies], d + 1, firm);
                return each(tc, vec![doms, cods], d + 1, firm);
                return None;
                return Some((all, shown.together));
                return Some((self.written(tc, body, true), tied));
                return;
                return;
                self.with[j.max(k) as usize] = j.min(k);
                shown.together = named.iter().map(|&k| [named[0], k]).collect();
                tc.spend(1);
                tied = named.to_vec();
                todo.extend(kids.map(|(a, b)| ([a.0, b.0], under + a.1)));
                todo.extend(terms.kids(t).map(|it| (it.0, under + it.1)));
                todo[from..].reverse();
                toll.of(part, tied < count)
                variable(tc, to(k))
                Vec::from_iter((named.iter().copied()).filter(|&k| !serves(self, tc, &without(k))));
                View::Blank(..) => {}
                View::Var(_) => found.extend(self.number(tc, v)),
                View::Var(l) if types && l >= self.cx.depth => todo.push(tc.m.type_of(v)),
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
                } else {
                });
            (all.into_iter()).for_each(|it| self.compare(tc, out, it, (d, firm)))
            (View::Ext(n, _, x), View::Ext(k, _, y)) if (n, x.len()) == (k, y.len()) => {
            (View::ExtLam(_), View::ExtLam(_)) => {
            (View::Lam(Binder::Term, _), _) | (_, View::Lam(Binder::Term, _))
            (View::Pi(..), View::Pi(..)) => {
            (View::Rec(labels, _), _) | (_, View::Rec(labels, _)) if a.stuck() || b.stuck() => {
            (View::RecTy(_, x), View::RecTy(_, y)) if x.len() == y.len() => {
            ..Shown::default()
            .find(|[j, k]| tied.contains(j) != tied.contains(k))
            // (a partial element is not computed without its face)
            // (a type that is stuck: the occurrence that it waits on, else all that it names)
            // (the values name none: those in the refused text)
            _ => ((!written.is_empty()).then_some(written)?, Vec::new()),
            _ => match [a, b].map(|it| tc.m.as_con(it)) {
            _ => None,
            _ => tc.m.conv(pair.depth as usize, ty, a, b),
            _ if a.stuck() || b.stuck() => {
            _ if alike(tc, a, b) && tc.m.kind(a) == Kind::Delay => {
            _ if alike(tc, a, b) => zip(tc, [a, b], 0),
            a,
            a.tag() > Tag::Lit
            a: tc.m.quote_at(root, a, ty),
            cx,
            depth: depth.max(by.compared.0),
            env: Scope { list, lv },
            Err(_) if !named.is_empty() => {
            for &[j, k] in &shown.together {
            for k in written.into_iter().flatten() {
            if !serves(self, tc, &tied) {
            if holds && seen.insert((body, under)) {
            if let Some(all) = any {
            if now == named || !self.holds(tc, pair, named, to) {
            if now == refused && self.cx.depth + under == depth {
            if tc.m.only_element(d, ty).is_some() {
            if tc.sort(self.cx, candidate).is_ok() {
            if terms.mentions(t, under, under + n) {
            if v.flags() & OPEN == 0 || !seen.insert(v) {
            it.holds(tc, pair, named, to)
            joined,
            k = next;
            k => Some(m.out().var(if one { 0 } else { to - 1 - root - k })),
            let (mut chosen, mut any) = (Vec::from_iter(0..size), None);
            let (mut heads, mut frames) = ([a, b], Vec::new());
            let (params, built) = (tc.m.params(by.at), tc.m.parts(sides[0]));
            let (ty, args) = tc.m.function(f);
            let [a, b] = [a, b].map(|it| tc.m.parts(it).from(from));
            let all = Vec::from_iter(params.iter().chain(built.iter()));
            let began = tc.steps();
            let candidate = self.written(tc, body, false);
            let checks = if priced {
            let ends = heads.map(|it| tc.m.stuck_head(it));
            let form = |t| (terms.tag(t), terms.children(t).len());
            let free = named.iter().find(|k| !tied.contains(k)).copied();
            let holds = terms.mentions(body, under, under + n) && form(body) == form(now);
            let left = tc.m.meter.left() / crate::tc::UNITS + 1;
            let new = if to(k) == TIED {
            let next = self.with[k as usize];
            let now = Vec::from_iter(named.iter().map(|&k| self.of(k)));
            let old = variable(tc, k);
            let Some(mut part) = self.mend(tc) else {
            let to = |k| now[named.binary_search(&k).expect("it is named")];
            let to = |k| {
            let ty = tc.m.type_of(a);
            let typing = tc.steps() - began;
            let without = |k| Vec::from_iter(named.iter().copied().filter(|&it| it != k));
            let written = priced.then(|| self.written_in(tc, [body, candidate]));
            let x = tc.m.at_level(Scope { list, lv }, self.root.depth);
            loop {
            match (heads == ends, ends.map(|it| self.number(tc, it))) {
            match tc.m.view(v) {
            Ok(pair) if !named.is_empty() => {
            on_both_sides: pair.is_ok() && !left.is_empty() && !right.is_empty(),
            pays(tc, checks, typing);
            puts.add(tc.m, old, new);
            return Err(sides[0]);
            return Some((tied, Vec::new()));
            return Some((Vec::new(), shown.together));
            return;
            return;
            root,
            self.with[k as usize] = *self.with.get(next as usize).unwrap_or(&TIED);
            shows: named,
            sides = [tc.m.data_value(d, sort, lv, &all), by.at];
            sides = sides.map(|it| tc.m.replaced(it, &[(x, x)]));
            sides,
            stuck: pair.stuck,
            stuck: tc.m.force(a).stuck(),
            tc.m.along(ty, args, false)
            tc.m.meter.walk(1);
            tc.spend((price + typing).saturating_mul(checks).min(left));
            tied += count.saturating_sub(n) * u64::from(self.of(n as u32) == TIED);
            tied =
            tied = (1..=n as u32).filter(|&k| self.of(k) == TIED).count() as u64;
            TIED => Some(a),
            tied,
            tied.extend(more);
            tied_before: 0,
            ty: by.compared.1,
            Val::NONE => tc.m.conv_ty(pair.depth as usize, a, b),
            Vec::from_iter(a.iter().zip(b.iter()).map(|(a, b)| [a, b]))
            View::Var(l) if l < self.cx.depth => l.checked_sub(self.root.depth),
            while tc.m.is_frame(heads[0]) && alike(tc, heads[0], heads[1]) {
            with: (0..=n).collect(),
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
            } else {
            } else {
            } else {
            },
            };
            };
            };
            };
        &mut self,
        (body, count): (Tm, u64),
        (tc.m.moved_by(body, [from, to, root], &put)).expect("each variable has a place")
        // (a charge above what is left ends the search, and counts as no more than it takes for that)
        // (an end of a bound path comes from its type, so it shows only in what has been computed)
        // (no more can be paid)
        // (opposite a side that names none, each is tried by itself: it is tied if it cannot be the only free one)
        // (what goes with a tied one is tied, if the term computes with nothing)
        // (with these tied, and one variable for all others)
        _ => return tc.m.kind(f) == Kind::Cases,
        _ if f.stuck() => tc.m.type_of(f),
        _ if tc.m.has_lenv(f) && !tc.m.is_closure(f) => {
        all
        alone: bool,
        each(tc, pairs, d, firm)
        for &k in named.iter().filter(|&&k| to(k) != k) {
        for size in usize::from(tied.is_empty())..rest.len() {
        found
        found.dedup();
        found.sort_unstable();
        if a.stuck() && b.stuck() {
        if alone && (tied.is_empty() || !serves(self, tc, &tied)) {
        if both[0] == both[1] || !open || !out.seen.insert(both) {
        if let View::Data(d, sort, lv, _) = tc.m.view(by.at) {
        if named.len() > 1 && serves(self, tc, &[]) {
        if self.named(tc, &sides).is_empty() {
        if sides[1] == Val::NONE {
        k
        let ((_, depth, mut sides), by) = (tc.m.refused, tc.m.refused_by());
        let ([a, b], stuck) = (both.map(|v| tc.m.force(v)), out.stuck);
        let (list, lv) = (tc.m.refused_under(), self.cx.env.lv);
        let (mut all, mut todo, mut known) = (0, vec![(body, 0)], Map::default());
        let (mut puts, mut reach) = (Puts::default(), Reach::default());
        let (mut tied, mut toll) = (0, Toll::new(n as u32 + 1));
        let (mut todo, mut seen) = (vec![(both, 0)], Set::default());
        let (mut todo, mut seen, mut found) = (all.to_vec(), Set::default(), Vec::new());
        let (root, a, ty) = (search.root, search.target.a, search.target.ty);
        let (root, from) = (self.root.depth, self.cx.depth);
        let (terms, n) = (tc.m.terms, self.with.len() as u32);
        let (terms, n, (refused, depth, _)) = (tc.m.terms, self.with.len() as u32, tc.m.refused);
        let (text, depth, _) = tc.m.refused;
        let (tied, joined) = match pair {
        let [a, b, ty] = pair.map_or_else(|it| [it; 3], |it| [it.sides[0], it.sides[1], it.ty]);
        let [left, right] = [a, b].map(|it| self.named(tc, &[it, ty]));
        let [ty, a, b] = all.map(|v| tc.m.put(v, &mut puts, &mut reach));
        let a = tc.m.eval_in(Scope { list: front, lv }, self.a);
        let a = tc.m.shift(self.a, to - root);
        let alike = |tc: &Tc, a: Val, b: Val| {
        let all = [pair.ty, pair.sides[0], pair.sides[1]];
        let all = Vec::from_iter((0..from - root).map(|k| self.of(k)));
        let cx = (0..n).fold(search.start, |cx, _| tc.m.assume(cx, ty).0);
        let front = tc.m.cut(list, self.root.depth);
        let level = |x: u32| (depth - 1 - x).checked_sub(self.root.depth);
        let m = &mut *tc.m;
        let most = tc.m.meter.left() / crate::tc::UNITS;
        let mut each = |tc: &mut Tc, all: Vec<[Val; 2]>, d, firm| {
        let mut named = [&left[..], &right[..]].concat();
        let mut shown = Shown {
        let mut tied = shown.tied;
        let n = self.with.len() as u64 - 1;
        let nodes = if priced { self.nodes(tc, body) } else { 0 };
        let open = (both[0].flags() | both[1].flags()) & OPEN != 0;
        let pair = self.refused(tc);
        let pairs = match (m.view(a), m.view(b)) {
        let pays = |tc: &mut Tc, checks: u64, typing: u64| {
        let price = n + 2 * nodes;
        let put = |m: &mut Machine, l: u32| match all[(l - root) as usize] {
        let rest = Vec::from_iter(named.iter().copied().filter(|k| !tied.contains(k)));
        let serves = |it: &Tied, tc: &mut Tc, tied: &[u32]| {
        let to = if one { root + 1 } else { from };
        let variable = |tc: &Tc, k| tc.m.at_level(pair.env, self.root.depth + k);
        let written = tc.m.terms.all_free(text).into_iter().filter_map(level);
        let written = Vec::from_iter(written.filter(|&k| (k as usize) < self.with.len()));
        let zip = |tc: &Tc, [a, b]: [Val; 2], from| {
        match tc.m.view(v) {
        match ty {
        mut self,
        named.dedup();
        named.sort_unstable();
        named: &[u32],
        None
        Ok(Pair {
        pair: Pair,
        pays(tc, 1, 0);
        priced: bool,
        return false;
        self.compare(tc, &mut shown, pair.sides, (pair.depth, true));
        self.cx
        self.named_so(tc, all, false)
        serves(self, tc, named).then_some(())?;
        Some((named.to_vec(), Vec::new()))
        Some(Mended {
        tc.m.deeper();
        tc.m.meter.probe();
        tc.m.view(dom),
        tc.spend(n.into());
        tc: &mut Tc,
        tc: &mut Tc,
        Tied {
        tied.iter().for_each(|&k| self.with[k as usize] = TIED);
        Vec::new()
        View::Interval | View::CofSort | View::ProofSort(_)
        View::Lam(binder, _) => return binder == Binder::Term,
        while k != TIED && self.with[k as usize] != k {
        while let Some(&more) = (shown.together.iter().filter(|_| pair.stuck))
        while let Some(([body, now], under)) = todo.pop() {
        while let Some((t, under)) = todo.pop().filter(|_| all <= most) {
        while let Some(v) = todo.pop() {
        while tied < count && self.of(0) != TIED {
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
        })
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
    !matches!(
    (chosen[k..].iter_mut().zip(first..)).for_each(|(it, to)| *it = to);
    )
    ) -> Option<(Tm, u64)> {
    ) -> Option<(Vec<u32>, Vec<[u32; 2]>)> {
    /// [`Pair::stuck`]
    /// `body` has a variable for each of its `count` occurrences; those past the last number share that one. Gives the body under the motive's variable alone,
    /// `firm`: no value for an occurrence changes the forms around, so such a difference stays.
    /// `types`: also those in the types of variables that the body binds.
    /// and how many occurrences are the term again. None: all are, or the motive's own variable is tied, or no occurrence is to blame for a refusal.
    /// each other if that is enough, else all. Otherwise the fewest that serve are tied, and of several choices of that size all, so that the order of the
    /// it builds and the type that is asked of it.
    /// Joins or ties occurrences after a refusal. None: no occurrence is to blame for it.
    /// occurrences decides nothing. `alone`: one side names none. None: the pair differs whatever is put for those that it names.
    /// occurrences that stand opposite each other
    /// Of each occurrence in the refused text, its group or `TIED`. The text is sought in the candidate, and the body beside it tells the occurrences.
    /// of each occurrence, another of its group, itself if it names the group, or `TIED`
    /// The body with the term at each tied occurrence and one variable for each group. `one`: under the motive's variable alone, which stands for all groups.
    /// The number of the occurrence whose variable `v` is.
    /// The number that names the group of `k`, or `TIED`.
    /// The occurrences that stand in these values, ascending.
    /// The occurrences to tie, and pairs that go together. If one variable for all serves, none is tied and groups are joined here: those that stand opposite
    /// the root, the motive's variable (number 0), and a variable for each occurrence
    /// The size of the body. What holds an occurrence counts as a tree, and so does any other part of under 255 nodes; a larger one counts as a graph.
    /// The term is stuck: it computes with nothing around it, so it differs from a variable by its name alone.
    /// the term, in the root
    /// The two values that the last refusal compared; `Err`: the one value that it shows. A constructor that is refused for its indices gives the type that
    /// the values of `Tied::cx`, and the term, under the faces around the pair
    /// those that have to be the term, whatever stands for the others
    /// Walks both values side by side, as far as they have one form, and notes the occurrences that stand opposite each other or opposite something else.
    /// Where the body is to stand: occurrence number k, from 1, is the variable that lies k levels above the motive's.
    /// Whether the sides convert once `to(k)` is put for each occurrence `k` of `named`.
    a: Tm,
    a: Val,
    Binder, Cx, FIELDS, Kind, Machine, Map, Puts, Reach, Run, Scope, Set, Tag, Tm, Val, View,
    cx: Cx,
    depth: u32,
    env: Scope,
    fn compare(&self, tc: &mut Tc, out: &mut Shown, both: [Val; 2], (d, firm): (u32, bool)) {
    fn cure(
    fn holds(&self, tc: &mut Tc, pair: Pair, named: &[u32], to: impl Fn(u32) -> u32) -> bool {
    fn mend(&mut self, tc: &mut Tc) -> Option<Mended> {
    fn named(&self, tc: &mut Tc, all: &[Val]) -> Vec<u32> {
    fn named_so(&self, tc: &mut Tc, all: &[Val], types: bool) -> Vec<u32> {
    fn nodes(&self, tc: &Tc, body: Tm) -> u64 {
    fn number(&self, tc: &Tc, v: Val) -> Option<u32> {
    fn of(&mut self, mut k: u32) -> u32 {
    fn refused(&self, tc: &mut Tc) -> Result<Pair, Val> {
    fn written(&mut self, tc: &mut Tc, body: Tm, one: bool) -> Tm {
    fn written_in(&mut self, tc: &Tc, both: [Tm; 2]) -> Vec<u32> {
    let dom = tc.m.along(ty, Run::EMPTY, true);
    let dom = tc.m.force(dom);
    let first = chosen[k] + 1;
    let size = chosen.len();
    let Some(k) = (0..size).rfind(|&k| chosen[k] < n - size + k) else {
    let ty = match tc.m.view(f) {
    pub(super) fn cx(&self) -> Cx {
    pub(super) fn freed(
    pub(super) fn new(tc: &mut Tc, search: &Search, n: u32) -> Tied {
    root: Cx,
    seen: Set<[Val; 2]>,
    sides: [Val; 2],
    stuck: bool,
    stuck: bool,
    tied: Vec<u32>,
    together: Vec<[u32; 2]>,
    true
    ty: Val,
    with: Vec<u32>,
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
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! shows two values that have to be equal, and these tell which variables have to be one and which have to be the term again.
//! The occurrences that typing ties to the term. At first each occurrence is a variable of its own. As long as the body is refused as a type, the refusal
/// In place of an occurrence's number: the term.
/// Of a function or a stuck value: what it is applied to is no dimension, face or hypothesis.
/// Steps to the next ascending choice of as many numbers below `n`; false after the last.
/// Two values that have to be equal, at a type or (`NONE`) as types.
/// What a look at both sides of a pair shows.
const TIED: u32 = u32::MAX;
fn next_choice(chosen: &mut [usize], n: usize) -> bool {
fn takes_a_term(tc: &mut Tc, f: Val) -> bool {
impl Tied {
pub(super) struct Tied {
struct Pair {
struct Shown {
use antt_values::value::OPEN;
use antt_values::{
use crate::Tc;
use super::Search;
use super::toll::{Mended, Toll};
}
}
}
}
}
}
};
