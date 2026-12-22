











                                            (self.m).every_open_in_term(t, &mut read, &mut new)
                                        None => values.push(v),
                                        Some(t) => {
                                        }
                                    .filter(|&g| self.role(g) == Role::StandIn);
                                    match self.computed_side(v, depth) {
                                    self.m.every_open(v, &mut compared, &mut sides);
                                    }
                                // (of a term that waits on a side, the type counts)
                                // (two formers or constructors are their parts)
                                for (v, depth) in all.filter(|&it| computed.insert(it)) {
                                for v in [p.a, p.b] {
                                let all = unfolded.chain(sides(p));
                                let mut sides = Vec::new();
                                let sides = |p: Pair| [(p.a, p.depth), (p.b, p.depth)];
                                let terms = (sides.into_iter().flatten())
                                let unfolded = sides(whole).into_iter().filter(|it| it.0.waits());
                                let whole = crate::unify::as_it_was_asked(self, p);
                                values.extend(self.built_behind(x).map(|it| it.val));
                                values.extend(terms.map(|g| self.m.row(g).ty));
                                values.push(self.m.row(x).ty);
                                }
                                }
                            && (*k >= own.depth || self.m.entry_at(own, *k) != Entry::Dead)
                            None => {}
                            Some(Problem::Pair(p)) => {
                            Some(Problem::Sort(of)) => values.push(self.m.row(of).ty),
                            }
                        .filter(read)
                        .for_each(|&k| named[k as usize] = true);
                        .for_each(|k| named[k as usize] = true);
                        let stood = stood.filter(|&g| self.is_open(g) && held.insert(g));
                        match problem {
                        new.extend(stood.filter(|&g| self.role(g) == Role::Instance).map(Ok));
                        self.m.row(id).dead().binary_search(k).is_err()
                        values.extend([self.m.type_at(k, l), self.m.value_at(k, l)])
                        waited_for.extend(stood);
                        }
                    (0..place.shared.min(depth))
                    (its.iter().filter(|&&k| k < place.shared.min(depth)))
                    (self.tree[x].origin == Origin::Generated || met.insert(name)).then_some(l)
                    _ => {}
                    break;
                    continue;
                    continue;
                    entered.insert(first(self, l + 1));
                    Entry::Let => all_seen = false,
                    Entry::Let if named.contains(&l) => {
                    Entry::Var => values.push(self.m.type_at(k, l)),
                    for (problem, stood) in self.waiting_for(On::Blank(x)) {
                    let (place, its) = (self.m.place(t), self.m.support(id, true));
                    let looked_up = |&g: &_| self.is_open(g) && self.role(g) == Role::Instance;
                    let own = self.m.row(id).cx;
                    let place = self.m.place(t);
                    let read = |k: &u32| {
                    let read = |x: &(u32, Tm)| its.binary_search(&x.0).is_ok();
                    let stood = self.waiting_for(on).into_iter().filter_map(|it| it.1);
                    let ty = self.m.quote(bare, self.m.type_at(k, l));
                    new.extend(stood.filter(looked_up).map(Ok));
                    self.name_levels(ty, k.depth, &mut named);
                    typed.entry(h).or_default().push(Ok(b));
                    work.extend(place.terms().filter(read).map(|x| (x.1, under)));
                    work.extend(place.terms().filter(|x| read(&x.0)).map(|x| (x.1, under)));
                    }
                    }
                    };
                && self.role(b) == Role::StandIn
                (_, Some(x), Named::Level(l), name) => {
                (self.m).every_open(self.m.row(b).ty, &mut Set::default(), &mut named);
                (values.drain(..)).for_each(|v| self.m.every_open(v, &mut read, &mut new));
                .into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank))
                .map(|it| it.map_or_else(On::Level, On::Blank)),
                .map(|it| it.map_or_else(On::Level, On::Blank)),
                // down the terms that wait for it: one counts where a value is compared with it
                _ => None,
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
                _ => {}
                also.entry(b).or_default().push(ty);
                continue;
                Entry::Var => dead.push(l),
                Entry::Var if named[l as usize] => {
                found.push((on, owner.get(&on).copied().unwrap_or(h)));
                if all_seen {
                if it.is_ok_and(|b| self.role(b) == Role::StandIn) || !seen.insert(on) {
                if let Some(h) = named.find(|&it| self.role(it) == Role::Hole) {
                l -= 1;
                let mut named = named.into_iter().flatten();
                let mut named = Vec::new();
                let mut waited_for = vec![b];
                let Ok(b) = it else {
                let on = it.map_or_else(On::Level, On::Blank);
                let Some(it) = new.pop() else {
                match self.m.entry_at(k, l) {
                Node::Blank(id) => {
                Node::Blank(id) if self.m.solution(id).is_some() => {
                Node::Var(x) => named[(depth + under - 1 - x) as usize] = true,
                owner.entry(on).or_insert(h);
                rows.take_while(|&r| self.names.depth_at(r) > l),
                self.narrow(b);
                Set::default(),
                values.extend(also.remove(&b).into_iter().flatten());
                values.push(self.m.row(b).ty);
                while let Some(x) = waited_for.pop() {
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
            );
            .behind(g)
            .filter(|_| !self.m.is_frozen(g) && self.first_narrowing(g))
            // (what an earlier hole has seen of the context is not looked at again)
            <(Vec<_>, Set<_>, Set<_>, Set<_>)>::default();
            all.into_iter()
            all.into_iter()
            el.belonging_to_holes(Mark::default())
            for l in l..k.depth {
            for on in new
            if let (true, View::Blank(b, _)) = (v.stale(), self.m.view(v)) {
            if let On::Blank(b) = on
            if omitted && self.is_open(b) && self.role(b) == Role::Free {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
            let (k, mut values, mut new) = (self.m.row(h).cx, vec![self.m.row(h).ty], vec![Ok(h)]);
            let (named, mut all_seen) = (Set::from_iter(named), true);
            let (rows, mut met) = (
            let cx = self.origin(h).cx;
            let first = |el: &Self, n| (el.m.types_of_the_first(k, n), el.m.cut(k.env.list, n));
            let mut l = k.depth;
            let mut named = Vec::new();
            let mut new = Vec::new();
            let named = rows.filter_map(|r| match self.names.row(r) {
            let new = named.into_iter().flatten().filter(|&g| met.insert(g));
            let omitted = matches!(self.origin(b).what, BlankOrigin::Implicit { .. });
            let rows = std::iter::successors(Some(cx.last_row()), |&r| Some(self.names.row(r).0));
            let v = self.m.peek(v);
            loop {
            match self.m.entry_at(k, l) {
            match self.m.node(t) {
            new.extend(typed.remove(&h).into_iter().flatten());
            return false;
            self.m.every_open(self.m.row(h).ty, &mut in_goals, &mut new);
            self.m.every_open_in_term(t, &mut seen, &mut named);
            self.m.is_short_of(g, &dead);
            self.m.meter.walk(1);
            self.m.prune(g, &dead);
            self.name_levels(t, k.depth, &mut named);
            self.open_in_value(ty, &mut open);
            while l > 0 && !entered.contains(&first(self, l)) {
            work.extend(new.filter_map(|g| self.behind(g)));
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
            }
            });
        !dead.is_empty()
        (whole.prefix, whole.src, whole.dst) = (depth, depth, depth);
        (whole.way, whole.stamp) = (Way::Normal, self.m.stamp());
        );
        );
        // (a type needs no let: it can be written with the let's value)
        // a blank that stands for another, or at a place, has that type too
        // an omitted argument waits for the first hole that its type names
        // what stands in a goal is that hole's, whichever other reaches it first
        bare.lets = Val::NONE;
        dead.reverse();
        else {
        for &h in &holes {
        for [v, ty] in Vec::from_iter(solved.chain(self.told.found_at.iter().copied())) {
        for b in (since.blanks..self.mark().blanks).map(BlankId) {
        for h in holes {
        for l in self.m.bound_from(k, 0).into_iter().rev() {
        for on in open {
        for t in [t, self.m.quote(bare, ty)] {
        found
        found.extend(
        found.extend(
        found.extend(open.map(|x| On::Level(x.0)));
        if !dead.is_empty() {
        if self.sketch {
        inner.into_iter().for_each(|it| _ = self.narrow(it));
        let (cause, theirs) = (self.cause_of(on), |el: &mut Self| {
        let (k, ty) = (self.m.row(g).cx, self.m.row(g).ty);
        let (mut entered, mut compared, mut computed) = <(Set<_>, Set<_>, Set<_>)>::default();
        let (mut found, mut seen, mut held, mut read) =
        let (mut in_goals, mut owner) = (Set::default(), Map::default());
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        let (mut work, mut seen, mut met) = (vec![t], Set::default(), Set::default());
        let (t, mut inner) = (self.m.without_lets(k, t), Vec::new());
        let blanks = (since.blanks..self.mark().blanks).map(BlankId);
        let holes = blanks.filter(|&b| self.is_open(b) && self.role(b) == Role::Hole);
        let holes = Vec::from_iter(holes);
        let l = self.m.solved_level(l);
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut also: Map<_, Vec<_>> = Map::default();
        let mut bare = k;
        let mut dead = Vec::new();
        let mut named = vec![false; k.depth as usize];
        let mut open = Vec::new();
        let mut typed: Map<_, Vec<_>> = Map::default();
        let mut whole = Ren::own(self.empty_cx().k);
        let open = self.m.terms.level_pairs(l).filter(|x| x.0 >= FIRST_BLANK);
        let solved = (since.blanks..self.mark().blanks).map(BlankId);
        let solved = solved.filter_map(|b| Some([self.m.solution(b)?, self.m.row(b).ty]));
        let Some(t) = self
        let t = self.m.zonk(k, t);
        met.contains(&b)
        self.hangs_on_a_hole(on) || theirs(self).iter().any(|it| it.0 == cause)
        self.m.deeper();
        self.m.every_open(v, &mut Set::default(), &mut all);
        self.m.every_open_in_term(t, &mut Set::default(), &mut all);
        self.m.open_blanks_of(t, &mut inner);
        self.m.read(&whole, v).ok()
        while let Some((t, under)) = work.pop() {
        while let Some(t) = work.pop() {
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
        });
        };
    /// A term that waits in this type for a hole hangs on no variable that it does not name.
    /// All the open blanks and levels in a term.
    /// All the open blanks and levels in a value.
    /// From now on the stand-in ranges over what its term, its type and their types name, and the cube. `false`: that is all it did.
    /// Marks the levels that a term of this depth names. An open blank names what it may read.
    /// The side of a comparison with all but its calls computed.
    /// The term names the blank, or will when the terms that wait in it are let through.
    /// What text in the place of a hole may decide, each with that hole (s5 §5.7).
    fn computed_side(&mut self, v: Val, depth: u32) -> Option<Tm> {
    pub fn all_open(&mut self, t: Tm, found: &mut Vec<On>) {
    pub fn belonging_to_holes(&mut self, since: Mark) -> Vec<(On, BlankId)> {
    pub fn is_left_to_a_hole(&mut self, on: On) -> bool {
    pub fn leads_to(&mut self, t: Tm, b: BlankId) -> bool {
    pub fn name_levels(&mut self, t: Tm, depth: u32, named: &mut [bool]) {
    pub fn narrow(&mut self, g: BlankId) -> bool {
    pub fn narrow_what_waits(&mut self, ty: Val) {
    pub fn open_in_value(&mut self, v: Val, found: &mut Vec<On>) {
    pub fn open_of_level(&mut self, l: Level, found: &mut Vec<On>) {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What terms and values name: variables, for the support of a stand-in; blanks, for what is left open beside a hole.
impl El<'_, '_> {
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::Origin;
use antt_values::{BlankId, Entry, FIRST_BLANK, Level, Map, Node, Ren, Set, Tm, Val, View, Way};
use crate::unify::{Pair, Problem};
use crate::wait::{Mark, On, Role};
use crate::{El, Named};
}
