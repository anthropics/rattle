// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What terms and values name: variables, for the support of a stand-in; blanks, for what is left open beside a hole.

use crate::unify::{Pair, Problem};
use crate::wait::{Mark, On, Role};
use crate::{El, Named};
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::Origin;
use antt_values::{BlankId, Entry, FIRST_BLANK, Level, Map, Node, Ren, Set, Tm, Val, View, Way};

impl El<'_, '_> {
    /// Marks the levels that a term of this depth names. An open blank names what it may read.
    pub fn name_levels(&mut self, t: Tm, depth: u32, named: &mut [bool]) {
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        while let Some((t, under)) = work.pop() {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            self.m.meter.walk(1);
            match self.m.node(t) {
                Node::Var(x) => named[(depth + under - 1 - x) as usize] = true,
                Node::Blank(id) if self.m.solution(id).is_some() => {
                    let (place, its) = (self.m.place(t), self.m.support(id, true));
                    (its.iter().filter(|&&k| k < place.shared.min(depth)))
                        .for_each(|&k| named[k as usize] = true);
                    let read = |x: &(u32, Tm)| its.binary_search(&x.0).is_ok();
                    work.extend(place.terms().filter(read).map(|x| (x.1, under)));
                }
                Node::Blank(id) => {
                    let place = self.m.place(t);
                    let own = self.m.row(id).cx;
                    let read = |k: &u32| {
                        self.m.row(id).dead().binary_search(k).is_err()
                            && (*k >= own.depth || self.m.entry_at(own, *k) != Entry::Dead)
                    };
                    (0..place.shared.min(depth))
                        .filter(read)
                        .for_each(|k| named[k as usize] = true);
                    work.extend(place.terms().filter(|x| read(&x.0)).map(|x| (x.1, under)));
                }
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
            }
        }
    }

    /// A term that waits in this type for a hole hangs on no variable that it does not name.
    pub fn narrow_what_waits(&mut self, ty: Val) {
        let mut open = Vec::new();
        if self.sketch {
            self.open_in_value(ty, &mut open);
        }
        for on in open {
            if let On::Blank(b) = on
                && self.role(b) == Role::StandIn
            {
                self.narrow(b);
            }
        }
    }

    /// From now on the stand-in ranges over what its term, its type and their types name, and the cube. `false`: that is all it did.
    pub fn narrow(&mut self, g: BlankId) -> bool {
        let Some(t) = self
            .behind(g)
            .filter(|_| !self.m.is_frozen(g) && self.first_narrowing(g))
        else {
            return false;
        };
        let (k, ty) = (self.m.row(g).cx, self.m.row(g).ty);
        let mut named = vec![false; k.depth as usize];
        // (a type needs no let: it can be written with the let's value)
        let mut bare = k;
        bare.lets = Val::NONE;
        let t = self.m.zonk(k, t);
        let (t, mut inner) = (self.m.without_lets(k, t), Vec::new());
        self.m.open_blanks_of(t, &mut inner);
        self.m.deeper();
        inner.into_iter().for_each(|it| _ = self.narrow(it));
        for t in [t, self.m.quote(bare, ty)] {
            self.name_levels(t, k.depth, &mut named);
        }
        let mut dead = Vec::new();
        for l in self.m.bound_from(k, 0).into_iter().rev() {
            match self.m.entry_at(k, l) {
                Entry::Var if named[l as usize] => {
                    let ty = self.m.quote(bare, self.m.type_at(k, l));
                    self.name_levels(ty, k.depth, &mut named);
                }
                Entry::Var => dead.push(l),
                _ => {}
            }
        }
        dead.reverse();
        if !dead.is_empty() {
            self.m.prune(g, &dead);
            self.m.is_short_of(g, &dead);
        }
        !dead.is_empty()
    }

    pub fn open_of_level(&mut self, l: Level, found: &mut Vec<On>) {
        let l = self.m.solved_level(l);
        let open = self.m.terms.level_pairs(l).filter(|x| x.0 >= FIRST_BLANK);
        found.extend(open.map(|x| On::Level(x.0)));
    }

    /// All the open blanks and levels in a term.
    pub fn all_open(&mut self, t: Tm, found: &mut Vec<On>) {
        let mut all = Vec::new();
        self.m.every_open_in_term(t, &mut Set::default(), &mut all);
        found.extend(
            all.into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank)),
        );
    }

    /// All the open blanks and levels in a value.
    pub fn open_in_value(&mut self, v: Val, found: &mut Vec<On>) {
        let mut all = Vec::new();
        self.m.every_open(v, &mut Set::default(), &mut all);
        found.extend(
            all.into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank)),
        );
    }

    /// The term names the blank, or will when the terms that wait in it are let through.
    pub fn leads_to(&mut self, t: Tm, b: BlankId) -> bool {
        let (mut work, mut seen, mut met) = (vec![t], Set::default(), Set::default());
        while let Some(t) = work.pop() {
            let mut named = Vec::new();
            self.m.every_open_in_term(t, &mut seen, &mut named);
            let new = named.into_iter().flatten().filter(|&g| met.insert(g));
            work.extend(new.filter_map(|g| self.behind(g)));
        }
        met.contains(&b)
    }

    pub fn is_left_to_a_hole(&mut self, on: On) -> bool {
        let (cause, theirs) = (self.cause_of(on), |el: &mut Self| {
            el.belonging_to_holes(Mark::default())
        });
        self.hangs_on_a_hole(on) || theirs(self).iter().any(|it| it.0 == cause)
    }

