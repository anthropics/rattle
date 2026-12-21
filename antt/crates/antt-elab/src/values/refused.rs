// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The way to the judgment at which conversion answers "different". Each judgment that does not hold comes down
//! to others, in order, of which the first that does not hold is the next.

use super::read::{At, Frame, METAS, Q, Reader, Spine, Unfolding};
use antt_terms::syntax::DefId;
use antt_values::{FIELDS, Kind, Machine, Name, Run, Tag, Val, View};

/// The most nodes of a side that is short.
pub(crate) const SHORT: usize = 200;

#[derive(Clone)]
pub(crate) struct Pair {
    /// how many variables were bound on the way, and the place after the last of them in `Reader::bound`
    bound: [u32; 2],
    /// one of them is of the cube, or a face was assumed
    pub(crate) in_the_cube: bool,
    /// what differs at a metavariable alone is passed over
    past_metas: bool,
    /// only whether there is another difference is asked
    asked: bool,
    /// `NONE`: two types
    pub(crate) ty: Val,
    pub(crate) sides: [Val; 2],
}

impl Pair {
    pub(crate) fn new(ty: Val, sides: [Val; 2]) -> Pair {
        let (bound, in_the_cube, past_metas, asked) = Default::default();
        Pair {
            bound,
            in_the_cube,
            past_metas,
            asked,
            ty,
            sides,
        }
    }

    fn at(&self, ty: Val, sides: [Val; 2]) -> Pair {
        Pair {
            ty,
            sides,
            ..self.clone()
        }
    }
}

impl<'h> Reader<'_, 'h> {
    fn differ(&mut self, depth: u32, it: &Pair) -> bool {
        !self.m.conv(
            (depth + it.bound[0]) as usize,
            it.ty,
            it.sides[0],
            it.sides[1],
        )
    }

    /// An elimination that waits, or a value stuck on one. Two such are compared by code that no author wrote.
    pub(crate) fn waits_to_eliminate(&mut self, mut v: Val) -> bool {
        while v.stuck() {
            v = match self.m.kind(v) {
                Kind::Elim | Kind::StuckHCom => return true,
                Kind::StuckCoe | Kind::StuckTCoe => self.m.force(self.m.part(v, 3)),
                _ if self.m.is_frame(v) => self.m.open(self.m.part(v, 0)),
                _ => return false,
            };
        }
        false
    }

    /// The judgments from `first` down, with their sides in head form; none, if it holds.
    pub(crate) fn way_to_the_refusal(&mut self, depth: u32, first: Pair) -> Vec<Pair> {
        let (mut way, mut next) = (Vec::new(), self.differ(depth, &first).then_some(first));
        while let Some(mut it) = next {
            self.in_head_form(&mut it);
            next = self.below(depth, &it);
            way.push(it);
        }
        way
    }

    fn in_head_form(&mut self, it: &mut Pair) {
        self.step();
        it.ty = self.m.force(it.ty);
        let eta = match self.m.view(it.ty) {
            View::Pi(..) | View::Ext(..) => true,
            View::RecTy(..) | View::Record(..) => !it.sides.iter().all(|&v| self.force(v).glued),
            _ => false,
        };
        it.sides = it.sides.map(|v| {
            if eta {
                self.force(v).v
            } else {
                self.m.force(v)
            }
        });
    }

    /// Of a long judgment that does not hold, the first short one on the way to a difference at no metavariable, or else the last, of those that name nothing that was bound on the way.
    /// `most`: the nodes of a short side. `computed`: the last is the one at which they part, with a long side in head form.
    pub(crate) fn a_short_part(
        &mut self,
        depth: u32,
        first: Pair,
        (most, computed): (usize, bool),
    ) -> Option<Pair> {
        let read = |r: &mut Self, it: &Pair, most| {
            let under = it.bound[0];
            let until = r.steps() + 64 * SHORT as u64;
            let both = (it.sides).map(|v| {
                r.quote_as_a_graph(
                    Q::new(depth + under).until(until),
                    v,
                    Unfolding::Nothing.into(),
                )
            });
            let outside = |&t: &_| !crate::elab::names_a_variable(r.ts, t, under);
            let short = |&t: &_| crate::elab::termmap::size_at_most(r.ts, t, most).is_some();
            (r.steps() <= until && both.iter().all(outside)).then(|| both.iter().all(short))
        };
        (read(self, &first, most) != Some(true)).then_some(())?;
        let (mut it, mut last) = (
            Pair {
                past_metas: true,
                ..first
            },
            None,
        );
        loop {
            let (sides, heads) = (it.sides, it.sides.map(|v| self.m.force(v)));
            let next = match it.ty != Val::NONE && heads.iter().all(|v| v.stuck()) {
                true => {
                    let [x, y] = heads.map(|v| self.spine(v));
                    self.between_spines(depth, &it, &x, &y)
                }
                false => {
                    self.in_head_form(&mut it);
                    self.below(depth, &it)
                }
            };
            let Some(next) = next.filter(|it| !it.in_the_cube) else {
                let mut there = Pair { sides: heads, ..it };
                for k in (0..2).filter(|_| computed) {
                    if read(self, &there.at(there.ty, [sides[k]; 2]), SHORT) == Some(true) {
                        there.sides[k] = sides[k];
                    }
                }
                return (computed && read(self, &there, most).is_some())
                    .then_some(there)
                    .or(last);
            };
            match read(self, &next, most) {
                Some(true) => return Some(next),
                Some(false) => last = Some(next.clone()),
                None => {}
            }
            it = next;
        }
    }

    fn ends_at_a_metavariable(&mut self, depth: u32, it: &Pair) -> bool {
        self.m.meter.probe();
        if !self.differ(depth, it) {
            return true;
        }
        let mut it = Pair {
            asked: true,
            ..it.clone()
        };
        loop {
            self.in_head_form(&mut it);
            match self.below(depth, &it) {
                // (`first_of` has found a part that ends elsewhere)
                Some(next) if !next.past_metas => return false,
                Some(next) => it = next,
                None => break,
            }
        }
        // (parts differ, and each of them ends so)
        if self
            .below(
                depth,
                &Pair {
                    past_metas: false,
                    ..it.clone()
                },
            )
            .is_some()
        {
            return true;
        }
        let open = |v: Val| {
            let head = v.stuck().then(|| self.spine(v).head);
            head.is_some_and(|it| matches!(self.m.view(it), View::Var(METAS..)))
        };
        it.sides.into_iter().any(open)
    }

    /// The first that does not hold. `sure`: one does not, so the last is not asked.
    fn first_of(&mut self, depth: u32, all: Vec<Pair>, sure: bool) -> Option<Pair> {
        let last = all.len();
        let differs = |(it, k): &(Pair, usize)| match it.past_metas {
            true => !self.ends_at_a_metavariable(depth, it),
            false => sure && *k == last || self.differ(depth, it),
        };
        let (it, _) = all.into_iter().zip(1..).find(differs)?;
        Some(Pair {
            past_metas: it.past_metas && !it.asked,
            ..it
        })
    }

    fn bind(&mut self, depth: u32, it: &mut Pair, name: Name, ty: Val) -> Val {
        let ty = self.m.force(ty);
        let x = self.m.variable(depth + it.bound[0], ty).1;
        it.in_the_cube |= x.tag() != Tag::Var;
        self.bound.push((name, ty, it.bound[1]));
        it.bound = [it.bound[0] + 1, self.bound.len() as u32];
        x
    }

    /// The variables that were bound on the way to it, with their types.
    pub(crate) fn bound_on_the_way(&self, it: &Pair) -> Vec<(Name, Val)> {
        let at = |after: u32| Some(self.bound[after.checked_sub(1)? as usize]);
        let inside_out = std::iter::successors(at(it.bound[1]), |it| at(it.2));
        let mut all = Vec::from_iter(inside_out.map(|it| (it.0, it.1)));
        all.reverse();
        all
    }

    fn dimensions(&mut self, depth: u32, it: &mut Pair, ext: Val) -> Run<'h> {
        let all = (0..self.m.binds(ext)).map(|_| self.bind(depth, it, Name(0), Val::INTERVAL));
        let all = Vec::from_iter(all);
        self.m.run_of(&all)
    }

    fn arguments(&mut self, it: &Pair, holder: Val, xs: Run<'h>, ys: Run<'h>) -> Vec<Pair> {
        let one = |(k, (x, y))| Some(it.at(self.type_at(&At::Arg(holder, k))?, [x, y]));
        (0..).zip(xs.iter().zip(ys.iter())).map_while(one).collect()
    }

    fn below(&mut self, depth: u32, it: &Pair) -> Option<Pair> {
        let (ty, [a, b], mut under) = (it.ty, it.sides, it.clone());
        let binder = |r: &Self, pi: Val| r.m.terms.binder(r.m.text_in(pi));
        let over_a_proof = |r: &mut Self, pi| {
            let dom = r.m.pi_dom(pi);
            let dom = r.m.force(dom);
