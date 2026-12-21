





















                                .kids(a)
                                .map(|((a, under), &b)| (a, b, own + under)),
                                .zip(terms.children(b))
                            .kids(place)
                            .map(|(part, under)| (part, above + under, Some(part) != applied)),
                            level(x - own, above, its_depth) == level(y - own, 0, depth)
                            self.bound_by_a_level(cx, premise, its.binds.len())
                            terms
                        && x >= *last.get_or_insert_with(|| {
                        (Some(x), Some(y)) => {
                        (Some(x), Some(y)) if x < own || y < own => x == y,
                        );
                        .is_none_or(|x| x as usize >= its.binds.len())
                        .var(it.0)
                        _ => crate::written::same_node(self, a, b),
                        pairs.extend(
                        terms
                        }
                        });
                    );
                    .all(|&l| highest.is_none_or(|most| tc.m.terms.fits_in(l, most)))
                    .filter(|it| it.frames.iter().all(|f| matches!(f, Frame::App(_))))
                    .flat_map(|it| it.arguments()),
                    .iter()
                    alike = match (terms.var(a), terms.var(b)) {
                    anew |= !binds_one
                    binds_one |= its.itself.is_some();
                    continue;
                    if alike && compared.insert((a, b, own)) {
                    if let Some(&on) = args.get((shared + indices) as usize) =>
                    let had = places.len();
                    let v = self.m.eval_in(self.cx.env, head);
                    on
                    places.extend(
                    places[had..].reverse();
                    return !self.m.force(v).stuck();
                    return Some(place == whole && q == all);
                    self.m.tick();
                    terms
                    }
                    };
                .any(|&ty| self.m.force(ty).tag() == Tag::Pi && part(self, ty).is_none());
                .binds
                .collect(),
                .filter(|&l| l < base)
                .filter(|it| {
                .iter()
                .iter()
                .map(whole)
                .map(|x| depth - 1 - x)
                _ => return false,
                all.iter()
                if !seen.insert((place, above, alike)) {
                if alike {
                if applied.is_none() || !self.may_compute(place) {
                Leads::Anew
                Leads::Aside
                Leads::Down
                let (mut pairs, mut compared) = (vec![(place, q, 0)], Set::default());
                let applied = terms.app(place).map(|it| it.0);
                let it = (tc.spelled(its.cx, it, normal), depth);
                let of = Vec::from_iter(all.iter().map(|&whole| tc.is_a_part(whole, it, base)));
                Node::Blank(_) => return true,
                Node::Def(..) => {
                Node::Elim(.., shared, indices)
                Node::Proj(of, _) | Node::OutS(of) | Node::ExtApp(of, _) => of,
                None => found.push(part(self, it)),
                None => rest.push(of),
                of.iter().any(Option::is_some).then_some(of)
                return None;
                self.spine(head)
                Some(n) => kept[n] = true,
                Some(x) => {
                while alike && let Some((a, b, own)) = pairs.pop() {
                {
                }
                }
                }
                }
                }
                }
                }
                })
            && !binds_one
            && (itself || no_higher(self));
            && m.conv(depth, ty, a, x)
            && m.conv(depth, ty, b, y))
            && m.conv_ty(depth, ty, at)
            && self.is_bare(cx, premise)
            &mut *self.m,
            (0..all.len()).any(|n| left(n) && of[n].is_some_and(|all| !all || n == wholes.len()))
            (cx, x) = self.m.assume(cx, dom);
            (self.spelled(its.cx, head, normal), its.cx.depth)
            );
            .0
            .checked_sub(own)?;
            .collect::<Option<Vec<_>>>()
            .decided(ty)
            .filter(|&path| decisions && self.a_plain_path(cx, path).is_some())
            .filter(|it| !it.is_empty());
            .find(|&own| own <= all && self.level_under(cx, ty, own).is_some())
            .into_iter()
            .into_iter()
            .into_iter()
            .len()
            .levels_at_the_head(&its)
            .map(|it| (self.spelled(cx, it, normal), base));
            .map(|it| self.m.eval_in(cx.env, it))
            .open_some(ty, &[], usize::MAX)
            .reduce(|a, b| self.m.level_max(a, b));
            .then_some(ends)
            .unwrap_or(0) as u32
            .unwrap_or_default()
            .unwrap_or_else(|| self.m.quote(cx, v))
            [it, tc.m.force(it)].into_iter().find_map(|it| {
            _ => (self.decided(rest)?, DECIDED),
            _ => _ = self.constant(head)?,
            _ => None,
            binds,
            binds.push(dom);
            cx,
            cx.depth as usize,
            highest,
            its.subjects
            itself,
            let (f, [before @ .., last]) = terms.app(q)? else {
            let (head, args) = spine(self.m.terms, t);
            let (mut places, mut seen) = (vec![(whole, 0, true)], Set::default());
            let brings = its
            let head = self.m.force(it);
            let head = self.m.force(ty);
            let written = self.spelled(its.cx, it, normal);
            let x;
            match (0..kept.len()).find(|&n| of[n] == Some(true) && !kept[n]) {
            match self.m.terms.var(written).filter(|&x| depth - 1 - x >= base) {
            q = self.app(f, before);
            return if brings {
            return Leads::Aside;
            return Some(Vec::new());
            self.a_plain_path(cx, path)?,
            subjects,
            subjects.extend(
            subjects.extend([a, b]);
            subjects.extend(self.constant(head).iter().flat_map(|it| it.1.iter()));
            subjects.push(ty);
            t = match self.m.node(head) {
            tc.levels_at_the_head(&its).is_some_and(|all| {
            terms.var(*last).filter(|&x| level(x, 0, depth).is_none())?;
            ty = at;
            ty = path;
            ty = self.m.pi_cod(pi, x);
            View::Data(d, sort, _, args) if self.dec() == Some((d, sort)) => Some(args.get(0)),
            View::Ext(..) => (rest, 1),
            View::Pi(..) => (self.level_of(cx, rest).filter(|it| it.1 == 1)?.0, 2),
            View::Rigid(..) => {}
            View::Var(_) => return Some(Vec::new()),
            while let Some((place, above, mut alike)) = places.pop() {
            x.checked_sub(above)
            }
            }
            }
            } else if anew && !none_kept {
            } else {
            })
            })
            };
            };
            };
        &mut self,
        &mut self,
        (
        ((wholes, highest), pairs): (&Wholes, Option<Tm>),
        (all, depth): (Tm, u32),
        (m.conv_ty(depth, ty, again)
        (whole, its_depth): (Tm, u32),
        )
        );
        .then_some((ty, level))
        // a variable that the premise binds, and the pairs, stand for something only where nothing is kept
        // for each of them, whether it is a part, as written or else in head form
        [4, 2]
        base: u32,
        cx: Cx,
        for &it in &its.subjects {
        for of in found {
        if across { Leads::Across } else { Leads::Aside }
        if itself.is_none() || subjects.is_empty() {
        if itself.is_some() {
        if less {
        if let Some(path) = self
        let ((a, b, at), m, depth) = (
        let (again, pi) = self.term_pi(rest)?;
        let (base, its) = (cx.depth, self.statement(cx, premise, true));
        let (cx, x) = self.m.assume(cx, ty);
        let (cx, y) = self.m.assume(cx, again);
        let (ends, m) = (self.ends(ty)?, &mut *self.m);
        let (mut binds, mut subjects) = (Vec::new(), Vec::new());
        let (mut found, mut binds_one, mut anew, mut last) = (Vec::new(), false, false, None);
        let (mut kept, mut rest) = (vec![false; wholes.len()], Vec::new());
        let (path, i) = (m.force(ty), m.run_of(&[Val::dim(cx.depth)]));
        let (path, level) = match self.m.view(rest) {
        let (terms, mut q) = (self.m.terms, all);
        let (ty, pi) = self.term_pi(goal)?;
        let across = rest.is_empty()
        let all = [&wholes[..], pairs.as_slice()].concat();
        let at_i = m.family(path, i);
        let below = |of: &Vec<Option<bool>>| {
        let depth = its.cx.depth;
        let found = found
        let head = self.head_of(itself);
        let highest = self
        let its = self.statement(cx, goal, true);
        let itself = matches!((&its.subjects[..], its.itself), ([a], Some(b)) if *a == b);
        let itself = self.m.force(itself);
        let itself = subjects.is_empty().then_some(ty);
        let last = self.open_some(ty, &[], outer).1;
        let left = |n: usize| kept.get(n).map_or(none_kept, |kept| !kept);
        let less = kept.contains(&false) && rest.iter().all(below) && (none_kept || !binds_one);
        let level = |x: u32, above: u32, depth: u32| {
        let levels = self.m.levels_at(head);
        let no_higher = |tc: &mut Self| {
        let none_kept = !kept.contains(&true);
        let outer = self
        let pairs = pairs
        let part = |tc: &mut Self, it: Val| {
        let path = self.decided(ty)?;
        let rest = self.m.force(rest);
        let rest = self.m.pi_cod(pi, x);
        let rest = self.m.pi_cod(pi, y);
        let Some(found) = found.or_else(|| Some(vec![part(self, its.itself?)?])) else {
        let Some(itself) = its.itself else {
        let terms = self.m.terms;
        let ty = self.m.force(ty);
        let whole = |&it: &Val| {
        loop {
        loop {
        m.conv_ty(cx.depth as usize + 1, at_i, ends.2)
        match self.m.view(head) {
        match self.m.view(ty) {
        normal: bool,
        premise: Val,
        Read {
        self.a_plain_path(cx, path)
        self.level_of(cx, last)
        self.m.force(ty).tag() != Tag::Pi || self.level_of(cx, ty).is_some()
        self.m.meter.probe();
        self.normal(cx, v, Val::NONE, whole)
        Some(self.m.terms.levels(levels).to_vec())
        Some(self.sort_id(self.looks.prim()?.dec))
        while let Some((a, b, at)) = self.a_plain_path(cx, ty) {
        while let Some((dom, pi)) = self.term_pi(ty) {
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
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Leads {
    ) -> Option<bool> {
    /// `decisions`: a path that is decided speaks of what the path speaks of.
    /// `P`, if the type is `Dec P`.
    /// `pairs`: what stands for a record among the wholes, if the rule carries a statement along a retract.
    /// `T`, and 1 if the goal computes to `IsProp T`, 2 if to `IsSet T`, `DECIDED` if to `Discrete T`.
    /// A call of a definition that unfolds here, or what takes such a call apart, may drop what it holds.
    /// How many of the last of the `all` variables that the type binds are a level's own.
    /// None: it applies neither a constant nor a variable.
    /// part applied to such variables. Nothing is looked for inside a call that may compute.
    /// so too, but it binds a path's end in the place of what it drops
    /// The ends of a path over a line of types that does not vary.
    /// The level that the type says under all but its last `own` binders.
    /// the statement, if it is no path
    /// The type binds nothing but a level's own arguments.
    /// to another statement about just the same
    /// to less than the goal speaks of
    /// what stands beneath the paths, and their ends; or, if it is no path, its arguments, or itself if it has none
    /// Whether `all` is written in `whole`, and if so whether it is all of it. A variable from `base` on stands for any binder above the place, and `all` may be a
    /// With binders unnamed; `whole`: in normal form.
    Across,
    Anew,
    Aside,
    binds: Vec<Val>,
    Down,
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn bound_by_a_level(&mut self, cx: Cx, ty: Val, all: usize) -> u32 {
    fn bound_by_a_level(&mut self, cx: Cx, ty: Val, all: usize) -> u32;
    fn dec(&mut self) -> Option<(DataId, u32)> {
    fn dec(&mut self) -> Option<(DataId, u32)>;
    fn decided(&mut self, ty: Val) -> Option<Val> {
    fn decided(&mut self, ty: Val) -> Option<Val>;
    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn is_a_part(
    fn is_a_part(&mut self, _: (Tm, u32), _: (Tm, u32), base: u32) -> Option<bool>;
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool {
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool;
    fn leads(
    fn leads(&mut self, cx: Cx, _: (&Wholes, Option<Tm>), premise: Val, normal: bool) -> Leads;
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)> {
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)>;
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)> {
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)>;
    fn levels_at_the_head(&mut self, its: &Read) -> Option<Vec<Level>> {
    fn levels_at_the_head(&mut self, its: &Read) -> Option<Vec<Level>>;
    fn may_compute(&mut self, mut t: Tm) -> bool {
    fn may_compute(&mut self, t: Tm) -> bool;
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm {
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm;
    fn statement(&mut self, cx: Cx, ty: Val, decisions: bool) -> Read;
    fn statement(&mut self, mut cx: Cx, mut ty: Val, decisions: bool) -> Read {
    fn wholes(&mut self, cx: Cx, goal: Val, normal: bool) -> Wholes {
    fn wholes(&mut self, cx: Cx, goal: Val, normal: bool) -> Wholes;
    pub cx: Cx,
    pub itself: Option<Val>,
    pub subjects: Vec<Val>,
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
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a statement speaks of, and where a premise leads from its goal: the one question by which the search ends.
/// A statement, read under its binders and beneath its plain paths.
/// What `level_of` says of `Discrete T`. As for the levels 1 and 2, its lemma on retracts stands one place below.
/// What a goal speaks of, in head form, each with its depth; and the highest level at its head.
/// What a statement says of a type's level.
impl Leading for Tc<'_, '_> {
pub const DECIDED: u32 = 4;
pub enum Leads {
pub struct Read {
pub trait Leading {
pub type Wholes = (Vec<(Tm, u32)>, Option<Level>);
use antt_values::data::spine;
use antt_values::{Cx, DataId, Level, Node, Set, Tag, Tm, Val, View};
use crate::matcher::Frame;
use crate::tc::Tc;
}
}
}
}
