// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a statement speaks of, and where a premise leads from its goal: the one question by which the search ends.

use crate::matcher::Frame;
use crate::tc::Tc;
use antt_values::data::spine;
use antt_values::{Cx, DataId, Level, Node, Set, Tag, Tm, Val, View};

/// What `level_of` says of `Discrete T`. As for the levels 1 and 2, its lemma on retracts stands one place below.
pub const DECIDED: u32 = 4;

/// A statement, read under its binders and beneath its plain paths.
pub struct Read {
    pub cx: Cx,
    binds: Vec<Val>,
    /// what stands beneath the paths, and their ends; or, if it is no path, its arguments, or itself if it has none
    pub subjects: Vec<Val>,
    /// the statement, if it is no path
    pub itself: Option<Val>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Leads {
    /// to less than the goal speaks of
    Down,
    /// so too, but it binds a path's end in the place of what it drops
    Anew,
    /// to another statement about just the same
    Across,
    Aside,
}

/// What a goal speaks of, in head form, each with its depth; and the highest level at its head.
pub type Wholes = (Vec<(Tm, u32)>, Option<Level>);

/// What a statement says of a type's level.
pub trait Leading {
    fn dec(&mut self) -> Option<(DataId, u32)>;
    fn decided(&mut self, ty: Val) -> Option<Val>;
    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)>;
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)>;
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool;
    fn statement(&mut self, cx: Cx, ty: Val, decisions: bool) -> Read;
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm;
    fn may_compute(&mut self, t: Tm) -> bool;
    fn is_a_part(&mut self, _: (Tm, u32), _: (Tm, u32), base: u32) -> Option<bool>;
    fn levels_at_the_head(&mut self, its: &Read) -> Option<Vec<Level>>;
    fn wholes(&mut self, cx: Cx, goal: Val, normal: bool) -> Wholes;
    fn bound_by_a_level(&mut self, cx: Cx, ty: Val, all: usize) -> u32;
    fn leads(&mut self, cx: Cx, _: (&Wholes, Option<Tm>), premise: Val, normal: bool) -> Leads;
}

impl Leading for Tc<'_, '_> {
    fn dec(&mut self) -> Option<(DataId, u32)> {
        Some(self.sort_id(self.looks.prim()?.dec))
    }

    /// `P`, if the type is `Dec P`.
    fn decided(&mut self, ty: Val) -> Option<Val> {
        let ty = self.m.force(ty);
        match self.m.view(ty) {
            View::Data(d, sort, _, args) if self.dec() == Some((d, sort)) => Some(args.get(0)),
            _ => None,
        }
    }

    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
        let path = self.decided(ty)?;
        self.a_plain_path(cx, path)
    }

    /// The ends of a path over a line of types that does not vary.
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
        let (ends, m) = (self.ends(ty)?, &mut *self.m);
        let (path, i) = (m.force(ty), m.run_of(&[Val::dim(cx.depth)]));
        let at_i = m.family(path, i);
        m.conv_ty(cx.depth as usize + 1, at_i, ends.2)
            .then_some(ends)
    }

    /// `T`, and 1 if the goal computes to `IsProp T`, 2 if to `IsSet T`, `DECIDED` if to `Discrete T`.
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)> {
        self.m.meter.probe();
        let (ty, pi) = self.term_pi(goal)?;
        let (cx, x) = self.m.assume(cx, ty);
        let rest = self.m.pi_cod(pi, x);
        let (again, pi) = self.term_pi(rest)?;
        let (cx, y) = self.m.assume(cx, again);
        let rest = self.m.pi_cod(pi, y);
        let rest = self.m.force(rest);
        let (path, level) = match self.m.view(rest) {
            View::Ext(..) => (rest, 1),
            View::Pi(..) => (self.level_of(cx, rest).filter(|it| it.1 == 1)?.0, 2),
            _ => (self.decided(rest)?, DECIDED),
        };
        let ((a, b, at), m, depth) = (
            self.a_plain_path(cx, path)?,
            &mut *self.m,
            cx.depth as usize,
        );
        (m.conv_ty(depth, ty, again)
            && m.conv_ty(depth, ty, at)
            && m.conv(depth, ty, a, x)
            && m.conv(depth, ty, b, y))
        .then_some((ty, level))
    }

    /// The level that the type says under all but its last `own` binders.
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)> {
        let outer = self
            .open_some(ty, &[], usize::MAX)
            .0
            .len()
            .checked_sub(own)?;
        let last = self.open_some(ty, &[], outer).1;
        self.level_of(cx, last)
    }

    /// The type binds nothing but a level's own arguments.
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool {
        self.m.force(ty).tag() != Tag::Pi || self.level_of(cx, ty).is_some()
    }

    /// `decisions`: a path that is decided speaks of what the path speaks of.
    fn statement(&mut self, mut cx: Cx, mut ty: Val, decisions: bool) -> Read {
        let (mut binds, mut subjects) = (Vec::new(), Vec::new());
        while let Some((dom, pi)) = self.term_pi(ty) {
            let x;
            (cx, x) = self.m.assume(cx, dom);
            ty = self.m.pi_cod(pi, x);
            binds.push(dom);
        }
        if let Some(path) = self
            .decided(ty)
            .filter(|&path| decisions && self.a_plain_path(cx, path).is_some())
        {
            ty = path;
        }
        while let Some((a, b, at)) = self.a_plain_path(cx, ty) {
            subjects.extend([a, b]);
            ty = at;
        }
        let itself = subjects.is_empty().then_some(ty);
        if itself.is_some() {
            let head = self.m.force(ty);
            subjects.extend(self.constant(head).iter().flat_map(|it| it.1.iter()));
            subjects.extend(
                self.spine(head)
                    .iter()
                    .filter(|it| it.frames.iter().all(|f| matches!(f, Frame::App(_))))
                    .flat_map(|it| it.arguments()),
            );
        }
        if itself.is_none() || subjects.is_empty() {
            subjects.push(ty);
        }
        Read {
            cx,
            binds,
            subjects,
            itself,
        }
    }

    /// With binders unnamed; `whole`: in normal form.
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm {
        self.normal(cx, v, Val::NONE, whole)
            .unwrap_or_else(|| self.m.quote(cx, v))
    }

    /// A call of a definition that unfolds here, or what takes such a call apart, may drop what it holds.
    fn may_compute(&mut self, mut t: Tm) -> bool {
        loop {
            let (head, args) = spine(self.m.terms, t);
            t = match self.m.node(head) {
                Node::Def(..) => {
                    let v = self.m.eval_in(self.cx.env, head);
                    return !self.m.force(v).stuck();
                }
                Node::Blank(_) => return true,
                Node::Proj(of, _) | Node::OutS(of) | Node::ExtApp(of, _) => of,
                Node::Elim(.., shared, indices)
                    if let Some(&on) = args.get((shared + indices) as usize) =>
                {
                    on
                }
                _ => return false,
            };
        }
    }

