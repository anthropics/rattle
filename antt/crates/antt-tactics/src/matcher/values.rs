// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values taken apart.

use super::{Frame, Key, Spine};
use crate::tc::{RIGID, Tc};
use antt_values::{BlankId, DefId, Kind, Map, Node, Open, Run, Set, Tag, Tm, Val, View};

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// of values under many frames, their heads, each with [`Tc::moves_in`] at its finding
    heads: Map<Val, (Val, u32)>,
}

/// Under more frames than these a head is kept.
const FEW: usize = 3;
/// The steps in which a closed value has to show its constructor.
const TO_SHOW: u64 = 16;

impl Spine {
    /// The arguments of all applications, in order.
    pub fn arguments(&self) -> impl Iterator<Item = Val> {
        self.frames.iter().filter_map(|it| match *it {
            Frame::App(x) => Some(x),
            _ => None,
        })
    }
}

impl<'h> Tc<'_, 'h> {
    /// What was found of the value holds until this changes.
    pub(super) fn moves_in(&self, v: Val) -> u32 {
        if v.meta() { self.m.moves() } else { 0 }
    }

    /// An application, projection, elimination or path application of part 0. The other eliminations of the cube are heads.
    pub(super) fn is_a_frame(&self, v: Val) -> bool {
        v.neutral()
            && matches!(
                self.m.kind(v),
                Kind::App | Kind::Proj | Kind::ExtApp | Kind::Elim
            )
    }

    /// What lies under all frames of an opened value; a call's node counts as a head. It is asked very often, also of values with thousands of frames.
    pub fn head_of(&mut self, whole: Val) -> Val {
        let mut v = whole;
        for _ in 0..FEW {
            if !self.is_a_frame(v) {
                return v;
            }
            self.m.tick();
            v = self.m.below(v);
        }
        if self.is_a_frame(v) {
            self.far_head(whole, v)
        } else {
            v
        }
    }

    /// The same, from the frame `v` on. It is kept until a blank is solved on which it may turn.
    #[cold]
    fn far_head(&mut self, whole: Val, mut v: Val) -> Val {
        let now = self.moves_in(whole);
        if let Some(&(head, at)) = self.matcher.values.heads.get(&whole)
            && at == now
        {
            return head;
        }
        while self.is_a_frame(v) {
            self.m.tick();
            v = self.m.below(v);
        }
        if self.matcher.values.heads.insert(whole, (v, now)).is_none() {
            self.m.holds_beside(size_of::<(Val, Val, u32)>());
        }
        v
    }

    /// Of a folded value that can still compute: the definition at its head.
    pub fn called(&mut self, v: Val) -> Option<DefId> {
        let head = v.waits().then(|| self.head_of(v))?;
        (head.tag() == Tag::Call).then(|| DefId(self.m.aux(head)))
    }

    /// `Val::stuck`, but false of a stuck `hcom` with no frame on it.
    pub fn is_stuck(&self, v: Val) -> bool {
        v.stuck() && self.m.kind(v) != Kind::StuckHCom
    }

    /// Whether a head form stands on a blank. An operation or a form of the cube that waits for one does not count.
    pub fn undetermined(&mut self, v: Val) -> bool {
        v.stale() && {
            let head = self.head_of(v);
            self.m.kind(head) == Kind::Blank
        }
    }

    /// `None` if the value, folded or forced, is not neutral. It takes no step: whoever goes through the frames pays for them.
    pub fn spine(&mut self, v: Val) -> Option<Spine> {
        v.neutral().then_some(())?;
        let (mut head, mut frames) = (v, Vec::new());
        loop {
            match self.m.view(head) {
                View::App(_, args) | View::Call(.., args) | View::Rigid(.., args) => {
                    frames.extend(args.iter().rev().map(Frame::App));
                }
                View::Proj(_, label) => frames.push(Frame::Proj(label)),
                View::ExtApp(..) => frames.push(Frame::ExtApp(head)),
                View::Elim(..) => frames.push(Frame::Elim(head)),
                _ => {}
            }
            if !self.is_a_frame(head) {
                break;
            }
            head = self.m.below(head);
        }
        frames.reverse();
        Some(Spine {
            whole: v,
            head,
            frames,
        })
    }

    /// The head with its first `n` frames; the whole if it has no more.
    pub fn cut(&mut self, s: &Spine, n: usize) -> Val {
        let Some(mut left) = s.frames.len().checked_sub(n).filter(|&it| it > 0) else {
            return s.whole;
        };
        let mut v = s.whole;
        loop {
            match self.m.view(v) {
                View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
                    return self.m.call(d, lv, args.to(args.len() - left));
                }
                View::App(f, args) if args.len() > left => {
                    let f = self.m.open(f);
                    return self.m.apps(f, args.to(args.len() - left).iter());
                }
                View::App(_, args) => left -= args.len(),
                _ => left -= 1,
            }
            v = self.m.below(v);
            if left == 0 {
                return v;
            }
        }
    }

    /// The key of a blank or a rigid variable.
    pub fn key_of(&self, head: Val) -> Option<Key> {
        match self.m.kind_of(head)? {
            Kind::Blank => Some(Key::Blank(BlankId(self.m.aux(head)))),
            Kind::Var if self.m.aux(head) >= RIGID => Some(Key::Rigid(self.m.aux(head))),
            _ => None,
        }
    }

    /// Whether one of these variables stands in the value as it is written.
    pub(super) fn names_one_of(&mut self, v: Val, keys: &[Key]) -> bool {
        let (mut work, mut seen) = (
            Vec::from_iter((!keys.is_empty()).then_some(v)),
            Set::default(),
        );
        while let Some(v) = work.pop() {
            let v = self.m.peek(v);
            if !(self.m.open_in(v) == Open::Terms || self.names_a_rigid(v)) || !seen.insert(v) {
                continue;
            }
            self.m.deeper();
            let mut named = Vec::new();
