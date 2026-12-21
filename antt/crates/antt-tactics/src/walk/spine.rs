// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A head with its frames. Its places are the arguments, the prefixes (the head with its first so many frames), what the first eliminator or
//! projection waits on, and the cases of eliminators. In a `Way`, frame `k` is part `2k` and the prefix before it part `2k + 1`.

use super::told::{Head, Step};
use super::visit::{Is, Order, PASSED_CASES, Place, Role, Seeker, Walk};
use super::{IN_THE_CASES, Ty};
use crate::calls::Shown;
use crate::matcher::{Frame, Spine};
use crate::{Res, Tc};
use antt_values::value::{META, SYM};
use antt_values::{ConId, DefId, Kind, Node, Tag, Tm, Val, View};

/// A spine that is being visited.
pub(super) struct Chain {
    s: Spine,
    /// the types of the prefixes, as far as they have been asked for; `NONE` where unknown
    tys: Vec<Val>,
    /// what each frame holds, if that has changed: an argument, or an eliminator with its indices
    news: Vec<Option<Tm>>,
    /// the prefix of so many frames has been replaced by this
    front: Option<(usize, Tm)>,
    /// the arguments that are no places: index equations, and the indices that they name
    barred: Vec<bool>,
    /// the prefix of so many frames is entered as a place by itself, so the frames in it are not visited here
    waited: Option<usize>,
    /// eliminators that were visited and have not changed, at the numbers of their frames
    stay: Vec<Val>,
    /// of a long spine, once asked: the prefixes, but for those that end between two arguments
    fronts: Vec<Val>,
    /// so many frames belong to the head and are no places: a path constructor's parameters, and in a round all that stand over a blank
    own: usize,
}

/// From so many frames on, a spine is not gone down anew for each prefix.
const LONG: usize = 64;

/// The kind of the same constant where arguments are missing.
fn short_of_arguments(kind: Kind) -> Kind {
    match kind {
        Kind::Data => Kind::DataPart,
        Kind::Record => Kind::RecordPart,
        Kind::PathCon => Kind::PathConPart,
        part => part,
    }
}

impl Chain {
    /// As what the prefix of `k` frames is put to the seeker.
    fn next(&self, k: usize) -> Is {
        match self.s.frames[k] {
            Frame::App(_) => Is::Applied,
            Frame::ExtApp(_) => Is::AtDimensions,
            Frame::Proj(_) => Is::Projected,
            Frame::Elim(_) => Is::Eliminated,
        }
    }

    /// The prefix of `k` frames. A head that is not neutral holds the arguments itself, as its last parts.
    #[inline(never)]
    fn cut(&mut self, tc: &mut Tc, k: usize) -> Val {
        let (head, n) = (self.s.head, self.s.frames.len());
        if head.neutral() && n >= LONG && k < n {
            return self.front(tc, k);
        }
        if head.neutral() || k == n {
            return tc.cut(&self.s, k);
        }
        let (parts, kind) = (tc.m.parts(head), short_of_arguments(tc.m.kind(head)));
        let flags = head.flags() & (SYM | META);
        let front = parts.to(parts.len() - n + k).iter();
        tc.m.make(kind, Tag::Lam, tc.m.aux(head), flags, front)
    }

    /// The same of a long spine with a neutral head.
    fn front(&mut self, tc: &mut Tc, k: usize) -> Val {
        let (all, n) = (&self.s.frames, self.s.frames.len());
        let applied = |j: usize| matches!(all[j], Frame::App(_));
        let kept = |&j: &usize| j == 0 || j == n || !(applied(j - 1) && applied(j));
        let part = |whole, head, frames: &[Frame]| Spine {
            whole,
            head,
            frames: frames.to_vec(),
        };
        if self.fronts.is_empty() {
            let mut lower = part(self.s.whole, self.s.head, all);
            self.fronts = vec![lower.whole; n + 1];
            for j in (0..n).rev().filter(kept) {
                lower.whole = tc.cut(&lower, j);
                lower.frames.truncate(j);
                self.fronts[j] = lower.whole;
            }
        }
        if kept(&k) {
            return self.fronts[k];
        }
        let (from, to) = ((0..k).rfind(kept), (k..n).find(kept));
        let (from, to) = (from.unwrap_or(0), to.unwrap_or(n));
        let run = part(self.fronts[to], self.fronts[from], &all[from..to]);
        tc.cut(&run, k - from)
    }

    /// The type of the prefix of `k` frames, or `NONE`.
    #[inline(never)]
    fn type_at(&mut self, tc: &mut Tc, k: usize) -> Val {
        while self.tys.len() <= k {
            let Some(&before) = self.tys.last() else {
                let head = self.s.head;
                self.tys
                    .push(match tc.m.has_lenv(head) && !tc.m.is_closure(head) {
                        true => tc.m.function(head).0,
                        false => tc.m.type_of(head),
                    });
                continue;
            };
            let at = self.tys.len() - 1;
            let ty = match self.s.frames[at] {
                Frame::App(a) => match tc.m.force(before) {
                    pi if pi.tag() == Tag::Pi => tc.m.pi_cod(pi, a),
                    _ => Val::NONE,
                },
                Frame::Proj(label) => {
                    let (of, record) = (tc.m.force(before), self.cut(tc, at));
                    tc.m.field_by_name(of, record, label).unwrap_or(Val::NONE)
                }
                Frame::ExtApp(_) if before == Val::NONE => Val::NONE,
                Frame::Elim(whole) | Frame::ExtApp(whole) => tc.m.type_of(whole),
            };
            self.tys.push(ty);
        }
        self.tys[k]
    }

    /// The type of the argument in frame `k`, or `NONE`.
    fn domain(&mut self, tc: &mut Tc, k: usize) -> Val {
        let ty = self.type_at(tc, k);
        match tc.m.force(ty) {
            pi if pi.tag() == Tag::Pi => tc.m.pi_dom(pi),
            _ => Val::NONE,
        }
    }
}

impl<S: Seeker> Walk<'_, S> {
    /// A neutral, or a call that stays folded. The fields that η shows come first, then the spine, from which the unchanged fields project.
    #[inline(never)]
    pub(super) fn neutral(&mut self, tc: &mut Tc, p: &Place, shown: &Shown) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        // η looks into a stuck call, a match on a call that the computed reading shows, and what is no call. With `held`, a constant at arguments that does not unfold counts as a call that is not stuck.
        let shut = |tc: &mut Tc| {
            let head = tc.head_of(shown.v);
            matches!(tc.m.view(head), View::Rigid(_, _, args) if !args.is_empty())
        };
        let Some(s) = tc.spine(shown.v) else {
            return Ok(None);
        };
        let matched =
            self.reading.computed && s.frames.iter().any(|it| matches!(it, Frame::Elim(_)));
        let waits =
            shown.stuck || matched || shown.call.is_none() && !(self.reading.held && shut(tc));
        // (the computed reading also shows a stuck call with an elimination over it; the parts of that do not count as lying in its arguments)
        let applied = || s.frames.iter().all(|it| matches!(it, Frame::App(_)));
        let around = (shown.call).filter(|_| shown.stuck && (!self.reading.computed || applied()));
        self.around.extend(around.map(|it| DefId(tc.m.aux(it))));
        let fields = match waits {
            true => self.by_eta(tc, p, shown.v)?,
            false => None,
        };
        let mut chain = Box::new(self.chain(tc, s, shown.call.is_some()));
        self.along(tc, p, &mut chain)?;
        if around.is_some() {
            self.around.pop();
        }
        let new = self.relinked(tc, p, &mut chain);
        let Some(fields) = fields else { return Ok(new) };
        let whole = new.unwrap_or_else(|| self.keep(tc, p.cx, shown.v, p.ty));
        Ok(Some(super::eta::around(tc, p.cx, fields, whole)))
    }

    /// A type former, eliminator or path constructor, at all or some of its arguments.
    #[inline(never)]
    pub(super) fn constant(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let frames = tc.m.function(v).1.iter().map(Frame::App).collect();
        let (whole, head) = (v, v);
        let s = Spine {
            whole,
            head,
            frames,
        };
        let mut chain = Box::new(self.chain(tc, s, false));
        self.along(tc, p, &mut chain)?;
        Ok(self.relinked(tc, p, &mut chain))
    }

    /// The spine before its visit. The head and each frame cost a step here, visited or not.
    #[inline(never)]
    fn chain(&mut self, tc: &mut Tc, s: Spine, a_call: bool) -> Chain {
        let n = s.frames.len();
        for _ in 0..if n > 0 { n + 1 } else { 0 } {
            tc.spend(1);
            tc.m.deeper();
        }
        let mut barred = vec![false; n];
        for (k, &frame) in s.frames.iter().enumerate() {
            if let Frame::Elim(frame) = frame {
                let equations = tc.index_equations(frame, &s.frames[k + 1..]);
                (0..64.min(n - k - 1)).for_each(|j| barred[k + 1 + j] |= equations >> j & 1 == 1);
            }
        }
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::Proj(_));
        let first = s.frames.iter().position(waits);
        let own = match tc.m.kind(s.head) {
            Kind::Blank if S::ORDER == Order::Round => n,
            Kind::PathCon | Kind::PathConPart => {
                n.min(tc.m.con_of(ConId(tc.m.aux(s.head))).1.params.len())
            }
            _ => 0,
        };
        // What the first eliminator or projection waits on is entered in a round, and under a call that the computed reading shows, if its type is known.
        let whole = S::ORDER == Order::Round && own < n || a_call && self.reading.computed;
        let tys = Vec::from_iter(self.blind.contains(&s.head).then_some(Val::NONE));
        let mut it = Chain {
            s,
            tys,
            news: vec![None; n],
            front: None,
            barred,
            waited: None,
            stay: Vec::new(),
            fronts: Vec::new(),
            own,
        };
        it.waited = first.filter(|&k| whole && it.type_at(tc, k) != Val::NONE);
        it
    }

    /// Visits the places of the spine: first the inside of a stuck form of the cube at its head. Then, in `f a b`, a pattern meets `f a`, `f`, `a`, `b`.
    /// A term meets `b`, `f a`, `a`, `f`, and nothing within a prefix that it has replaced. A round meets `b`, `a`, then `f` and `f a`; it
    /// asks at no prefix that holds a changed frame, and at none once a prefix is replaced.
    fn along(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain) -> Res {
        tc.m.meter.probe();
        let (n, from) = (c.s.frames.len(), c.waited.unwrap_or(c.own));
        if c.waited.is_none() && c.s.head.neutral() {
            c.front = self.head_of_the_cube(tc, p, c.s.head)?.map(|t| (0, t));
        }
        match S::ORDER {
            Order::Pattern => {
                for k in (from..n).rev() {
                    self.prefix(tc, p, c, k)?;
                }
                for k in from..n {
                    self.frame(tc, p, c, k)?;
                }
            }
