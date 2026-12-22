





















                            let visited = c.stay.get(k).and_then(|it| it.some());
                            self.cases_kept(tc, p, frame, visited)
                        break;
                        false => tc.m.type_of(head),
                        None => {
                        self.prefix(tc, p, c, k)?;
                        self.prefix(tc, p, c, k)?;
                        Some(new) => new,
                        true => tc.m.function(head).0,
                        }
                    && let Some(ty) = c.type_at(tc, k).some()
                    .push(match tc.m.has_lenv(head) && !tc.m.is_closure(head) {
                    .push(Step::Argument(Head::Of(head), (k + 1 - c.own) as u32));
                    _ => Val::NONE,
                    c.front = Some((k + 1, t));
                    if c.front.is_none() {
                    if c.front.is_none() {
                    if c.front.is_some_and(|it| it.0 == k) {
                    let (of, record) = (tc.m.force(before), self.cut(tc, at));
                    let at = tc.m.terms.labels(labels).iter().position(|&it| it == label);
                    let cases = match c.news[k] {
                    let dims = tc.m.parts(frame).from(1).iter();
                    let dims = Vec::from_iter(dims.map(|r| tc.m.quote(p.cx, r)));
                    let dom = c.domain(tc, k);
                    let ty = self.keep(tc, p.cx, ty, Ty::Type);
                    pi if pi.tag() == Tag::Pi => tc.m.pi_cod(pi, a),
                    return Ok(());
                    return self.relinked(tc, p, c);
                    self.frame(tc, p, c, k)?;
                    self.frame(tc, p, c, k)?;
                    self.frame(tc, p, c, k)?;
                    self.keep_place(tc, p.cx, a, Ty::known(dom))
                    self.prefix(tc, p, c, k)?;
                    t = fields[at.expect("a field")];
                    t = tc.app(cases, &[t]);
                    t = tc.mk(Node::ExtApp(t, &dims));
                    t = tc.mk(Node::The(ty, t));
                    tc.m.field_by_name(of, record, label).unwrap_or(Val::NONE)
                    tc.m.view(sort),
                    View::Interval | View::CofSort | View::ProofSort(_)
                    }
                    }
                    }
                    });
                    };
                (0..64.min(n - k - 1)).for_each(|j| barred[k + 1 + j] |= equations >> j & 1 == 1);
                (k, self.front_kept(tc, p, c, k), false)
                ) {
                .push(Step::Applied(Head::Of(c.s.head), (k - c.own) as u32));
                .push(Step::Word("what an eliminator or a projection waits on"));
                _ => tc.m.elim_part(cases, Some(sort)),
                all += self.nodes(tc, (kid, depth + more), level);
                c.news[k] = self.enter(tc, &p.part(2 * k, a, Ty::known(dom)))?;
                c.s.whole.meta() || c.s.head.tag() == Tag::Var && c.type_at(tc, 0) == Val::NONE;
                c.stay.resize(c.s.frames.len(), Val::NONE);
                c.stay[k] = whole;
                continue;
                for k in (from..n).rev() {
                for k in (from..n).rev() {
                for k in (from..n).rev() {
                for k in from..changed.map_or(n, |it| it + 1) {
                for k in from..n {
                Frame::App(a) => args.push(c.news[k].unwrap_or_else(|| {
                Frame::App(a) => match tc.m.force(before) {
                Frame::Elim(frame) => {
                Frame::Elim(whole) | Frame::ExtApp(whole) => tc.m.type_of(whole),
                Frame::ExtApp(_) if before == Val::NONE => Val::NONE,
                Frame::ExtApp(frame) => {
                Frame::Proj(label) => t = tc.mk(Node::Proj(t, label)),
                Frame::Proj(label) => {
                if !tc.m.infers(t)
                if let (Frame::Proj(label), Node::Rec(labels, fields)) = (frame, tc.m.node(t)) {
                if matches!(
                let (outer, head) = (self.inside, c.s.head);
                let changed = c.news.iter().position(Option::is_some);
                let dom = c.domain(tc, k);
                let equations = tc.index_equations(frame, &s.frames[k + 1..]);
                let head = self.s.head;
                let k = first.max(c.own);
                let own = k < 64 && c.s.frames[..k].iter().all(|it| matches!(it, Frame::App(_)));
                let sort = tc.m.open(dom);
                lower.frames.truncate(j);
                lower.whole = tc.cut(&lower, j);
                n.min(tc.m.con_of(ConId(tc.m.aux(s.head))).1.params.len())
                S::is_waited_on(self, t);
                self.fronts[j] = lower.whole;
                self.inside = outer || own && S::goes_inside(self, tc, head, k);
                self.inside = outer;
                self.trail
                self.trail.pop();
                self.tys
                Some(it) if it.0 == sort => cases,
                t = tc.app(t, &std::mem::take(&mut args));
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
                })),
                },
            (None, None) => return None,
            (None, Some(first)) => {
            (Some((k, t)), _) => (k, t, true),
            // (with no indices, what `cases_kept` writes is a term of `whole`)
            _ => 0,
            _ => Val::NONE,
            _ => {}
            barred,
            c.front = self.head_of_the_cube(tc, p, c.s.head)?.map(|t| (0, t));
            changed = true;
            false => None,
            false => S::passes_a_front_by(self, tc, p.cx, v),
            for j in (0..n).rev().filter(kept) {
            Frame::App(_) => Is::Applied,
            Frame::App(a) if !c.barred[k] && !self.passes_by(tc, p.cx, a) => {
            Frame::Elim(_) => Is::Eliminated,
            Frame::Elim(frame) => c.news[k] = self.eliminator(tc, p, c, (frame, k))?,
            Frame::ExtApp(_) => Is::AtDimensions,
            Frame::Proj(_) => Is::Projected,
            frames,
            frames: frames.to_vec(),
            front: None,
            fronts: Vec::new(),
            head,
            head,
            here.role = Role::Waited;
            if !matches!(frame, Frame::App(_)) {
            if all <= IN_THE_CASES {
            if changed && matches!(frame, Frame::Proj(_) | Frame::Elim(_)) {
            if indices.is_empty() {
            if let Frame::Elim(frame) = frame {
            if S::ANNOTATES && k == from && !matches!(frame, Frame::Elim(_)) {
            Kind::Blank if S::ORDER == Order::Round => n,
            Kind::PathCon | Kind::PathConPart => {
            let all = tc.m.terms.sizes(t, IN_THE_CASES + 1).0;
            let at = self.tys.len() - 1;
            let cases = tc.m.cases_as_written(cases);
            let cases = tc.m.open(cases);
            let dom = c.domain(tc, j);
            let frame = c.s.frames[k];
            let Frame::App(a) = c.s.frames[j] else { break };
            let head = tc.head_of(shown.v);
            let may_be =
            let mut lower = part(self.s.whole, self.s.head, all);
            let Some(&before) = self.tys.last() else {
            let text = (tc.m.kind(cases) == Kind::Cases).then(|| tc.m.text_in(cases));
            let ty = match self.s.frames[at] {
            match frame {
            match text.and_then(|t| tc.m.terms.cases(t)) {
            matches!(tc.m.view(head), View::Rigid(_, _, args) if !args.is_empty())
            news: vec![None; n],
            Order::Pattern => {
            Order::Round => {
            Order::Term => {
            own,
            pi if pi.tag() == Tag::Pi => tc.m.pi_dom(pi),
            return all;
            return known;
            return Ok(());
            return Ok(());
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return self.front(tc, k);
            return self.fronts[k];
            return tc.cut(&self.s, k);
            s,
            S::leaves(self, tc, p.cx, it, cases);
            S::ORDER == Order::Term && may_be && c.type_at(tc, k) == Val::NONE
            self.around.pop();
            self.asks(tc, &here, v, is)?
            self.enter(tc, &here)?
            self.fronts = vec![lower.whole; n + 1];
            self.keep_place(tc, p.cx, a, Ty::known(dom));
            self.marks |= PASSED_CASES;
            self.nodes.insert((t, depth), all);
            self.reading.computed && s.frames.iter().any(|it| matches!(it, Frame::Elim(_)));
            self.trail
            self.trail
            self.tys.push(ty);
            shown.stuck || matched || shown.call.is_none() && !(self.reading.held && shut(tc));
            stay: Vec::new(),
            tc.m.deeper();
            tc.m.deeper();
            tc.spend(1);
            tc.spend(1);
            true => self.by_eta(tc, p, shown.v)?,
            true => self.passes_by(tc, p.cx, v),
            tys,
            unreachable!("an eliminator")
            waited: None,
            whole,
            whole,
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
        &mut self,
        (frame, k): (Val, usize),
        // (the computed reading also shows a stuck call with an elimination over it; the parts of that do not count as lying in its arguments)
        // (the search for a term counts a prefix of unknown type as untested, whether or not it would try it)
        // What the first eliminator or projection waits on is entered in a round, and under a call that the computed reading shows, if its type is known.
        // η looks into a stuck call, a match on a call that the computed reading shows, and what is no call. With `held`, a constant at arguments that does not unfold counts as a call that is not stuck.
        all
        c.front = new.map(|t| (k, t)).or(c.front);
        c: &mut Chain,
        for (k, &frame) in s.frames.iter().enumerate() {
        for (kid, more) in tc.m.terms.kids(t) {
        for _ in 0..if n > 0 { n + 1 } else { 0 } {
        for j in (c.own..k).rev() {
        for k in from..c.s.frames.len() {
        if !(tc.m.terms).mentions(t, depth - self.start.depth, depth - level) {
        if !self.cases {
        if ([cases].into_iter().chain(indices.iter())).all(|it| S::passes_by(self, tc, p.cx, it)) {
        if around.is_some() {
        if c.waited.is_none() && c.s.head.neutral() {
        if head.neutral() && n >= LONG && k < n {
        if head.neutral() || k == n {
        if kept(&k) {
        if let Some(&known) = self.nodes.get(&(t, depth)) {
        if let Some(it) = visited {
        if passes {
        if self.fronts.is_empty() {
        if self.stop || !(whole || S::tries(self, tc, is) || blind(tc, c)) {
        it
        it.waited = first.filter(|&k| whole && it.type_at(tc, k) != Val::NONE);
        Kind::Data => Kind::DataPart,
        Kind::PathCon => Kind::PathConPart,
        Kind::Record => Kind::RecordPart,
        let (all, n) = (&self.s.frames, self.s.frames.len());
        let (from, mut t, mut changed) = match (c.front, first) {
        let (from, to) = ((0..k).rfind(kept), (k..n).find(kept));
        let (from, to) = (from.unwrap_or(0), to.unwrap_or(n));
        let (head, n) = (self.s.head, self.s.frames.len());
        let (is, whole) = (c.next(k), c.waited == Some(k));
        let (n, from) = (c.s.frames.len(), c.waited.unwrap_or(c.own));
        let (parts, kind) = (tc.m.parts(head), short_of_arguments(tc.m.kind(head)));
        let (ty, args) = tc.m.function(whole);
        let (whole, head) = (v, v);
        let applied = |j: usize| matches!(all[j], Frame::App(_));
        let applied = || s.frames.iter().all(|it| matches!(it, Frame::App(_)));
        let around = (shown.call).filter(|_| shown.stuck && (!self.reading.computed || applied()));
        let blind = |tc: &mut Tc, c: &mut Chain| {
        let cases = tc.m.quote(p.cx, named);
        let fields = match waits {
        let first = c.news.iter().position(Option::is_some);
        let first = s.frames.iter().position(waits);
        let flags = head.flags() & (SYM | META);
        let frames = tc.m.function(v).1.iter().map(Frame::App).collect();
        let front = parts.to(parts.len() - n + k).iter();
        let here = p.part(2 * k, whole, Ty::known(tc.m.along(ty, args, false)));
        let indices = Vec::from_iter(indices.iter().map(kept));
        let kept = |&j: &usize| j == 0 || j == n || !(applied(j - 1) && applied(j));
        let kept = |x| self.keep(tc, p.cx, x, Ty::Unknown);
        let matched =
        let mut all = 1;
        let mut args = Vec::new();
        let mut barred = vec![false; n];
        let mut chain = Box::new(self.chain(tc, s, false));
        let mut chain = Box::new(self.chain(tc, s, shown.call.is_some()));
        let mut here = p.part(2 * k + 1, v, ty);
        let mut it = Chain {
        let n = s.frames.len();
        let named = tc.cases_by_name(frame).unwrap_or_else(|| {
        let new = if whole {
        let new = self.relinked(tc, p, &mut chain);
        let own = match tc.m.kind(s.head) {
        let part = |whole, head, frames: &[Frame]| Spine {
        let passes = match whole {
        let run = part(self.fronts[to], self.fronts[from], &all[from..to]);
        let s = Spine {
        let shut = |tc: &mut Tc| {
        let Some(fields) = fields else { return Ok(new) };
        let Some(new) = self.part(tc, Step::Word("an eliminator's cases"), &here)? else {
        let Some(s) = tc.spine(shown.v) else {
        let ty = self.type_at(tc, k);
        let ty = Ty::known(c.type_at(tc, k));
        let tys = Vec::from_iter(self.blind.contains(&s.head).then_some(Val::NONE));
        let v = c.cut(tc, k);
        let v = c.cut(tc, k);
        let View::Elim(_, _, cases, indices) = tc.m.view(frame) else {
        let View::Elim(sort, _, cases, indices) = tc.m.view(frame) else {
        let waits =
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::Proj(_));
        let whole = new.unwrap_or_else(|| self.keep(tc, p.cx, shown.v, p.ty));
        let whole = S::ORDER == Order::Round && own < n || a_call && self.reading.computed;
        let whole = tc.m.elim_whole(frame, 0);
        match c.s.frames[k] {
        match S::ORDER {
        match self.s.frames[k] {
        match tc.m.force(ty) {
        Ok(())
        Ok(())
        Ok(())
        Ok(self.relinked(tc, p, &mut chain))
        Ok(Some(new))
        Ok(Some(super::eta::around(tc, p.cx, fields, whole)))
        p: &Place,
        part => part,
        S::writes_cases(self, tc, p.cx, new)?;
        self.along(tc, p, &mut chain)?;
        self.along(tc, p, &mut chain)?;
        self.around.extend(around.map(|it| DefId(tc.m.aux(it))));
        self.keep(tc, p.cx, v, Ty::Unknown)
        self.nodes(tc, it, level) > IN_THE_CASES
        self.nodes.insert((t, depth), all);
        self.trail.pop();
        self.tys[k]
        Some(tc.app(t, &args))
        tc.app(cases, &indices)
        tc.cut(&run, k - from)
        tc.m.make(kind, Tag::Lam, tc.m.aux(head), flags, front)
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc: &mut Tc,
        while self.tys.len() <= k {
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
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Res<Option<Tm>> {
    /// A neutral, or a call that stays folded. The fields that η shows come first, then the spine, from which the unchanged fields project.
    /// A term meets `b`, `f a`, `a`, `f`, and nothing within a prefix that it has replaced. A round meets `b`, `a`, then `f` and `f a`; it
    /// A type former, eliminator or path constructor, at all or some of its arguments.
    /// and another introduction that comes under an application, projection or path application gets its type, which the kernel cannot infer.
    /// As what the prefix of `k` frames is put to the seeker.
    /// asks at no prefix that holds a changed frame, and at none once a prefix is replaced.
    /// eliminators that were visited and have not changed, at the numbers of their frames
    /// Motives, cases and indices of the frame count as a single place, which only a reading of cases enters. Gives their new term, if any.
    /// number of its frame, from 1, without the frames that belong to the head.
    /// of a long spine, once asked: the prefixes, but for those that end between two arguments
    /// so many frames belong to the head and are no places: a path constructor's parameters, and in a round all that stand over a blank
    /// that are left alone.
    /// the arguments that are no places: index equations, and the indices that they name
    /// The head with its first `k` frames, read as one value, so that it has the name of the `let` that it is. Its last arguments are places
    /// The prefix of `k` frames. A head that is not neutral holds the arguments itself, as its last parts.
    /// The prefix of `k` frames. It is put to the seeker and not entered, unless it is what is waited on.
    /// the prefix of so many frames has been replaced by this
    /// the prefix of so many frames is entered as a place by itself, so the frames in it are not visited here
    /// The same of a long spine with a neutral head.
    /// The spine before its visit. The head and each frame cost a step here, visited or not.
    /// The spine written anew, if something in it has changed. With `ANNOTATES`, a record literal that comes under a projection gives the field,
    /// The type of the argument in frame `k`, or `NONE`.
    /// The type of the prefix of `k` frames, or `NONE`.
    /// the types of the prefixes, as far as they have been asked for; `NONE` where unknown
    /// The unchanged eliminator of a frame, to be applied to what it takes apart: by its name if it has one, else with its cases as their text.
    /// Visits the places of the spine: first the inside of a stuck form of the cube at its head. Then, in `f a b`, a pattern meets `f a`, `f`, `a`, `b`.
    /// walk's first context from `level` on. Such a part counts as a graph, the rest as a tree.
    /// what each frame holds, if that has changed: an argument, or an eliminator with its indices
    /// What frame `k` holds: an argument that is no dimension, face or proof of a face, or an eliminator's cases. An argument is told by the
    /// Whether changed cases, a term at the given depth, have more than `IN_THE_CASES` nodes. A part is untouched if it names no variable of the
    barred: Vec<bool>,
    fn along(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain) -> Res {
    fn cases_kept(&mut self, tc: &mut Tc, p: &Place, frame: Val, visited: Option<Val>) -> Tm {
    fn chain(&mut self, tc: &mut Tc, s: Spine, a_call: bool) -> Chain {
    fn cut(&mut self, tc: &mut Tc, k: usize) -> Val {
    fn domain(&mut self, tc: &mut Tc, k: usize) -> Val {
    fn eliminator(
    fn frame(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Res {
    fn front(&mut self, tc: &mut Tc, k: usize) -> Val {
    fn front_kept(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Tm {
    fn next(&self, k: usize) -> Is {
    fn nodes(&mut self, tc: &mut Tc, (t, depth): (Tm, u32), level: u32) -> u64 {
    fn prefix(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Res {
    fn relinked(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain) -> Option<Tm> {
    fn type_at(&mut self, tc: &mut Tc, k: usize) -> Val {
    front: Option<(usize, Tm)>,
    fronts: Vec<Val>,
    match kind {
    news: Vec<Option<Tm>>,
    own: usize,
    pub fn is_too_large(&mut self, tc: &mut Tc, it: (Tm, u32), level: u32) -> bool {
    pub(super) fn constant(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    pub(super) fn neutral(&mut self, tc: &mut Tc, p: &Place, shown: &Shown) -> Res<Option<Tm>> {
    s: Spine,
    stay: Vec<Val>,
    tys: Vec<Val>,
    waited: Option<usize>,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A head with its frames. Its places are the arguments, the prefixes (the head with its first so many frames), what the first eliminator or
//! projection waits on, and the cases of eliminators. In a `Way`, frame `k` is part `2k` and the prefix before it part `2k + 1`.
/// A spine that is being visited.
/// From so many frames on, a spine is not gone down anew for each prefix.
/// The kind of the same constant where arguments are missing.
const LONG: usize = 64;
fn short_of_arguments(kind: Kind) -> Kind {
impl Chain {
impl<S: Seeker> Walk<'_, S> {
pub(super) struct Chain {
use antt_values::value::{META, SYM};
use antt_values::{ConId, DefId, Kind, Node, Tag, Tm, Val, View};
use crate::calls::Shown;
use crate::matcher::{Frame, Spine};
use crate::{Res, Tc};
use super::told::{Head, Step};
use super::visit::{Is, Order, PASSED_CASES, Place, Role, Seeker, Walk};
use super::{IN_THE_CASES, Ty};
}
}
}
}
