




























                        (tc.m.only_element(depth, of).is_none()).then_some((label, of))
                        let of = tc.m.field_type(ty, a, k);
                        return Ends::Anything;
                        return Ends::Anything;
                    (a, ty) = (tc.m.proj(a, label), of);
                    (a, ty, depth) = (tc.m.app(a, x), tc.m.pi_cod(ty, x), depth + 1);
                    if class == Entry::Proof {
                    let (class, x) = tc.m.variable(depth, dom);
                    let dom = tc.m.force(dom);
                    let dom = tc.m.pi_dom(ty);
                    let labels = tc.m.terms.labels(tc.m.labels(ty));
                    let Some((label, of)) = labels.iter().enumerate().find_map(tells) else {
                    let tells = |(k, &label)| {
                    taken.push(Frame::App(x));
                    taken.push(Frame::Proj(label));
                    | (Is::AtDimensions, View::Ext(..))
                    | (Is::Eliminated, View::Data(..))
                    | (Is::Projected, View::RecTy(..) | View::Record(..))
                    }
                    };
                    };
                (is, tc.m.view(ty)),
                (Is::Applied, View::Pi(..))
                .0,
                .frames
                .ok()?
                .split_at(it.frames.len().checked_sub(taken.len())?);
                _ => return Ends::Anything,
                _ if ty.stuck() => break,
                Ok(plain)
                plain.cut = !matches!(last, Some(Ok(_)));
                return false;
                View::Data(..) | View::Type(_) => break,
                View::Pi(..) => {
                View::RecTy(..) | View::Record(..) => {
                w.s.out.in_a_whole_record = Some(w.told(tc, p.cx));
                }
                }
            )
            ..Found::default()
            ..w.s.out
            a: target.a,
            apart: self.start.depth > self.root.depth + 1,
            body,
            by_arguments: w.s.turns.by_arguments,
            by_clauses: true,
            by_eta: target.only != Some(Turn::Whole),
            calls_around: usize::MAX,
            computed: how == How::Computed,
            count: w.count,
            dear: Set::default(),
            ends: Map::default(),
            exposed: w.exposed,
            false => tc.shown(v, w.reading),
            fields: front.map_or(Vec::new(), Ends::last_fields),
            frames: front.map(|it| it.len() as u32),
            held: target.held,
            if !typed_by_itself(tc, v) {
            if w.s.out.in_a_whole_record.is_none() {
            kept: w.kept,
            last => {
            left: Vec::new(),
            let (front, rest) = it
            let code = "rw-cases-are-too-large";
            let here = w.told(tc, cx);
            let no = No::new(Refusal::TacticRefused, Class::BoundMet, code, tc.at);
            let v = tc.fold(p.v);
            level: self.root.depth,
            match tc.m.view(ty) {
            needs: Needs::of(tc, &self),
            opened: self.opened,
            out,
            out: Counted::default(),
            passes: true,
            reach: Reach::default(),
            rest.iter().zip(&taken).all(alike).then_some(front)
            return Ends::Anything;
            return Err(no.with("nodes", Part::Number(IN_THE_CASES.into())));
            return Ok(first);
            return Ok(None);
            return Ok(plain);
            return Ok(self.read(tc, How::Plain)?.0);
            return tc.m.force(own).as_universe().is_some() && tc.m.conv_ty(depth, v, self.a);
            round: false,
            skipped: w.skipped,
            Some(Ok((last, _))) if last.body.is_some() => Ok(last),
            tc.a_look(IN_THE_CASES, |tc| self.read(tc, How::Plain))?
            tc.m.holds_beside(2 * size_of::<((Tm, u32), Val)>());
            tc.matcher.cut_short.set(true);
            tc.unchanged.insert(t, v);
            tc.var(p.cx, w.s.level + w.count.min(last.into()) as u32),
            Term::is_in_a_record(w);
            Term::is_in_a_record(w);
            Term::tells(w, tc, p.cx);
            Term::tells(w, tc, p.cx);
            true => tc.as_written(v),
            turns: Turns::new(tc, target.only, x),
            ty = tc.m.force(ty);
            ty: target.ty,
            types: Map::default(),
            untyped: w.untyped,
            w.s.dear.insert(v);
            w.s.left.push(((t, cx.depth), v));
            w.s.out.occurrences.push(here);
            w.s.passes &= (w.s.needs.borrow_mut()).stand_under(tc, (w.s.a, w.s.ty));
            w.trail.pop();
            w.trail.push(Step::Again(seen.count));
            |it: (&Frame, &Frame)| matches!(it, (Frame::App(_), Frame::App(_))) || it.0 == it.1;
            || matches!(
            || w.s.turns.passes_by(tc, v)
            }
            }
            }
            }
        (!w.s.apart || new.is_none()).then_some((itself, by_eta, p.ty))
        (w.s.a, w.s.ty) = (tc.m.subst(outer.0, s), tc.m.subst(outer.1, s));
        (w.s.a, w.s.ty, w.s.passes) = outer;
        (w.s.by_eta && !w.s.turns.reads_as_written()).then_some(())?;
        )
        ))
        *types.or_insert_with(|| tc.m.conv_ty(depth, ty, own)) && tc.m.conv(depth, own, v, self.a)
        // (a value that was computed under a face is wrong outside it)
        // (an argument may be the variable up to conversion)
        // (as written, another writing of its type may show the term)
        // (with `apart` another place of a changed value gets other variables)
        // (with `apart` occurrence k has variable k, and those past the last share it; else `last` is 0)
        all.extend(around.filter(|d| !all.contains(d)));
        before: usize,
        done
        Ends::Fields {
        for (t, v) in w.s.left.drain(..).filter(|_| body.is_some()) {
        if (spine.as_ref()).is_some_and(|it| tc.m.kind(it.head) == Kind::Blank) {
        if (w.s.a, w.s.ty) != (outer.0, outer.1) {
        if as_written && !turns::are_written_alike(w, tc, p.cx, v, a) || !w.s.occurs(tc, p, v) {
        if first.body.is_some() || self.target.only.is_some() {
        if is == Is::Field {
        if plain.body.is_some() || !passed {
        if seen.own.0 {
        if seen.own.1 {
        if self.target.held {
        if steps >= DEAR {
        if w.is_too_large(tc, (t, cx.depth), w.s.level) {
        if w.s.out.occurrences.len() < TOLD {
        if w.s.turns.reads_as_written() && seen.new.is_none() && seen.own.2 != p.ty {
        if worth && here && tc.holds_in_the_call(cx, (t, v), &mut w.s.reach) {
        let (a, as_written) = (w.s.a, w.s.turns.reads_as_written());
        let (around, all) = (w.around.last(), &mut w.s.out.kept_around_a_record);
        let (depth, own) = (p.cx.depth as usize, self.ty);
        let (mut plain, passed) = self.read(tc, How::Plain)?;
        let (target, x) = (self.target, tc.m.value_at(self.start, self.root.depth));
        let a = tc.m.force(a);
        let alike =
        let body = super::telling_what_is_open(tc, &mut w, self.goal)?;
        let by_eta = w.s.calls_around == w.around.len();
        let done = work(w, tc);
        let find = || Rc::new(Term::ends(tc, w.start.depth, it));
        let first = self.read(tc, How::Computed)?.0;
        let found = Found {
        let front = (spine.as_ref()).and_then(|it| {
        let here = w.face.outer == 0 && !(w.plain || w.s.apart);
        let it = (w.s.a, w.s.ty);
        let itself = new.is_some_and(|t| t == tc.var(p.cx, w.s.level));
        let last = w.start.depth - 1 - w.s.level;
        let mut taken = Vec::new();
        let mut w = Walk::new(term, self.start, reading, (how != How::Plain, target.plain));
        let out = Counted {
        let outer = (w.s.a, w.s.ty, w.s.passes);
        let reading = Reading {
        let spine = a.stuck().then(|| tc.spine(a)).flatten();
        let term = Term {
        let ty = tc.m.force(w.s.ty);
        let Ty::Of(ty) = p.ty else {
        let types = self.types.entry((ty, own));
        let worth = v.meta() || w.s.dear.contains(&v);
        loop {
        match tc.within(IN_THE_CASES, |tc| self.read(tc, How::PlainWithCases)) {
        new: Option<Tm>,
        Ok(())
        Ok((found, w.marks & PASSED_CASES != 0))
        Ok(match w.s.turns.reads_as_written() {
        Ok(Some(
        p: &Place,
        s: Subst,
        Some(
        Some(w.s.ends.entry(it).or_insert_with(find).clone())
        std::mem::replace(&mut w.s.calls_around, usize::MAX)
        tc.spend(1);
        tc.undetermined(ty)
        tc: &mut Tc,
        tc: &mut Tc,
        Term::tells(w, tc, p.cx);
        true
        turns::anew(w, tc, p, v)
        w.count = w.count.saturating_add(1);
        w.face.outer << 2 | u32::from(w.opened) << 1 | u32::from(w.s.turns.mark())
        w.s.calls_around = w.s.calls_around.min(before);
        w.s.calls_around = w.s.calls_around.min(w.around.len());
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, p.v, p.ty)
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, v, Ty::Unknown)
        w.s.turns.reads_as_written()
        w: &mut Walk<'x, Self>,
        w: &mut Walk<Self>,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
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
        } else if seen.count > 0 {
        })
        });
        };
        };
        };
        };
        };
    ) -> Option<Self::Kept> {
    ) -> T {
    /// `needs` may be used under the faces around the place in hand
    /// each occurrence has a variable of its own, from the next level on
    /// fields of stuck records are places
    /// In which fields of a stuck record the term may lie. It is applied and projected down to a type without η: there a field of a stuck
    /// in which fields the term may lie, for each value that faces have made of it
    /// Only the last reading has a bound. If it is cut or refused, the plain one's account stands and says so.
    /// the fewest stuck calls around an occurrence that η has shown in the value in hand; `usize::MAX` if there is none
    /// the level of the motive's variable
    /// the term and its type, under the faces around the place in hand
    /// The term's type has to admit the frame that comes next.
    /// The types are compared first, since conversion at a type may be asked only of values that have it.
    /// the value itself is an occurrence; η has shown one outside all stuck calls in the value; the type of the place
    /// unchanged parts that [`Tc::left`] need not evaluate again: the term at its depth, and the value
    /// value equals only what is stuck and ends in the same projections.
    /// values whose visit was dear and changed nothing
    /// What the reading finds, and whether it left the cases of an eliminator unvisited.
    /// whether a place's type converts with the term's, as faces have made that
    /// η has shown an occurrence here.
    apart: bool,
    by_eta: bool,
    calls_around: usize,
    Computed,
    const ORDER: Order = Order::Term;
    dear: Set<Val>,
    ends: Map<(Val, Val), Rc<Ends>>,
    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Self::Kept>) -> bool {
    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
    fn ends(tc: &mut Tc, mut depth: u32, (mut a, mut ty): (Val, Val)) -> Ends {
    fn ends(w: &mut Walk<Self>, tc: &mut Tc) -> Option<Rc<Ends>> {
    fn face(w: &Walk<Self>) -> u32 {
    fn gauge(w: &mut Walk<Self>, _: &mut Tc) -> usize {
    fn is_in_a_record(w: &mut Walk<Self>) {
    fn keeps(
    fn leaves(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val, t: Tm) {
    fn occurs(&mut self, tc: &mut Tc, p: &Place, v: Val) -> bool {
    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place) -> bool {
    fn read(self, tc: &mut Tc, how: How) -> Res<(Found, bool)> {
    fn reads_functions_alike(w: &Walk<Self>) -> bool {
    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
    fn tells(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx) {
    fn took(w: &mut Walk<Self>, v: Val, steps: u64) {
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool {
    fn under<'x, T>(
    fn writes_cases(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, t: Tm) -> Res {
    IN_THE_CASES, Is, Order, PASSED_CASES, Place, Seeker, Seen, Step, Ty, Walk, typed_by_itself,
    left: Vec<((Tm, u32), Val)>,
    level: u32,
    needs: Rc<RefCell<Needs>>,
    out: Counted,
    passes: bool,
    Plain,
    PlainWithCases,
    pub(super) a: Val,
    pub(super) fn for_a_term(self, tc: &mut Tc) -> Res<Found> {
    pub(super) fn plainly(self, tc: &mut Tc) -> Option<Found> {
    pub(super) turns: Turns,
    reach: Reach,
    ty: Val,
    type Gauge = usize;
    type Kept = (bool, bool, Ty);
    types: Map<(Val, Val), bool>,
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
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The occurrences of a term: the outermost places that have its type and convert with it become the motive's variable.
/// From so many steps on, what a visit has computed is worth keeping for the next search.
/// How many occurrences are reported with their places.
/// The readings of a goal, in the order in which they are made.
const DEAR: u64 = 256;
const TOLD: usize = 16;
enum How {
impl Search<'_> {
impl Seeker for Term {
impl Term {
pub(crate) struct Term {
use antt_values::{Cx, Entry, Kind, Map, Reach, Set, Subst, Tm, Val, View};
use crate::calls::{Reading, Shown};
use crate::matcher::{Ends, Frame};
use crate::walk::{
use crate::{Class, Kind as Refusal, No, Part, Res, Tc};
use std::cell::RefCell;
use std::rc::Rc;
use super::needs::Needs;
use super::turns::{self, Turns};
use super::{Counted, Found, Search, Turn};
}
}
}
}
}
};
