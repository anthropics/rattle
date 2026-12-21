// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The occurrences of a term: the outermost places that have its type and convert with it become the motive's variable.

use super::needs::Needs;
use super::turns::{self, Turns};
use super::{Counted, Found, Search, Turn};
use crate::calls::{Reading, Shown};
use crate::matcher::{Ends, Frame};
use crate::walk::{
    IN_THE_CASES, Is, Order, PASSED_CASES, Place, Seeker, Seen, Step, Ty, Walk, typed_by_itself,
};
use crate::{Class, Kind as Refusal, No, Part, Res, Tc};
use antt_values::{Cx, Entry, Kind, Map, Reach, Set, Subst, Tm, Val, View};
use std::cell::RefCell;
use std::rc::Rc;

/// How many occurrences are reported with their places.
const TOLD: usize = 16;
/// From so many steps on, what a visit has computed is worth keeping for the next search.
const DEAR: u64 = 256;

pub(crate) struct Term {
    /// the term and its type, under the faces around the place in hand
    pub(super) a: Val,
    ty: Val,
    /// the level of the motive's variable
    level: u32,
    /// each occurrence has a variable of its own, from the next level on
    apart: bool,
    needs: Rc<RefCell<Needs>>,
    /// `needs` may be used under the faces around the place in hand
    passes: bool,
    /// fields of stuck records are places
    by_eta: bool,
    /// in which fields the term may lie, for each value that faces have made of it
    ends: Map<(Val, Val), Rc<Ends>>,
    /// the fewest stuck calls around an occurrence that η has shown in the value in hand; `usize::MAX` if there is none
    calls_around: usize,
    /// whether a place's type converts with the term's, as faces have made that
    types: Map<(Val, Val), bool>,
    /// values whose visit was dear and changed nothing
    dear: Set<Val>,
    /// unchanged parts that [`Tc::left`] need not evaluate again: the term at its depth, and the value
    left: Vec<((Tm, u32), Val)>,
    reach: Reach,
    out: Counted,
    pub(super) turns: Turns,
}

impl Term {
    /// The types are compared first, since conversion at a type may be asked only of values that have it.
    fn occurs(&mut self, tc: &mut Tc, p: &Place, v: Val) -> bool {
        let (depth, own) = (p.cx.depth as usize, self.ty);
        let Ty::Of(ty) = p.ty else {
            return tc.m.force(own).as_universe().is_some() && tc.m.conv_ty(depth, v, self.a);
        };
        let types = self.types.entry((ty, own));
        *types.or_insert_with(|| tc.m.conv_ty(depth, ty, own)) && tc.m.conv(depth, own, v, self.a)
    }

    /// In which fields of a stuck record the term may lie. It is applied and projected down to a type without η: there a field of a stuck
    /// value equals only what is stuck and ends in the same projections.
    fn ends(tc: &mut Tc, mut depth: u32, (mut a, mut ty): (Val, Val)) -> Ends {
        let mut taken = Vec::new();
        loop {
            ty = tc.m.force(ty);
            match tc.m.view(ty) {
                View::Pi(..) => {
                    let dom = tc.m.pi_dom(ty);
                    let dom = tc.m.force(dom);
                    let (class, x) = tc.m.variable(depth, dom);
                    if class == Entry::Proof {
                        return Ends::Anything;
                    }
                    taken.push(Frame::App(x));
                    (a, ty, depth) = (tc.m.app(a, x), tc.m.pi_cod(ty, x), depth + 1);
                }
                View::RecTy(..) | View::Record(..) => {
                    let labels = tc.m.terms.labels(tc.m.labels(ty));
                    let tells = |(k, &label)| {
                        let of = tc.m.field_type(ty, a, k);
                        (tc.m.only_element(depth, of).is_none()).then_some((label, of))
                    };
                    let Some((label, of)) = labels.iter().enumerate().find_map(tells) else {
                        return Ends::Anything;
                    };
                    taken.push(Frame::Proj(label));
                    (a, ty) = (tc.m.proj(a, label), of);
                }
                View::Data(..) | View::Type(_) => break,
                _ if ty.stuck() => break,
                _ => return Ends::Anything,
            }
        }
        let a = tc.m.force(a);
        let spine = a.stuck().then(|| tc.spine(a)).flatten();
        if (spine.as_ref()).is_some_and(|it| tc.m.kind(it.head) == Kind::Blank) {
            return Ends::Anything;
        }
        // (an argument may be the variable up to conversion)
        let alike =
            |it: (&Frame, &Frame)| matches!(it, (Frame::App(_), Frame::App(_))) || it.0 == it.1;
        let front = (spine.as_ref()).and_then(|it| {
            let (front, rest) = it
                .frames
                .split_at(it.frames.len().checked_sub(taken.len())?);
            rest.iter().zip(&taken).all(alike).then_some(front)
        });
        Ends::Fields {
            fields: front.map_or(Vec::new(), Ends::last_fields),
            frames: front.map(|it| it.len() as u32),
        }
    }

    /// η has shown an occurrence here.
    fn is_in_a_record(w: &mut Walk<Self>) {
        let (around, all) = (w.around.last(), &mut w.s.out.kept_around_a_record);
        all.extend(around.filter(|d| !all.contains(d)));
        w.s.calls_around = w.s.calls_around.min(w.around.len());
    }

    fn tells(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx) {
        if w.s.out.occurrences.len() < TOLD {
            let here = w.told(tc, cx);
            w.s.out.occurrences.push(here);
        }
    }
}

impl Seeker for Term {
    const ORDER: Order = Order::Term;
    type Gauge = usize;
    /// the value itself is an occurrence; η has shown one outside all stuck calls in the value; the type of the place
    type Kept = (bool, bool, Ty);

    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, v, Ty::Unknown)
            || w.s.turns.passes_by(tc, v)
    }

    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place) -> bool {
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, p.v, p.ty)
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        tc.spend(1);
        let (a, as_written) = (w.s.a, w.s.turns.reads_as_written());
        if as_written && !turns::are_written_alike(w, tc, p.cx, v, a) || !w.s.occurs(tc, p, v) {
            return Ok(None);
        }
        w.count = w.count.saturating_add(1);
        Term::tells(w, tc, p.cx);
        if is == Is::Field {
            if w.s.out.in_a_whole_record.is_none() {
                w.s.out.in_a_whole_record = Some(w.told(tc, p.cx));
            }
            Term::is_in_a_record(w);
        }
        // (with `apart` occurrence k has variable k, and those past the last share it; else `last` is 0)
        let last = w.start.depth - 1 - w.s.level;
        Ok(Some(
            tc.var(p.cx, w.s.level + w.count.min(last.into()) as u32),
        ))
    }

    /// The term's type has to admit the frame that comes next.
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool {
        let ty = tc.m.force(w.s.ty);
        tc.undetermined(ty)
            || matches!(
                (is, tc.m.view(ty)),
                (Is::Applied, View::Pi(..))
                    | (Is::AtDimensions, View::Ext(..))
                    | (Is::Projected, View::RecTy(..) | View::Record(..))
                    | (Is::Eliminated, View::Data(..))
            )
    }

    fn gauge(w: &mut Walk<Self>, _: &mut Tc) -> usize {
        std::mem::replace(&mut w.s.calls_around, usize::MAX)
    }

    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
