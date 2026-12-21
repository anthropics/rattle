// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A round of `simp`, in which each place is offered after its parts; and the goal with calls written out.

use super::visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Role, Seeker, Seen, Walk, folded};
use super::{Here, How, Quiet, Round, Rules, Ty, typed_by_itself};
use crate::calls::{Reading, Shown};
use crate::{Res, Tc};
use antt_values::{Cx, DefId, Subst, Tag, Tm, Val, View};

/// The seeker of a round: it offers each place of known type to the rules.
struct Offers<'r> {
    rules: &'r mut dyn Rules,
    not_inside: Option<u64>,
    apart: bool,
    breaks_off_at: u64,
    /// the round has given up
    cut: bool,
    /// how many places were left alone because they are frozen
    frozen: u64,
    /// what the faces around assume of the call's context
    assumed: Val,
    out: Round,
}

/// The counters before a value is visited.
#[derive(Clone, Copy)]
struct Gauge {
    counts: (u64, u32),
    stirred: u64,
    lacked: u32,
    frozen: u64,
}

/// How the visit moved them, which a reuse has to repeat.
#[derive(Clone)]
struct Moved {
    asked: bool,
    fits: u32,
    /// `LACKED` and `INSIDE`
    lack: u8,
}

/// Bits beside the walk's marks: look-ups were barred somewhere in the value; and the value itself lay inside `⦃ ⦄`.
const LACKED: u8 = 4;
const INSIDE: u8 = 8;

impl Offers<'_> {
    /// Those bits, of the visit since `before`.
    fn lack(w: &Walk<Self>, tc: &Tc, before: Gauge) -> u8 {
        match tc.matcher.lacked != before.lacked {
            true if w.inside => LACKED | INSIDE,
            true => LACKED,
            false => 0,
        }
    }

    /// Look-ups are barred at the place in hand.
    fn bars(w: &Walk<Self>, tc: &mut Tc) -> bool {
        w.inside && w.s.not_inside.is_some_and(|it| tc.steps() >= it) && !tc.gives_a_value()
    }

    /// Whether an earlier result holds here. One for which look-ups were barred holds only where they are barred too, and counts again.
    fn lacks_again(w: &Walk<Self>, tc: &mut Tc, lack: u8) -> bool {
        let barred = w.s.not_inside.is_some() && (lack & INSIDE == 0 || Offers::bars(w, tc));
        tc.matcher.lacked += u32::from(barred && lack & LACKED != 0);
        barred || lack & LACKED == 0
    }

    /// The key of the value's note between rounds. A V type's equivalence has none: its visit turns on its role.
    fn quiet(w: &Walk<Self>, tc: &Tc, p: &Place, v: Val) -> Option<Quiet> {
        let apart = is_a_word(v) || matches!(p.role, Role::Equivalence(_) | Role::Map(_));
        (!apart).then_some(())?;
        let ty = if typed_by_itself(tc, v) {
            Ty::Type
        } else {
            p.ty
        };
        let bits = [
            matches!(p.ty, Ty::Of(_)),
            w.reading.held,
            w.reading.computed,
            w.cases,
        ];
        let bits = (bits.iter()).fold(0, |all, &it| all << 1 | u32::from(it));
        Some((v, ty, w.s.assumed, bits))
    }
}

/// Nothing is remembered of it: to offer it costs no more than to look it up.
fn is_a_word(v: Val) -> bool {
    matches!(v.tag(), Tag::Imm | Tag::Nat | Tag::Dim | Tag::Con0)
}

/// What tells `cx` apart if it assumes more of the call's context than the call does; else `NONE`.
fn assumed(tc: &mut Tc, cx: Cx) -> Val {
    let (call, front) = (tc.of_the_call, tc.m.cut(cx.env.list, tc.of_the_call.depth));
    match front == call.env.list && cx.held() == call.held() {
        true => Val::NONE,
        false => tc.m.mk_tuple([front, cx.env.lv.word()]),
    }
}

impl Seeker for Offers<'_> {
    const ORDER: Order = Order::Round;
    const ANNOTATES: bool = false;
    type Gauge = Gauge;
    type Kept = Moved;

    fn passes_by(w: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val) -> bool {
        w.stop
    }

    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, _: &Place) -> bool {
        if tc.steps() > w.s.breaks_off_at {
            (w.s.cut, w.stop) = (true, true);
        }
        w.stop
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        let Ty::Of(ty) = p.ty else { return Ok(None) };
        if w.s.rules.frozen(p.way) {
            w.s.frozen += 1;
            return Ok(None);
        }
        let part = match is {
            Is::Applied => Some(false),
            Is::AtDimensions => Some(true),
            _ => None,
        };
        let head = if is == Is::Whole { v } else { tc.head_of(v) };
        let stuck_call = match tc.m.view(head) {
            head if part.is_some() => matches!(head, View::Call(..) | View::Rigid(..)),
            View::Call(..) => tc.read(head, w.reading).stuck,
            _ => v.neutral() && tc.read(v, w.reading).stuck,
        };
        let here = Here {
            cx: p.cx,
            v,
            ty,
            part,
            stuck_call,
            face: w.face.id,
            under: w.face.under,
            way: p.way,
            inside: Offers::bars(w, tc),
        };
        // (a side condition may walk goals of its own)
        let names = tc.ways.anew();
        let new = w.s.rules.at(tc, &here);
        tc.ways.goes_on(names);
        let new = new?;
        w.count = w.count.saturating_add(new.is_some().into());
        Ok(new)
    }

    fn tries(w: &mut Walk<Self>, _: &mut Tc, is: Is) -> bool {
        matches!(is, Is::Projected | Is::Eliminated)
            || w.s.rules.tries_parts(is == Is::AtDimensions)
    }

    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Gauge {
        Gauge {
            counts: w.s.rules.counts(),
            stirred: w.s.rules.stirred(),
            lacked: tc.matcher.lacked,
            frozen: w.s.frozen,
        }
    }

    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
        before: Gauge,
        new: Option<Tm>,
    ) -> Option<Moved> {
        let shared = !(is_a_word(folded(tc, p.v)) || w.s.apart && new.is_some());
        (shared && w.s.frozen == before.frozen).then_some(())?;
        let now = w.s.rules.counts();
        Some(Moved {
            asked: now.0 != before.counts.0,
            fits: before.counts.1.saturating_sub(now.1),
            lack: Offers::lack(w, tc, before) * u8::from(w.inside),
        })
    }

