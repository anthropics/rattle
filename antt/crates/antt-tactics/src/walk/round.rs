






































                    ..w.reading
                    opened,
                    round: false,
                Reading {
                shown.v,
                },
            && !opened.contains(&d)
            && !w.stop
            && let Some(it) = Offers::quiet(w, tc, p, v)
            && still
            && tc.waits_on_a_field(shown.v)
            (w.s.cut, w.stop) = (true, true);
            (w.s.cut, w.stop) = (true, true);
            );
            _ => None,
            _ => v.neutral() && tc.read(v, w.reading).stuck,
            asked: now.0 != before.counts.0,
            counts: w.s.rules.counts(),
            cx: p.cx,
            face: w.face.id,
            false => 0,
            fits: before.counts.1.saturating_sub(now.1),
            frozen: w.s.frozen,
            head if part.is_some() => matches!(head, View::Call(..) | View::Rigid(..)),
            inside: Offers::bars(w, tc),
            Is::Applied => Some(false),
            Is::AtDimensions => Some(true),
            lack: Offers::lack(w, tc, before) * u8::from(w.inside),
            lacked: tc.matcher.lacked,
            let fired = shown.fired;
            let note = w.marks | Offers::lack(w, tc, before);
            let opened = &opened[..];
            matches!(p.ty, Ty::Of(_)),
            opened.push(d);
            p.ty
            part,
            return (shown, fired);
            return false;
            return Ok(None);
            shown = tc.shown(
            stirred: w.s.rules.stirred(),
            stuck_call,
            true => LACKED,
            true if w.inside => LACKED | INSIDE,
            ty,
            Ty::Type
            under: w.face.under,
            v,
            View::Call(..) => tc.read(head, w.reading).stuck,
            w.cases,
            w.reading.computed,
            w.reading.held,
            w.s.assumed = tc.m.mk_tuple([outer, s.word]);
            w.s.frozen += 1;
            w.s.out.shared.push((p.cx, t, ty));
            w.s.rules.quiet(it, Some(note));
            way: p.way,
            || w.s.rules.tries_parts(is == Is::AtDimensions)
        (!apart).then_some(())?;
        (shared && w.s.frozen == before.frozen).then_some(())?;
        (shown, !opened.is_empty())
        ..w.s.out
        // (a side condition may walk goals of its own)
        ];
        apart: how.apart,
        assumed: assumed(tc, cx),
        barred || lack & LACKED == 0
        before: Gauge,
        body: body.filter(|_| !w.s.cut),
        breaks_off_at: how.breaks_off_at,
        by_clauses: false,
        by_clauses: false,
        computed: false,
        computed: how.computed,
        cut: false,
        done
        false
        false
        false => tc.m.mk_tuple([front, cx.env.lv.word()]),
        frozen: 0,
        Gauge {
        held: false,
        held: how.held,
        if !Offers::lacks_again(w, tc, it.lack) {
        if let (Some(t), Ty::Of(ty)) = (seen.new, p.ty) {
        if new.is_none()
        if tc.assumes_of_the_call(s) {
        if tc.steps() > w.s.breaks_off_at {
        if w.is_too_large(tc, (t, cx.depth), w.start.depth - 1) {
        if w.s.computed {
        if w.s.rules.frozen(p.way) {
        it.asked
        let (mut shown, mut opened) = (tc.shown(v, w.reading), Vec::new());
        let (shown, gives_way) = Settles::form(w, tc, v);
        let apart = is_a_word(v) || matches!(p.role, Role::Equivalence(_) | Role::Map(_));
        let barred = w.s.not_inside.is_some() && (lack & INSIDE == 0 || Offers::bars(w, tc));
        let before = Offers::gauge(w, tc);
        let bits = (bits.iter()).fold(0, |all, &it| all << 1 | u32::from(it));
        let bits = [
        let done = work(w, tc);
        let head = if is == Is::Whole { v } else { tc.head_of(v) };
        let here = Here {
        let it = &seen.own;
        let names = tc.ways.anew();
        let new = new?;
        let new = w.anew(tc, p, v)?;
        let new = w.s.rules.at(tc, &here);
        let note = note.filter(|&it| Offers::lacks_again(w, tc, it));
        let note = Offers::quiet(w, tc, p, v).and_then(|it| w.s.rules.quiet(it, None));
        let now = w.s.rules.counts();
        let outer = w.s.assumed;
        let part = match is {
        let shared = !(is_a_word(folded(tc, p.v)) || w.s.apart && new.is_some());
        let still = w.s.rules.stirred() == before.stirred && w.s.frozen == before.frozen;
        let stuck_call = match tc.m.view(head) {
        let ty = if typed_by_itself(tc, v) {
        let Ty::Of(ty) = p.ty else { return Ok(None) };
        match tc.matcher.lacked != before.lacked {
        matches!(is, Is::Projected | Is::Eliminated)
        may_hide: w.marks & MAY_HIDE != 0,
        new: Option<Tm>,
        not_inside: how.not_inside,
        note.is_some()
        Ok(())
        Ok((gives_way && is == Is::Whole).then(|| w.keep(tc, p.cx, shown.v, p.ty)))
        Ok(new)
        Ok(new)
        Ok(Settles::form(w, tc, v).0)
        opened: &[],
        opened: how.opened,
        out: Round::default(),
        p: &Place,
        passed_cases: w.marks & PASSED_CASES != 0,
        places: w.count,
        round: true,
        round: true,
        rules,
        s: Subst,
        Some(())
        Some((v, ty, w.s.assumed, bits))
        Some(Moved {
        tc.m.meter.probe();
        tc.matcher.lacked += u32::from(barred && lack & LACKED != 0);
        tc.ways.goes_on(names);
        tc: &mut Tc,
        tc: &mut Tc,
        true
        true
        true => Val::NONE,
        w.count = w.count.saturating_add(new.is_some().into());
        w.inside && w.s.not_inside.is_some_and(|it| tc.steps() >= it) && !tc.gives_a_value()
        w.marks |= note.unwrap_or(0) & (PASSED_CASES | MAY_HIDE);
        w.s.assumed = outer;
        w.s.not_inside.is_some() && tc.in_brackets(head, k)
        w.s.out.waited_on.insert(t);
        w.s.rules.again(it.asked, it.fits);
        w.stop
        w.stop
        w: &mut Walk<'x, Self>,
        w: &mut Walk<Self>,
        while let Some(d) = shown.call.map(|it| DefId(tc.m.aux(it)))
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
        {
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
        } else {
        })
        };
        };
        };
        };
    (cx, goal): (Cx, Val),
    (how, plain): (How, bool),
    ) -> Option<Moved> {
    ) -> T {
    /// `LACKED` and `INSIDE`
    /// how many places were left alone because they are frozen
    /// Look-ups are barred at the place in hand.
    /// The form that is shown, and whether it is to be written though no part of it changes.
    /// The key of the value's note between rounds. A V type's equivalence has none: its visit turns on its role.
    /// the round has given up
    /// Those bits, of the visit since `before`.
    /// what the faces around assume of the call's context
    /// Whether an earlier result holds here. One for which look-ups were barred holds only where they are barred too, and counts again.
    apart: bool,
    asked: bool,
    assumed: Val,
    breaks_off_at: u64,
    computed: bool,
    const ANNOTATES: bool = false;
    const ORDER: Order = Order::Round;
    const ORDER: Order = Order::Round;
    const TRIES_UNTYPED: bool = true;
    counts: (u64, u32),
    cut: bool,
    fits: u32,
    fn again(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: &Seen<()>) -> bool {
    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Moved>) -> bool {
    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
    fn bars(w: &Walk<Self>, tc: &mut Tc) -> bool {
    fn form(w: &Walk<Self>, tc: &mut Tc, v: Val) -> (Shown, bool) {
    fn gauge(_: &mut Walk<Self>, _: &mut Tc) {}
    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Gauge {
    fn goes_inside(w: &mut Walk<Self>, tc: &mut Tc, head: Val, k: usize) -> bool {
    fn holds_there_alone(it: &Moved) -> bool {
    fn is_quiet(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> bool {
    fn is_waited_on(w: &mut Walk<Self>, t: Tm) {
    fn keeps(
    fn keeps(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: (), _: Option<Tm>) -> Option<()> {
    fn lack(w: &Walk<Self>, tc: &Tc, before: Gauge) -> u8 {
    fn lacks_again(w: &Walk<Self>, tc: &mut Tc, lack: u8) -> bool {
    fn passes_by(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val) -> bool {
    fn passes_by(w: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val) -> bool {
    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, _: &Place) -> bool {
    fn quiet(w: &Walk<Self>, tc: &Tc, p: &Place, v: Val) -> Option<Quiet> {
    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
    fn tries(_: &mut Walk<Self>, _: &mut Tc, _: Is) -> bool {
    fn tries(w: &mut Walk<Self>, _: &mut Tc, is: Is) -> bool {
    fn under<'x, T>(
    fn writes_cases(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, t: Tm) -> Res {
    frozen: u64,
    frozen: u64,
    lack: u8,
    lacked: u32,
    let (call, front) = (tc.of_the_call, tc.m.cut(cx.env.list, tc.of_the_call.depth));
    let body = w.over(tc, goal)?;
    let body = w.over(tc, ty).ok()??;
    let mut w = Walk::new(offers, cx, reading, (how.cases, plain));
    let mut w = Walk::new(Settles { computed }, cx, reading, (false, false));
    let offers = Offers {
    let reading = Reading {
    let reading = Reading {
    match front == call.env.list && cx.held() == call.held() {
    matches!(v.tag(), Tag::Imm | Tag::Nat | Tag::Dim | Tag::Con0)
    not_inside: Option<u64>,
    Ok(Round {
    out: Round,
    rules: &'r mut dyn Rules,
    rules: &mut dyn Rules,
    Some(tc.m.eval_in(cx.env, body))
    stirred: u64,
    tc.matcher.cut_short.update(|was| was || w.s.cut);
    tc: &mut Tc,
    type Gauge = ();
    type Gauge = Gauge;
    type Kept = ();
    type Kept = Moved;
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
    }
    }
    }
    })
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
) -> Res<Round> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A round of `simp`, in which each place is offered after its parts; and the goal with calls written out.
/// `None`: the spelling would be the same, or the walk was refused.
/// Another spelling of `ty`, on which `simp` may begin again. Under `computed` every call that has taken a step is replaced by the form in
/// Bits beside the walk's marks: look-ups were barred somewhere in the value; and the value itself lay inside `⦃ ⦄`.
/// How the visit moved them, which a reuse has to repeat.
/// Nothing is remembered of it: to offer it costs no more than to look it up.
/// Offers the places of the type `goal` to the rules, each after all that lies within it, and rebuilds the goal over their answers. Those are
/// terms over the dimension that stands last in `cx`. For `plain` see [`crate::motive::Target::plain`].
/// The counters before a value is visited.
/// The seeker of [`settled`]: it replaces calls by what they show, and nothing else.
/// The seeker of a round: it offers each place of known type to the rules.
/// What tells `cx` apart if it assumes more of the call's context than the call does; else `NONE`.
/// which a first round meets it. Otherwise the calls are unfolded that are handed a variable whole and are blocked by one of its fields.
const INSIDE: u8 = 8;
const LACKED: u8 = 4;
fn assumed(tc: &mut Tc, cx: Cx) -> Val {
fn is_a_word(v: Val) -> bool {
impl Offers<'_> {
impl Seeker for Offers<'_> {
impl Seeker for Settles {
impl Settles {
pub fn round(
pub fn settled(tc: &mut Tc, cx: Cx, ty: Val, computed: bool) -> Option<Val> {
struct Gauge {
struct Moved {
struct Offers<'r> {
struct Settles {
use antt_values::{Cx, DefId, Subst, Tag, Tm, Val, View};
use crate::calls::{Reading, Shown};
use crate::{Res, Tc};
use super::visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Role, Seeker, Seen, Walk, folded};
use super::{Here, How, Quiet, Round, Rules, Ty, typed_by_itself};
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
