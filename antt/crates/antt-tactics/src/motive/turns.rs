










                    .all(|(x, y)| are_written_alike(w, tc, cx, x, y))
                    are_written_alike(w, tc, cx, s, t)
                    let (cx, x) = tc.m.assume(cx, dom);
                    let [s, t] = [a, b].map(|it| tc.m.pi_cod(it, x));
                    w.exposed.push(d);
                && (from == 0 || levels(tc, xs.get(0)) == levels(tc, ys.get(0)))
                && (xs.from(from).iter().zip(ys.from(from).iter()))
                && are_written_alike(w, tc, cx, dom, other)
                && xs.len() == ys.len()
                && {
                [View::Lam(Binder::Cof, _), View::Lam(Binder::Cof, _)] => Val::COF_SORT,
                [View::Lam(Binder::Dim, _), View::Lam(Binder::Dim, _)] => Val::INTERVAL,
                [View::Lam(Binder::Term, _), View::Lam(Binder::Term, _)] => Val::NONE,
                _ => return false,
                if !w.exposed.contains(&d) {
                }
                }
            !matches!(tc.m.view(dom), View::ProofSort(_))
            (!named || tc.m.aux(a) == tc.m.aux(b))
            ..Turns::default()
            are_written_alike(w, tc, cx, s, t)
            are_written_alike(w, tc, cx, s, t)
            continue;
            for &d in &shown.through[..through] {
            let (cx, x) = tc.m.assume(cx, of);
            let (xs, ys, from) = (tc.m.parts(a), tc.m.parts(b), usize::from(tc.m.has_lenv(a)));
            let [dom, other] = [a, b].map(|it| tc.m.pi_dom(it));
            let [s, t] = [a, b].map(|it| tc.m.app(it, x));
            let [s, t] = [a, b].map(|it| tc.m.elim_part(it, None));
            let [s, t] = [a, b].map(|it| tc.m.read(&Ren::own(cx), it).ok());
            let dom = tc.m.open(dom);
            let levels = |tc: &mut Tc, it| tc.m.solved_levels(Lenv::of(it).levels());
            let named = kind != Kind::ExtLam && kind.tag() != Tag::Cell;
            let of = match [a, b].map(|it| tc.m.view(it)) {
            return false;
            return Ok(new);
            s.zip(t).is_some_and(|(s, t)| w.written.alike(tc, s, t))
            turn,
            variable,
            w.s.turns.by_arguments = true;
            }
            };
        !*self.names.entry(v).or_insert_with(names)
        (w.s.turns.within, w.opened) = (false, outer);
        (w.s.turns.within, w.opened) = (true, outer || call != v);
        (w.untyped, w.marks) = (before.0, before.1);
        // (a try that found nothing reports nothing)
        // (their parts cannot be computed apart from their binders and faces, so the terms are compared)
        _ => {
        _ if kind != other => false,
        by_a_clause,
        call,
        if !by_a_clause && !*blocked.get_or_insert_with(|| is_blocked(tc, v)) {
        if new.is_some() {
        if self.within || self.turn != Some(Turn::Second) {
        Kind::Big | Kind::Str => tc.m.same_literal(a, b),
        Kind::Cases => {
        Kind::Clo => {
        Kind::Pi => {
        Kind::RecTy
        Kind::Thunk | Kind::Unmet | Kind::Delay => false,
        Kind::Var => tc.m.aux(a) == tc.m.aux(b),
        let (variable, reach) = (&self.variable, &mut self.reach);
        let before = (w.untyped, w.marks, w.skipped.len());
        let both = a.as_universe().zip(b.as_universe());
        let it = tc.as_written(call);
        let mut variable = Puts::default();
        let names = || tc.m.names_one_of(v, variable, reach, &mut Set::default());
        let new = w.inside_of(tc, p, v);
        let new = w.parts(tc, p, &it)?;
        let outer = w.opened;
        new => Ok(new),
        None => w.inside_of(tc, p, v),
        return both.is_some_and(|(k, l)| tc.m.solved_level(k) == tc.m.solved_level(l));
        return new;
        return Ok(Some(new));
        return true;
        return w.anew(tc, p, v);
        return w.inside_of(tc, p, v);
        self.within
        self.within && self.turn == Some(Turn::First)
        through,
        Turns {
        variable.add(tc.m, x, x);
        w.s.turns.alike.insert((a, b));
        w.s.turns.within = false;
        w.s.turns.within = shown.opened;
        w.skipped.truncate(before.2);
        w.through.pop();
        w.through.push((shown.through.clone(), through));
        | Kind::Box
        | Kind::Cap
        | Kind::DimClo
        | Kind::Ext
        | Kind::FHCom
        | Kind::HComType
        | Kind::Native
        | Kind::StuckHCom
        | Kind::Sub
        | Kind::V
        | Kind::VIn
        | Kind::VProj => {
        }
        }
        }
        }
        }
        }
        }
        }
        }
    // (restricted to a face, the term need not be stuck any more)
    /// `x`: the motive's variable.
    /// In the first turn: the place lies in the arguments of a call that may stay. In the second: beneath a call that was opened.
    /// In the second turn: a value that does not name the motive's variable holds no call that the first turn left folded.
    /// pairs that were found to be written alike
    /// the motive's variable, and whether a value names it
    /// What a visit depends on beside its value, type and face.
    alike
    alike: Set<(Val, Val)>,
    for &Passed {
    if !a.stuck() {
    if a == b || w.s.turns.alike.contains(&(a, b)) {
    if alike {
    if let Some(new) = w.asks(tc, p, v, Is::Whole)? {
    if turns.within || !matches!(turns.turn, Some(Turn::First | Turn::Second)) {
    if w.s.turns.turn == Some(Turn::Second) {
    let (Some(kind), Some(other)) = (tc.m.kind_of(a), tc.m.kind_of(b)) else {
    let [a, b] = [a, b].map(|it| tc.as_written(it).v);
    let a = tc.m.force(w.s.a);
    let alike = match kind {
    let end = tc.m.force(v);
    let mut blocked = None;
    let shown = tc.read(v, w.reading);
    let turns = &w.s.turns;
    match in_arguments(w, tc, p, v, &shown)? {
    names: Map<Val, bool>,
    Ok(None)
    p: &Place,
    pub by_arguments: bool,
    pub fn mark(&self) -> bool {
    pub fn new(tc: &mut Tc, turn: Option<Turn>, x: Val) -> Turns {
    pub fn passes_by(&mut self, tc: &mut Tc, v: Val) -> bool {
    pub fn reads_as_written(&self) -> bool {
    reach: Reach,
    shown: &Shown,
    tc.is_a_function(end) || end.stuck() && tc.m.is_eliminated(end)
    tc.m.deeper();
    tc.m.meter.probe();
    tc.m.meter.probe();
    tc.m.meter.probe();
    tc.spend(1);
    tc: &mut Tc,
    turn: Option<Turn>,
    v: Val,
    variable: Puts,
    w: &mut Walk<Term>,
    within: bool,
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
    } in &*shown.passed
    };
    };
#[derive(Default)]
#[inline(never)]
) -> Res<Option<Tm>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The two turns in which `rw` seeks a stuck term: where the text has it among a call's arguments, and then in what such calls open to.
/// It computes to a function, or to something stuck under an eliminator.
/// or if the value is blocked: else it may have dropped the argument.
/// The first call on the way that may stay and has the term in its arguments, with those rewritten. A call may stay if it opens by a clause,
/// The two values agree form by form, with their calls left folded.
/// The visit of a value that is new to the walk: the place itself, then what the turn makes of the calls on its way.
fn in_arguments(
fn is_blocked(tc: &mut Tc, v: Val) -> bool {
impl Turns {
pub(super) fn anew(w: &mut Walk<Term>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
pub(super) fn are_written_alike(w: &mut Walk<Term>, tc: &mut Tc, cx: Cx, a: Val, b: Val) -> bool {
pub(super) struct Turns {
use antt_values::moved::{Puts, Reach};
use antt_values::{Binder, Cx, Kind, Lenv, Map, Ren, Set, Tag, Tm, Val, View};
use crate::calls::{Passed, Shown};
use crate::walk::{Is, Place, Walk};
use crate::{Res, Tc};
use super::term::Term;
use super::Turn;
}
}
}
}
}
}
