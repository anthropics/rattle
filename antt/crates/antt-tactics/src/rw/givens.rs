


















                    .with("given", Part::Tm(tc.cx, it.entry.term))
                    .with("wanted", Part::Val(tc.cx, wanted)));
                    return Err(no);
                continue;
                continue;
                if let Some(no) = self.waits_for_more(tc, Some(g), &[it.entry.ty, wanted]) {
                let (kind, code) = (Kind::RewriteUndetermined, "rw-given-does-not-fit");
                let ty = tc.m.force(ty);
                let ty = tc.noted_in(cx, it.var.ty, over, &noted.terms, &noted.levels);
                matches!(tc.m.view(ty), View::Record(..))
                return Err((No::new(kind, Class::EntryUnusable, code, self.at))
                return Ok(true);
                return true;
                self.compares(tc)?;
                self.takes_givens(tc, &fit.noted, &[(arg, g)], true)?;
                self.takes_givens(tc, &it.fit.noted, &it.taken, false)
                settle(tc, &it.entry, false)?;
                }
            && tc.commit(&own, &told).is_ok()
            && tc.noted_well(cx, &over, &mut told, false)
            && tc.unify(None, wanted, it.ty)
            (*held, *known) = (it, Some(new));
            (read.opens_wheres.0, read.late) = (true, late && self.may_fit_late.contains(&g));
            *best = Some((it, None));
            // (before the place is known a match is not enough: the value is held to a closed type)
            _ => Ok(()),
            any |= tc.m.solution(arg.blank).is_none() && self.fills_one(tc, &over, arg, late)?;
            fit.beneath |= so_far.fit.beneath;
            fit.noted.terms.push((arg.var.key, val));
            if !(typed && it.goes_in(tc, arg, spares)) {
            if let Some(fit) = fit(tc, over, both, &mut read) {
            if self.chooses(tc, how, rest.as_slice(), Choice { taken, fit }, best) {
            if tc.is_open(cx, wanted) || !tc.held(cx, val, wanted) {
            if typed {
            let (both, val) = ((arg.var.ty, given.entry.ty), given.val);
            let (it, wanted) = (&self.call.list.givens[g], arg.var.ty);
            let both = (arg.var.ty, self.call.list.givens[g].entry.ty);
            let given = &self.call.list.givens[g];
            let mut read = Binds::default();
            let Some(mut fit) = fit(tc, over, both, &mut noted.clone()) else {
            let taken = [&so_far.taken[..], &[(arg, g)]].concat();
            let typed = done && types_meet(tc, wanted, &it.entry);
            let wanted = tc.noted_in(cx, both.0, over, &fit.noted.terms, &fit.noted.levels);
            None => 2 + u8::from(it.fit.beneath),
            noted.of(it.var.key).is_none() && {
            plainly |= !fit.beneath;
            puts(tc, arg, val);
            return false;
            return Ok(());
            return Ok(false);
            return Ok(false);
            return self.ranks(tc, over, so_far, best);
            self.call.list.givens[g].filled = true;
            self.may_fit_late.extend(read.may_fit_late.then_some(g));
            Some((it, _)) if !it.taken.is_empty() => {
            Some(plainly) => u8::from(!plainly),
            }
            }
            }
            }
            }
            }
            }
            };
        &mut self,
        &mut self,
        (0..self.call.list.givens.len()).filter(move |&g| Some(g) != own)
        (how.1 || !plainly) && self.chooses(tc, how, rest.as_slice(), so_far, best)
        .then_some(Fit { noted, beneath })
        best: &mut Best,
        for &(arg, g) in taken {
        for arg in all {
        for g in self.givens() {
        for g in self.givens() {
        how: (&Pattern, bool),
        if all.is_empty() || self.givens().next().is_none() {
        if all.is_empty() || self.givens().next().is_none() {
        if new < old {
        if spared {
        if tc.takes_no_given(arg.var.ty) {
        let (cx, over, noted) = (tc.cx, how.0, &so_far.fit.noted);
        let (cx, own, mut told) = (tc.cx, tc.left_open(it.term, it, &[it.ty]), Binds::default());
        let (noted, beneath) = (firm, false);
        let (over, mut any) = (tc.pattern_of(&all, self.entry.term), false);
        let (over, mut best) = (self.pattern(tc), None);
        let a_hole = (open.iter().filter_map(outside)).any(|it| it.stands.is_a_hole());
        let again = among.is_none() && self.in_vain.replace(tc.m.moves()) == Some(tc.m.moves());
        let all = among.map_or_else(|| self.unfilled(tc), Vec::from);
        let all = self.unfilled(tc);
        let converts = tc.one_former(wanted, its) && tc.m.conv_ty(depth, wanted, its);
        let done = self.commits(tc, &others, noted)?.is_ok();
        let mut others = self.open(tc);
        let mut plainly = false;
        let mut rank = |it: &Choice| match self.applies(tc, over, &it.fit.noted) {
        let mut rest = rest.iter();
        let new = if old == 0 { 0 } else { rank(&it) };
        let next = rest.find(|it| {
        let old = *known.get_or_insert_with(|| rank(held));
        let open = tc.open_blanks(val);
        let outside = |b: &BlankId| tc.open.get(b.0 as usize);
        let over = tc.pattern_of(&own, it.term);
        let own = self.call.list.equations[self.k].given;
        let recurs = !marked(tc, &self.entry, For::Recursion).is_empty();
        let Some(&arg) = next else {
        let Some((held, known)) = best else {
        let spared = spares && a_hole;
        let val = tc.eta_short(val).unwrap_or(val);
        let val = tc.fold(self.val);
        let vars = Vars::new(&over.terms, &over.levels, true);
        match best {
        new == 0
        noted: &Binds,
        Ok(!again && self.fills_each(tc, among, false)?)
        Ok(!self.may_fit_late.is_empty() && self.fills_each(tc, None, true)?)
        Ok(())
        Ok(any)
        Ok(false)
        others.retain(|it| taken.iter().all(|t| t.0.blank != it.blank));
        own && tc.m.solution(arg.blank).is_none() && !tc.open_blanks(val).contains(&arg.blank);
        recurs && puts(tc, arg, val) || goes_in(tc, arg, val, spares)
        rest: &[Open],
        return converts.then_some(Fit { noted, beneath });
        return None;
        self.chooses(tc, (&over, may_leave), &all, Choice::default(), &mut best);
        so_far: Choice,
        spared
        spares: bool,
        taken: &[(Open, usize)],
        tc.instance(cx, vars, (it.ty, wanted), &mut told)
        tc.is_open(cx, its),
        tc.m.meter.probe();
        tc.m.solve(arg.blank, val, None);
        tc: &mut Tc,
        tc: &mut Tc,
        Vars::new(&over.terms, &over.levels, true),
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
        });
        };
        };
        };
    (is_open || tc.is_open(cx, wanted) || tc.m.conv_ty(depth, wanted, its))
    (noted.in_a_type, noted.noted_in) = (true, true);
    (noted.in_a_type, noted.unread) = (false, false);
    ) -> bool {
    ) -> Res {
    );
    /// `spares`: as in [`goes_in`].
    /// each argument with the number of its given
    /// each note has been held to its type
    /// Fills the arguments at declared record types. `may_leave`: one that a given fits may stay open all the same.
    /// Goes through the choices for `rest` in the list's order. Whether one has been met that none can better.
    /// it rests on a reading under binders
    /// Keeps the better of `it` and the best so far; whether none can better it. A single choice is not ranked, so it costs no search.
    /// One more pass, with the late reading on for the givens that it may fit.
    /// One pass over the open arguments, or over `among` alone: each takes the first given that fits. Whether one has.
    /// The givens that may fill an argument of this equation.
    /// The pass over all is skipped if nothing has been solved since the last one.
    /// Unification takes no recursive call that waits, so such a term is put in as it stands.
    beneath: bool,
    fit: Fit,
    fn chooses(
    fn fills_each(&mut self, tc: &mut Tc, among: Option<&[Open]>, late: bool) -> Res<bool> {
    fn fills_one(&mut self, tc: &mut Tc, over: &Pattern, arg: Open, late: bool) -> Res<bool> {
    fn givens(&self) -> impl Iterator<Item = usize> + use<> {
    fn goes_in(&self, tc: &mut Tc, arg: Open, spares: bool) -> bool {
    fn ranks(&mut self, tc: &mut Tc, over: &Pattern, it: Choice, best: &mut Best) -> bool {
    fn takes_givens(
    if closed || !tc.instance(cx, vars, (wanted, its), read) {
    if puts {
    if tc.shape(a) != tc.shape(b) && !(tc.undetermined(a) || tc.undetermined(b)) {
    let (cx, depth, firm) = (tc.cx, tc.cx.depth as usize, read.clone());
    let (vars, is_open) = (
    let [a, b] = [wanted, its].map(|ty| tc.m.force(ty));
    let beneath = noted.unread && tc.read_on(cx, vars, (wanted, its), &mut noted) == Some(true);
    let closed = !(is_open || tc.is_open(cx, wanted));
    let mut noted = read.clone();
    let own = is_own(tc, arg.blank) && arg.stands != For::Guard;
    let puts =
    let wanted = tc.noted_in(cx, wanted, over, &firm.terms, &firm.levels);
    let wanted = tc.noted_in(cx, wanted, over, &noted.terms, &noted.levels);
    noted: Binds,
    pub fn fills(&mut self, tc: &mut Tc, among: Option<&[Open]>) -> Res<bool> {
    pub fn fills_late(&mut self, tc: &mut Tc) -> Res<bool> {
    pub fn records(&mut self, tc: &mut Tc, may_leave: bool) -> Res {
    puts
    taken: Vec<(Open, usize)>,
    tc.noted_well(cx, over, &mut noted, false).then_some(())?;
    tc.unify(None, wanted, it.ty) || {
    tc.unify(Some(arg.var.ty), arg.val, val) || {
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
#[derive(Clone, Default)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The terms of the list as arguments of an equation.
/// Givens for some of the arguments at record types.
/// match decides.
/// put in with no comparison where [`puts`] allows it, else the argument stays open.
/// Solves an open blank of the task that is no guard, with no comparison, unless the value shows that blank. Whether it has.
/// Solves the argument by the value. `spares`: if unification fails and the value shows a hole from outside, that is no refusal; the value is
/// switches, and tells afterward whether a late reading may fit. Nothing is solved. While a type is open conversion cannot tell, and the
/// The choices so far: the first, and once there are two the best, with its rank.
/// Unifies the types. What unification is not forced to, such as a level at its bound, is read off the type that is wanted.
/// What a type that fits shows of the arguments that are open.
/// Whether a term of type `its` may stand where `wanted` is, a type over the pattern's unknowns. `read` has the notes so far and the
fn fit(tc: &mut Tc, over: &Pattern, (wanted, its): (Val, Val), read: &mut Binds) -> Option<Fit> {
fn puts(tc: &mut Tc, arg: Open, val: Val) -> bool {
fn types_meet(tc: &mut Tc, wanted: Val, it: &Opened) -> bool {
impl Given {
impl Settling<'_> {
pub fn goes_in(tc: &mut Tc, arg: Open, val: Val, spares: bool) -> bool {
struct Choice {
struct Fit {
type Best = Option<(Choice, Option<u8>)>;
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Val, View};
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Vars};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::{No, Res, Tc};
use super::list::Given;
use super::open::{Open, is_own, marked, settle};
use super::settle::Settling;
}
}
}
}
}
}
}
}
