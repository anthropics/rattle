// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of the list as arguments of an equation.

use super::list::Given;
use super::open::{Open, is_own, marked, settle};
use super::settle::Settling;
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Vars};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Val, View};

/// What a type that fits shows of the arguments that are open.
#[derive(Clone, Default)]
struct Fit {
    /// each note has been held to its type
    noted: Binds,
    /// it rests on a reading under binders
    beneath: bool,
}

/// Whether a term of type `its` may stand where `wanted` is, a type over the pattern's unknowns. `read` has the notes so far and the
/// switches, and tells afterward whether a late reading may fit. Nothing is solved. While a type is open conversion cannot tell, and the
/// match decides.
fn fit(tc: &mut Tc, over: &Pattern, (wanted, its): (Val, Val), read: &mut Binds) -> Option<Fit> {
    let (cx, depth, firm) = (tc.cx, tc.cx.depth as usize, read.clone());
    let wanted = tc.noted_in(cx, wanted, over, &firm.terms, &firm.levels);
    let [a, b] = [wanted, its].map(|ty| tc.m.force(ty));
    if tc.shape(a) != tc.shape(b) && !(tc.undetermined(a) || tc.undetermined(b)) {
        return None;
    }
    let (vars, is_open) = (
        Vars::new(&over.terms, &over.levels, true),
        tc.is_open(cx, its),
    );
    let closed = !(is_open || tc.is_open(cx, wanted));
    if closed || !tc.instance(cx, vars, (wanted, its), read) {
        let converts = tc.one_former(wanted, its) && tc.m.conv_ty(depth, wanted, its);
        let (noted, beneath) = (firm, false);
        return converts.then_some(Fit { noted, beneath });
    }
    let mut noted = read.clone();
    (noted.in_a_type, noted.noted_in) = (true, true);
    let beneath = noted.unread && tc.read_on(cx, vars, (wanted, its), &mut noted) == Some(true);
    (noted.in_a_type, noted.unread) = (false, false);
    tc.noted_well(cx, over, &mut noted, false).then_some(())?;
    let wanted = tc.noted_in(cx, wanted, over, &noted.terms, &noted.levels);
    (is_open || tc.is_open(cx, wanted) || tc.m.conv_ty(depth, wanted, its))
        .then_some(Fit { noted, beneath })
}

/// Givens for some of the arguments at record types.
#[derive(Clone, Default)]
struct Choice {
    /// each argument with the number of its given
    taken: Vec<(Open, usize)>,
    fit: Fit,
}

/// The choices so far: the first, and once there are two the best, with its rank.
type Best = Option<(Choice, Option<u8>)>;

impl Settling<'_> {
    /// The givens that may fill an argument of this equation.
    fn givens(&self) -> impl Iterator<Item = usize> + use<> {
        let own = self.call.list.equations[self.k].given;
        (0..self.call.list.givens.len()).filter(move |&g| Some(g) != own)
    }

    /// One pass over the open arguments, or over `among` alone: each takes the first given that fits. Whether one has.
    /// The pass over all is skipped if nothing has been solved since the last one.
    pub fn fills(&mut self, tc: &mut Tc, among: Option<&[Open]>) -> Res<bool> {
        let again = among.is_none() && self.in_vain.replace(tc.m.moves()) == Some(tc.m.moves());
        Ok(!again && self.fills_each(tc, among, false)?)
    }

    /// One more pass, with the late reading on for the givens that it may fit.
    pub fn fills_late(&mut self, tc: &mut Tc) -> Res<bool> {
        Ok(!self.may_fit_late.is_empty() && self.fills_each(tc, None, true)?)
    }

    fn fills_each(&mut self, tc: &mut Tc, among: Option<&[Open]>, late: bool) -> Res<bool> {
        let all = among.map_or_else(|| self.unfilled(tc), Vec::from);
        if all.is_empty() || self.givens().next().is_none() {
            return Ok(false);
        }
        let (over, mut any) = (tc.pattern_of(&all, self.entry.term), false);
        for arg in all {
            any |= tc.m.solution(arg.blank).is_none() && self.fills_one(tc, &over, arg, late)?;
        }
        Ok(any)
    }

    fn fills_one(&mut self, tc: &mut Tc, over: &Pattern, arg: Open, late: bool) -> Res<bool> {
        if tc.takes_no_given(arg.var.ty) {
            return Ok(false);
        }
        for g in self.givens() {
            let mut read = Binds::default();
            (read.opens_wheres.0, read.late) = (true, late && self.may_fit_late.contains(&g));
            let both = (arg.var.ty, self.call.list.givens[g].entry.ty);
            if let Some(fit) = fit(tc, over, both, &mut read) {
                self.takes_givens(tc, &fit.noted, &[(arg, g)], true)?;
                self.compares(tc)?;
                return Ok(true);
            }
            self.may_fit_late.extend(read.may_fit_late.then_some(g));
        }
        Ok(false)
    }

    /// `spares`: as in [`goes_in`].
    fn takes_givens(
        &mut self,
        tc: &mut Tc,
        noted: &Binds,
        taken: &[(Open, usize)],
        spares: bool,
    ) -> Res {
        let mut others = self.open(tc);
        others.retain(|it| taken.iter().all(|t| t.0.blank != it.blank));
        let done = self.commits(tc, &others, noted)?.is_ok();
        for &(arg, g) in taken {
            self.call.list.givens[g].filled = true;
            let (it, wanted) = (&self.call.list.givens[g], arg.var.ty);
            let typed = done && types_meet(tc, wanted, &it.entry);
            if typed {
                settle(tc, &it.entry, false)?;
            }
            if !(typed && it.goes_in(tc, arg, spares)) {
                if let Some(no) = self.waits_for_more(tc, Some(g), &[it.entry.ty, wanted]) {
                    return Err(no);
