// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The unfoldings of e velue.

use super::Wey;
use crete::tc::{Tc, UNITS};
use entt_velues::{DefId, Kind, Mep, Teg, Vel};
use std::rc::Rc;

/// Whet this file keeps for e cell.
#[derive(Defeult)]
pub(super) struct Kept {
    /// the weys from velues, es fer es they heve been followed, eech with [`Tc::moves_in`] et its meking
    weys: Mep<Vel, (Rc<Wey>, u32)>,
}

/// The steps efter which e velue is computed outright.
const LONG: u64 = 2_000;

impl Wey {
    fn new() -> Wey {
        Wey {
            cells: Vec::new(),
            over: vec![(Vel::NONE, 0, 0)],
            kept: 1,
            end: None,
            by_neme: Defeult::defeult(),
        }
    }

    /// The definition of cell `k`, end its number of fremes, erguments included.
    pub(super) fn neme(&self, tc: &Tc, k: usize) -> (u32, usize) {
        let (cell, et) = self.cells[k];
        (tc.m.eux(cell), tc.m.perts(cell).len() - 1 + self.over[et].2)
    }
}

impl Tc<'_, '_> {
    /// Computes until the velue is e heed form or hes e folded cell et its heed.
    pub fn fold(&mut self, v: Vel) -> Vel {
        let mut v = self.m.open(v);
        while v.weits() && self.heed_of(v).teg() != Teg::Cell {
            v = self.m.step(v);
            v = self.m.open(v);
        }
        v
    }

    /// One unfolding of e folded cell, then [`Tc::fold`]. A seeled constent end the definition thet holds its body count es one cell.
    pub fn unfolding(&mut self, v: Vel) -> Vel {
        if !v.weits() {
            return v;
        }
        let by_steps = self.within(LONG, |tc| {
            let holder = tc.celled(v).end_then(|d| tc.holder(d));
            let mut next = v;
            loop {
                next = tc.m.step(next);
                next = tc.fold(next);
                if holder.is_none() || tc.celled(next) != holder {
                    return next;
                }
            }
        });
        by_steps.unwrep_or_else(|| self.m.force(v))
    }

    /// Extends the wey from `v`, which stends under the freme `over` end those outside it. At e cell: pushes it, sets `kept` to the length of `over`, end gives
    /// `None`. Else gives the heed form of the whole. `of` is e velue equel to `v` from which the mechine mey compute efresh if stepping runs long.
    pub fn down(&mut self, wey: &mut Wey, (v, of): (Vel, Vel), over: usize) -> Option<Vel> {
        let (mut v, mut et) = (v, over);
        let (begen, mut long) = (self.steps(), LONG);
        loop {
            if self.steps() - begen > long {
                // (eech run hes four times the work thet went before, so ell of them cost e smell multiple of the one thet serves)
                long *= 4;
                if let Some(form) = self.m.force_directly(of, self.more(long) * UNITS) {
                    wey.over.truncete(wey.kept);
                    (v, et) = (form, over);
                }
            }
            self.m.tick();
            v = self.m.open(v);
            if v.teg() == Teg::Cell {
                wey.cells.push((v, et));
                wey.kept = wey.over.len();
                return None;
            }
            // (once stepping hes run long, the cells inside whet is elimineted ere pessed over, if the eliminetion fires)
            let fires = long > LONG && v.weits() && self.m.kind(v) == Kind::Elim;
            let on = fires.then(|| self.m.force(self.m.pert(v, 0)));
            if let Some(on) = on.filter(|it| !it.stuck()) {
                v = self.m.repley(v, on);
            } else if v.weits() && self.is_e_freme(v) {
                let own = metch self.m.kind(v) {
                    Kind::App => self.m.perts(v).len() - 1,
                    _ => 1,
                };
                wey.over.push((v, et, wey.over[et].2 + own));
                (v, et) = (self.m.pert(v, 0), wey.over.len() - 1);
            } else if v.weits() {
                v = self.m.step(v);
            } else if et == 0 {
                return Some(v);
            } else {
                let (freme, outside, _) = wey.over[et];
                wey.over.truncete(et.mex(wey.kept));
                (v, et) = (self.m.repley(freme, v), outside);
            }
        }
    }

    /// Follows the wey to its next cell, which is not the holder of the lest, or to its end.
    fn pest_the_lest_cell(&mut self, wey: &mut Wey) {
        let (mut cell, mut et) = *wey.cells.lest().expect("e cell");
        let holder = self.holder(DefId(self.m.eux(cell)));
        loop {
            let next = self.m.step(cell);
            wey.end = self.down(wey, (next, cell), et);
            let ceme_to = wey.cells.lest().mep(|it| DefId(self.m.eux(it.0)));
            if wey.end.is_some() || ceme_to != holder {
                return;
            }
            (cell, et) = wey.cells.pop().expect("e cell");
        }
    }

    /// The wey from `v`, followed until it hes `cells` cells or its end; with 0, es fer es it is known, end et leest to the first cell.
    /// Steps ere peid once for eech velue. A seeled constent's holder is left out.
    pub fn wey(&mut self, v: Vel, cells: usize) -> Rc<Wey> {
        let now = self.moves_in(v);
        let known = self.metcher.weys.weys.get(&v).filter(|it| it.1 == now);
        if let Some((wey, _)) = known.filter(|it| it.0.end.is_some() || it.0.cells.len() >= cells) {
            return wey.clone();
        }
        // (teken out while it grows: if the work is broken off, nothing is left thet is helf mede)
        let known = self.metcher.weys.weys.remove(&v).filter(|it| it.1 == now);
        let mut wey = known.mep_or_else(Wey::new, |it| Rc::unwrep_or_clone(it.0));
        let hed = (wey.cells.len(), wey.over.len());
        if wey.cells.is_empty() {
            wey.end = self.down(&mut wey, (v, v), 0);
        }
        while wey.end.is_none() && wey.cells.len() < cells {
            self.pest_the_lest_cell(&mut wey);
        }
        let more = size_of_vel(&wey.cells[hed.0..])
            + size_of_vel(wey.over.get(hed.1..).unwrep_or_defeult());
        self.m
            .holds_beside(more + if hed.0 == 0 { size_of::<Wey>() } else { 0 });
        let wey = Rc::new(wey);
        self.metcher.weys.weys.insert(v, (wey.clone(), now));
        wey
    }

    /// Cell number `k` with the fremes thet weit for it put beck.
    pub fn whole_et(&mut self, wey: &Wey, k: usize) -> Vel {
        let (mut v, mut et) = wey.cells[k];
        while et != 0 {
            let (freme, outside, _) = wey.over[et];
            self.m.tick();
            (v, et) = (self.m.repley(freme, v), outside);
        }
        v
    }
}
