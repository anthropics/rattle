// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An unknown takes its value from something at hand that proves a premise which names it.

use super::{Instance, Seeker};
use crate::matcher::{Binds, Key, Var, Vars};
use crate::search::proof::{By, Head, Making, Proof};
use crate::tc::RIGID;
use antt_values::{Map, Val, View};
use std::rc::Rc;

/// What a way to an unknown takes of `fits`.
pub const A_WAY: u32 = 10;

/// Of a rule with unknowns: what has come of holding a premise against a term with its type.
pub type Settled = Map<(usize, Val, Val), Option<Instance>>;

impl Instance {
    fn unknowns(&self) -> Vec<Var> {
        let unknown = |k: usize| {
            let (key, ty) = (Key::Rigid(self.stands[k]), self.types[k]);
            self.is_unknown(k).then_some(Var { key, own: 0, ty })
        };
        (0..self.filled.len()).filter_map(unknown).collect()
    }
}

impl Seeker<'_, '_, '_> {
    /// The ways in which a rule with unknowns goes on, in their order, each with what it takes of `fits`.
    pub fn ways(&mut self, it: &Instance, known: &mut Settled) -> Vec<(u32, Instance)> {
        let (mut ways, all) = (Vec::new(), it.filled.len());
        let open = |&j: &usize| it.premise[j] && it.filled[j].is_none();
        for j in (it.from..all).filter(open) {
            let found = self.settled_by(it, j, known);
            if found.is_empty() {
                continue;
            }
            ways.extend(found.into_iter().map(|it| (A_WAY, it)));
            self.rules.search.met.later_premises |= j + 1 < all;
            if self.rules.search.may.any_premise && j + 1 < all {
                let mut on = it.clone();
                on.from = j + 1;
                ways.push((A_WAY, on));
            }
            break;
        }
        if ways.is_empty() && it.open.is_empty() {
            let by_refl = (it.from..all).filter(open);
            let found = by_refl.filter_map(|j| self.settled_by_refl(it, j)).next();
            ways.extend(found.map(|it| (A_WAY, it)));
        }
        let first = it.filled.iter().position(Option::is_none);
        let looked_up = |&k: &usize| it.from == 0 && it.is_unknown(k) && it.in_brackets(k);
        if let Some(k) = first.filter(looked_up).filter(|_| it.open.is_empty())
            && self.rules.search.looks_up
            && let Some(found) = self.tc.look_up(self.cx, it.types[k])
        {
            let mut next = it.clone();
            next.filled[k] = Some(Proof::plain(found));
            let laid = self.lay(&mut next, &[], &[]);
            ways.extend(
                laid.and_then(|()| self.may_keep(next))
                    .map(|it| (A_WAY, it)),
            );
        }
        ways
    }

    /// The rule with premise `j` proved by each term at hand that tells an unknown.
    fn settled_by(&mut self, it: &Instance, j: usize, known: &mut Settled) -> Vec<Instance> {
        let ty = it.types[j];
        if it.open.is_empty() && !self.tc.names_a_rigid(ty) {
            return Vec::new();
        }
        let head = self.tc.m.force(ty);
        let head = self.tc.head_of(head);
        if matches!(self.tc.m.view(head), View::Var(l) if l >= RIGID) {
            return Vec::new();
        }
        let (vars, mut found, mut names) = (it.unknowns(), Vec::new(), None);
        // (a face that bears on a value has made another value of it)
        let (lasts, held) = (it.open.is_empty(), self.cx.held());
        let sought = Rc::<[Key]>::from_iter(vars.iter().map(|it| it.key));
        for (proof, its) in self.at_hand() {
            if !self.goes_on() {
                break;
            }
            let mut tells = |seeker: &mut Self| {
                seeker.may_become(ty, its).then_some(())?;
                if let Some(known) = known.get(&(j, proof.val, its)) {
                    return known.clone();
                }
                let key = (ty, its, held, sought.clone());
                let told = seeker.rules.search.told.get(&key).filter(|_| lasts);
                let told = (told.cloned()).unwrap_or_else(|| seeker.told_by(it, &vars, (ty, its)));
                let came = told.as_ref().and_then(|noted| {
                    (*names.get_or_insert_with(|| seeker.names_an_unknown(it, j))).then_some(())?;
                    seeker.settled(it, (j, proof, its), noted)
                });
                if seeker.tc.steps() <= seeker.rules.breaks_off_at() {
                    seeker.tc.m.holds_beside(size_of::<Instance>());
                    known.insert((j, proof.val, its), came.clone());
                    (seeker.rules.search.told).extend(lasts.then_some((key, told)));
                }
                came
            };
            found.extend(match proof.by {
                By::Given(k) => self.looks_at(k, tells),
                _ => tells(self),
            });
        }
        found
    }

    /// What may prove a premise that names an unknown, with its type: listed terms, hypotheses, fields and made facts, listed constants.
    fn at_hand(&mut self) -> Vec<(Proof, Val)> {
        let (listed, givens) = (self.listed(), &self.rules.has.givens);
        let mut all = Vec::from_iter((0..listed).map(|k| self.given_at(k)));
