// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable under frames: projected, eliminated or applied.

use super::fit::Fit;
use super::under::beneath;
use super::{Frame, Spine, Var, Way};
use crate::tc::Tc;
use antt_values::{Cx, DefId, Kind, Val, View};
use std::mem::replace;

impl Fit<'_> {
    /// In a type only a projection is read, and under binders an application.
    pub fn framed(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
        let frames = &s.frames[var.own as usize..];
        self.kept.looks += 1;
        let reports = !(self.b.in_a_type || self.b.by_normal_forms);
        // (also where a variable with frames fits anything: the test may ask for the last try)
        let chance = matches!(frames[0], Frame::Elim(_))
            && reports
            && has_a_chance(
                tc,
                (frames, self.came_by.as_deref()),
                (t, self.followed == t),
            );
        if let Some(wild) = &mut self.wild {
            wild.push((var.key, t));
            return true;
        }
        let b = &mut *self.b;
        match frames[0] {
            Frame::Proj(_) => {
                let had = (b.missed.projected, replace(&mut self.missed_around, true));
                let yes = self.takes_the_front(tc, cx, var, s, t);
                (self.b.missed.projected, self.missed_around) = had;
                if !yes {
                    self.misses(tc, var.key);
                }
                yes
            }
            Frame::App(_) if self.under.is_some() => self.applied_under(tc, cx, var, s, t),
            _ if b.in_a_type => true,
            _ if b.by_normal_forms => self.takes_the_front(tc, cx, var, s, t),
            Frame::Elim(_) => {
                b.eliminated = true;
                b.may_fit_late |= chance;
                self.b.late && self.takes_the_front(tc, cx, var, s, t)
            }
            Frame::App(_) if self.vars.sides => false,
            Frame::App(_) => {
                b.applied.1 = true;
                b.missed.lasting |= b.applied.0;
                false
            }
            Frame::ExtApp(_) => false,
        }
    }

    /// The frames on the variable have to fit the last frames of a stuck place, and the variable stands for what lies before these.
    pub fn takes_the_front(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
        let (had, from) = (self.b.of(var.key).is_some(), var.own as usize);
        let projected = matches!(s.frames[from], Frame::Proj(_));
        let named = projected && !self.b.by_normal_forms;
        let Some((its, front)) = self.front(tc, t, s.frames.len() - from, named) else {
            return false;
        };
        if !self.frames(tc, cx, (s, from), (&its, front)) {
            return false;
        }
        // (a late fit at an eliminator has to bear a reading of the cases under their binders)
        let is_late = matches!(s.frames[from], Frame::Elim(_)) && !self.b.by_normal_forms;
        if is_late && self.under.is_none() {
