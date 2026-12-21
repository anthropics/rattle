// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of values, and values with notes put in.

use super::{Key, Var};
use crate::tc::{RIGID, Tc};
use antt_values::value::{META, OPEN};
use antt_values::{
    BlankId, Cx, FIELDS, Kind, Level, Machine, Map, Node, Reach, Ren, Run, Tag, Tm, Val, View,
};

/// How many constructors and records of a value are held to their types one by one.
const AT_SIGHT: u32 = 64;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    reach: Reach,
}

/// Notes to be put into values. These are read under one more variable for each of a pattern's, and evaluated at what stands for it.
pub(super) struct Writing<'x> {
    ren: Ren,
    values: Vec<Val>,
    /// the blanks that have notes, each with the number of its own arguments and its place in `values`
    blanks: Vec<(BlankId, u32, u32)>,
    levels: &'x [(u32, Level)],
}

impl Writing<'_> {
    /// Of a term under its variables.
    pub fn value(&self, tc: &mut Tc, t: Tm) -> Val {
        tc.m.eval_with(self.ren.home().env, &self.values, t)
    }

    /// From now on this stands for variable number `k`.
    pub fn put(&mut self, k: usize, var: &Var, note: Val) {
        self.values[k] = note;
        if let Key::Blank(id) = var.key {
            self.blanks.push((id, var.own, k as u32));
        }
    }
}

impl<'h> Tc<'_, 'h> {
    /// The value as a term of `cx`; `None` if it names a variable that is not there, such as a rigid one.
    pub fn reading(&mut self, cx: Cx, v: Val) -> Option<Tm> {
        self.m.read(&Ren::own(cx), v).ok()
    }

    /// Whether a rigid variable stands in the value, with nothing computed.
    pub fn names_a_rigid(&mut self, v: Val) -> bool {
        let began = self.m.meter.spent();
        let reach = self.m.reach(v, &mut self.matcher.types.reach);
        // (each value that is new to the table has cost a unit)
        let new = (self.m.meter.spent() - began) as usize;
        self.m.holds_beside(size_of::<(Val, u32)>() * new);
        reach > RIGID
    }

    /// The value with the notes put in for variables and levels, evaluated in `cx`. A variable with no note stays. `None` if it names a rigid variable outside `vars`.
    pub fn written_in(
        &mut self,
        cx: Cx,
        v: Val,
        vars: &[Var],
        terms: &[(Key, Val)],
        levels: &[(u32, Level)],
    ) -> Option<Val> {
        if v.flags() & (OPEN | META) == 0 && levels.is_empty() {
            return Some(v);
        }
        let mut writing = self.writing(cx, vars, levels);
        for (k, var) in vars.iter().enumerate() {
            if let Some(&(_, note)) = terms.iter().find(|it| it.0 == var.key) {
                writing.put(k, var, note);
            }
        }
        self.write_in(&writing, v)
    }

    /// With no note yet.
    pub(super) fn writing<'x>(
        &mut self,
        cx: Cx,
        vars: &[Var],
        levels: &'x [(u32, Level)],
    ) -> Writing<'x> {
        let (mut ren, mut values) = (Ren::own(cx), Vec::new());
        for (var, at) in vars.iter().zip(cx.depth..) {
            values.push(match var.key {
                Key::Rigid(l) => {
                    ren.extra.level(l, at);
                    self.m.var(l as usize, var.ty)
                }
                Key::Blank(_) => Val::NONE,
            });
        }
        self.m.forget_renamings();
        (ren.dst, ren.stamp) = (cx.depth + values.len() as u32, self.m.stamp());
        Writing {
            ren,
            values,
            blanks: Vec::new(),
            levels,
        }
    }

    pub(super) fn write_in(&mut self, it: &Writing, v: Val) -> Option<Val> {
        let t = self.written_over(it, v)?;
        Some(it.value(self, t))
    }

    /// The value as a term under the writing's variables.
    pub(super) fn written_over(&mut self, it: &Writing, v: Val) -> Option<Tm> {
        let mut t = self.m.read(&it.ren, v).ok()?;
        if self.m.terms.hole(t) {
            t = without_blanks(self.m, t, &|id| {
                let blank = it.blanks.iter().find(|it| it.0 == id)?;
                Some((blank.1, it.values.len() as u32 - 1 - blank.2))
            });
        }
        Some(self.with_levels(t, it.levels))
    }

    /// The type that a folded call, a stuck value or a formal composite carries.
    pub fn own_type(&mut self, v: Val) -> Option<Val> {
        match self.m.kind_of(v)? {
            Kind::FHCom | Kind::HComType => Some(self.m.part(v, 2)),
            _ if v.neutral() => self.m.type_of(v).some(),
            _ => None,
        }
    }

    /// A type for any value that tells one: [`Tc::own_type`], the universe of a universe or a declared type, else by inference.
    /// `None` for λs, records, constructors, and what rests on an untyped variable.
    pub fn type_in(&mut self, cx: Cx, v: Val) -> Option<Val> {
        let v = self.fold(v);
        let told = self.own_type(v).or_else(|| self.universe_of(cx, v));
        let untold = matches!(
            self.m.view(v),
            View::Lam(..) | View::Rec(..) | View::Con(..)
        );
        if told.is_some() || untold || v.neutral() {
            return told;
        }
        let t = self.reading(cx, v).filter(|&t| self.m.infers(t))?;
        self.infer(cx, t).ok()
    }
