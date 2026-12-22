
























                    let own = self.own_type(x)?;
                    ren.extra.level(l, at);
                    self.m.conv_ty(cx.depth as usize, own, its)
                    self.m.var(l as usize, var.ty)
                (labels == self.m.labels(ty)).then_some((ty, FIELDS, all))
                _ => {
                _ if Machine::is_literal(x) => self.is_of(cx, x, its),
                _ if self.is_untyped(x) => true,
                fits.then(|| (ty, self.m.con_ref(c).at, all))
                Key::Blank(_) => Val::NONE,
                Key::Rigid(l) => {
                known.insert(self.fold(all.get(k)), its);
                let (its, _, con, _) = self.m.con_of(c);
                let blank = it.blanks.iter().find(|it| it.0 == id)?;
                let fits = d == its && con.sort == sort && self.m.indices(ty).is_empty();
                let its = self.m.entry_type(ty, which, k, |_, j| all.get(j));
                return false;
                return held;
                return Some(false);
                Some((blank.1, it.values.len() as u32 - 1 - blank.2))
                Tag::Con | Tag::Con0 | Tag::Rec => self.held_by_fields(cx, (x, its), left)?,
                writing.put(k, var, note);
                }
                }
            (View::Con(c, _), View::Data(d, sort, ..)) => {
            (View::Rec(labels, _), View::RecTy(..) | View::Record(..)) => {
            .unwrap_or_else(|| self.is_of(cx, v, ty))
            _ => None,
            _ => None,
            _ if v.neutral() => self.m.type_of(v).some(),
            blanks: Vec::new(),
            for k in 0..all.len() {
            head.tag() == Tag::Var && self.m.type_of(head) == Val::NONE
            if !held {
            if !self.is_of(cx, v, ty) {
            if let Some(&(_, note)) = terms.iter().find(|it| it.0 == var.key) {
            if let Some(held) = self.held_at_sight(cx, v, ty) {
            Kind::FHCom | Kind::HComType => Some(self.m.part(v, 2)),
            let head = self.head_of(v);
            let held = match x.tag() {
            let its = self.m.entry_type(ty, which, k, |_, j| all.get(j));
            let x = self.fold(all.get(k));
            levels,
            ren,
            return false;
            return None;
            return None;
            return None;
            return self.m.conv_ty(cx.depth as usize, own, ty);
            return Some(t);
            return Some(true);
            return Some(v);
            return told;
            return true;
            self.blanks.push((id, var.own, k as u32));
            self.m.view(v),
            t = without_blanks(self.m, t, &|id| {
            values,
            values.push(match var.key {
            View::Lam(..) | View::Rec(..) | View::Con(..)
            }
            }
            }
            }
            }
            }
            }
            });
            });
            };
        &mut self,
        &mut self,
        &mut self,
        (ren.dst, ren.stamp) = (cx.depth + values.len() as u32, self.m.stamp());
        (v, ty): (Val, Val),
        );
        *left = left.checked_sub(1)?;
        // (a field's type is well formed once the fields before it are held)
        // (each value that is new to the table has cost a unit)
        // (with none of its own it is met when the walk comes to the head)
        cx: Cx,
        cx: Cx,
        cx: Cx,
        for (k, var) in vars.iter().enumerate() {
        for (var, at) in vars.iter().zip(cx.depth..) {
        for k in 0..all.len() {
        if !had.is_some_and(|had| self.m.conv_ty(cx.depth as usize, had, ty)) {
        if !m.terms.hole(t) {
        if let Key::Blank(id) = var.key {
        if let Some(own) = self.own_type(v) {
        if notes && let Some((ty, which, all)) = self.fields_at(v, ty) {
        if self.is_untyped(v) {
        if self.m.terms.hole(t) {
        if self.universe_of(cx, v) == Some(self.m.force(ty)) {
        if told.is_some() || untold || v.neutral() {
        if v.flags() & (OPEN | META) == 0 && levels.is_empty() {
        known: &mut Map<Val, Val>,
        let (head, args) = m.terms.applied(t);
        let (mut ren, mut values) = (Ren::own(cx), Vec::new());
        let (own, x) = put(id)?;
        let (ty, which, all) = self.fields_at(v, ty)?;
        let (View::Rec(_, all) | View::Con(_, all)) = self.m.view(v) else {
        let (View::Type(_) | View::Data(..) | View::Record(..)) = self.m.view(v) else {
        let began = self.m.meter.spent();
        let further = |id| put(id).map(|(own, x)| (own, x + under));
        let had = known.get(&v).copied();
        let l = self.m.sort_of(cx.depth, v).level().ok()?;
        let mut t = self.m.read(&it.ren, v).ok()?;
        let mut writing = self.writing(cx, vars, levels);
        let new = (self.m.meter.spent() - began) as usize;
        let Node::Blank(id) = m.node(head) else {
        let reach = self.m.reach(v, &mut self.matcher.types.reach);
        let rest = args.get(own as usize..).filter(|_| own > 0 || head == t)?;
        let rest = Vec::from_iter(rest.iter().map(|&it| without_blanks(m, it, &further)));
        let Some(ty) = self.own_type(v) else {
        let t = self.m.read_at(&Ren::own(cx), v, ty, cx.depth);
        let t = self.reading(cx, v).filter(|&t| self.m.infers(t))?;
        let t = self.written_over(it, v)?;
        let told = self.own_type(v).or_else(|| self.universe_of(cx, v));
        let ty = self.m.force(ty);
        let ty = self.m.force(ty);
        let untold = matches!(
        let v = self.fold(v);
        let v = self.fold(v);
        let v = self.fold(v);
        let v = self.fold(v);
        let x = m.out().var(x + under);
        levels: &'x [(u32, Level)],
        levels: &[(u32, Level)],
        match (self.m.view(v), self.m.view(ty)) {
        match self.m.kind_of(v)? {
        notes: bool,
        reach > RIGID
        self.held_at_sight(cx, v, ty)
        self.held_by_fields(cx, (v, ty), &mut { AT_SIGHT })
        self.infer(cx, t).ok()
        self.m.deeper();
        self.m.forget_renamings();
        self.m.holds_beside(size_of::<(Val, u32)>() * new);
        self.m.read(&Ren::own(cx), v).ok()
        self.values[k] = note;
        self.write_in(&writing, v)
        Some(it.value(self, t))
        Some(m.out().app(x, &rest))
        Some(self.m.universe_at(l))
        Some(self.with_levels(t, it.levels))
        Some(true)
        t.is_ok_and(|t| self.check(cx, t, ty).is_ok())
        tc.m.eval_with(self.ren.home().env, &self.values, t)
        terms: &[(Key, Val)],
        true
        ty.tag() == Tag::Data || ty.stuck() && self.head_of(ty).tag() == Tag::Var
        v.stuck() && self.m.type_of(v) == Val::NONE && {
        v: Val,
        vars: &[Var],
        vars: &[Var],
        Writing {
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
        };
        };
        };
        };
    ) -> bool {
    ) -> Option<Val> {
    ) -> Writing<'x> {
    /// [`Tc::held`] with a memory that the caller keeps: a value in `known` at a type that converts needs no check. If `notes`, and the value was found there
    /// `None` for λs, records, constructors, and what rests on an untyped variable.
    /// A type for any value that tells one: [`Tc::own_type`], the universe of a universe or a declared type, else by inference.
    /// From now on this stands for variable number `k`.
    /// Of a record value, or a constructor with no index, that has the form which `ty` asks for: the head form of `ty`, which of its telescopes has the fields, and these.
    /// Of a stuck head form: its type is a data type, or is headed by a variable.
    /// Of a term under its variables.
    /// Of a universe or a declared type: the universe in which it lies.
    /// Of what is built by record values and constructors with no index from literals and neutral values. `left`: how many more of
    /// or had to be checked whole, its fields are entered with their types, so that a long value is not checked again at each tail.
    /// The answer of [`Tc::held`], if the value need not be checked whole.
    /// the blanks that have notes, each with the number of its own arguments and its place in `values`
    /// the former may be gone into.
    /// The same, made cheap for constructors and records, and true of what is headed by a variable that was bound without a type.
    /// The type that a folded call, a stuck value or a formal composite carries.
    /// The value as a term of `cx`; `None` if it names a variable that is not there, such as a rigid one.
    /// The value as a term under the writing's variables.
    /// The value with the notes put in for variables and levels, evaluated in `cx`. A variable with no note stays. `None` if it names a rigid variable outside `vars`.
    /// Whether a rigid variable stands in the value, with nothing computed.
    /// Whether it is stuck on a variable that was bound without a type.
    /// Whether the value has the type.
    /// With no note yet.
    BlankId, Cx, FIELDS, Kind, Level, Machine, Map, Node, Reach, Ren, Run, Tag, Tm, Val, View,
    blanks: Vec<(BlankId, u32, u32)>,
    fn fields_at(&mut self, v: Val, ty: Val) -> Option<(Val, u32, Run<'h>)> {
    fn held_at_sight(&mut self, cx: Cx, v: Val, ty: Val) -> Option<bool> {
    fn held_by_fields(&mut self, cx: Cx, (v, ty): (Val, Val), left: &mut u32) -> Option<bool> {
    fn is_untyped(&mut self, v: Val) -> bool {
    fn universe_of(&mut self, cx: Cx, v: Val) -> Option<Val> {
    levels: &'x [(u32, Level)],
    m.meter.probe();
    m.rewrite(t, &mut |m, t, under| {
    pub fn has_no_eta(&mut self, v: Val) -> bool {
    pub fn held(&mut self, cx: Cx, v: Val, ty: Val) -> bool {
    pub fn held_in_turn(
    pub fn is_of(&mut self, cx: Cx, v: Val, ty: Val) -> bool {
    pub fn names_a_rigid(&mut self, v: Val) -> bool {
    pub fn own_type(&mut self, v: Val) -> Option<Val> {
    pub fn put(&mut self, k: usize, var: &Var, note: Val) {
    pub fn reading(&mut self, cx: Cx, v: Val) -> Option<Tm> {
    pub fn type_in(&mut self, cx: Cx, v: Val) -> Option<Val> {
    pub fn value(&self, tc: &mut Tc, t: Tm) -> Val {
    pub fn written_in(
    pub(super) fn write_in(&mut self, it: &Writing, v: Val) -> Option<Val> {
    pub(super) fn writing<'x>(
    pub(super) fn written_over(&mut self, it: &Writing, v: Val) -> Option<Tm> {
    reach: Reach,
    ren: Ren,
    values: Vec<Val>,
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The types of values, and values with notes put in.
/// How many constructors and records of a value are held to their types one by one.
/// Notes to be put into values. These are read under one more variable for each of a pattern's, and evaluated at what stands for it.
/// The term with a variable for each blank of which `put` gives the number of its own arguments, which go with it, and the variable's index.
/// What this file keeps for a call.
const AT_SIGHT: u32 = 64;
fn without_blanks(m: &mut Machine, t: Tm, put: &dyn Fn(BlankId) -> Option<(u32, u32)>) -> Tm {
impl Writing<'_> {
impl<'h> Tc<'_, 'h> {
pub(super) struct Kept {
pub(super) struct Writing<'x> {
use antt_values::value::{META, OPEN};
use antt_values::{
use crate::tc::{RIGID, Tc};
use super::{Key, Var};
}
}
}
}
}
};
