// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call read as the right side of the clause that its arguments fit (s4 §4.13, "Where it looks"; s6 R6.8.8). The clauses of `h` come from the type of
//! `h.@clauses`, a record of equations, so the recursive calls in a right side are still calls.

use crate::Tc;
use crate::calls::Reading;
use antt_values::{DefId, Lenv, Machine, Map, Node, Scope, Tag, Tm, Val, View};
use std::rc::Rc;

/// The clauses of a definition, read under given levels and symbols.
pub type Clauses = Map<(DefId, Lenv), Rc<[Clause]>>;

/// An equation under binders, from a call at patterns to the right side.
pub struct Clause {
    /// for each binder its value, if that is fixed, as a `let`'s or a proof's is; none for a variable
    lets: Vec<Option<Tm>>,
    /// the arguments on the left, with rigid variables put for the variables
    patterns: Vec<Val>,
    /// for each binder the level of its rigid variable; `u32::MAX` if it has a value
    levels: Vec<u32>,
    right: Tm,
}

/// A clause while it is matched against a call.
struct Fit<'x> {
    levels: &'x [u32],
    /// for each binder what stands for it; `NONE` until that is found
    found: Vec<Val>,
    /// the reading that opens the arguments; none: they are computed
    how: Option<Reading<'x>>,
}

impl Tc<'_, '_> {
    /// The definition that holds the written clauses of a function; of a sealed one, by the definition that holds its body.
    pub fn clauses_of(&mut self, d: DefId) -> Option<DefId> {
        (!self.locals.contains(&d)).then_some(())?;
        let holder = self.holder(d).unwrap_or(d);
        let kept = self.looks.clauses_of(self.m.outer_id(holder.0).1)?;
        Some(self.m.def_id(kept))
    }

    fn clauses_at(&mut self, d: DefId, lv: Lenv) -> Rc<[Clause]> {
        if let Some(known) = self.clauses.get(&(d, lv)) {
            return known.clone();
        }
        let ty = self.clauses_of(d).map(|it| self.m.type_text(it));
        let mut shared = Vec::new();
        let all = match ty.map(|ty| self.m.node(self.beneath_binders(ty, &mut shared))) {
            Some(Node::RecTy(_, equations)) => equations,
            _ => &[],
        };
        let clause = |(k, &equation)| {
            // (the record's earlier fields are binders too)
            let mut binders = shared.clone();
            binders.resize(shared.len() + k, Err(self.mk(Node::Star)));
            let equation = self.beneath_binders(equation, &mut binders);
            self.clause(d, lv, &binders, equation)
        };
        let all = Rc::from_iter(all.iter().enumerate().filter_map(clause));
        self.clauses.insert((d, lv), all.clone());
        all
    }

    /// What lies under the binders of a type. Each is added to `binders`: `Ok` of a variable's type, `Err` of a `let`'s value.
    fn beneath_binders(&self, mut ty: Tm, binders: &mut Vec<Result<Tm, Tm>>) -> Tm {
        loop {
            let binder;
            (binder, ty) = match self.m.node(ty) {
                Node::Pi(dom, cod) => (Ok(dom), cod),
                Node::Let(_, value, body) => (Err(value), body),
                _ => return ty,
            };
            binders.push(binder);
        }
    }

    /// The equation `it`, under the binders `over`, as a clause of `d`.
    fn clause(&mut self, d: DefId, lv: Lenv, over: &[Result<Tm, Tm>], it: Tm) -> Option<Clause> {
        let &[_, left, right] = self.m.terms.app(it)?.1 else {
            return None;
        };
        self.spend(over.len() as u64);
        let (at, mut values) = (Scope::empty(lv), Vec::new());
        let (mut lets, mut levels) = (Vec::new(), Vec::new());
        for &binder in over {
            let value = match binder {
                Ok(ty) if matches!(self.m.node(ty), Node::PrfSort(_)) => Some(self.mk(Node::Star)),
                binder => binder.err(),
            };
            let made = self.m.later_with(at, &values, value.or(binder.ok())?);
            let (level, x) = match value {
                Some(_) => (u32::MAX, made),
                None => self.rigid(made),
            };
            lets.push(value);
            levels.push(level);
            values.push(x);
        }
        let written = self.m.terms.applied(left).1;
        // (the definition that holds a sealed body may take a proof first)
        let proof = matches!(self.m.node(*written.first()?), Node::Star) && self.is_sealed(d);
        let patterns = written[usize::from(proof)..].iter();
        Some(Clause {
            patterns: patterns
                .map(|&p| self.m.later_with(at, &values, p))
                .collect(),
            lets,
            levels,
            right: self.under_its_own_name(d, right),
        })
    }

    /// The text with the sealed `d` in place of the definition that holds its body, and without the proof which that may take first.
    fn under_its_own_name(&mut self, d: DefId, t: Tm) -> Tm {
