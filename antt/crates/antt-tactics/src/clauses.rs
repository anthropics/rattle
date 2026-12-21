














                        let field = self.m.proj(v, label);
                        self.fits(p, field, fit)
                    && all.all(|(p, &label)| {
                    *slot = v;
                    _ => own.and_then(|ty| Some(self.m.record_fields(ty)?.2)),
                    c == d && all.all(|(p, a)| self.fits(p, a, fit))
                    let mut all = patterns.iter().zip(fields.iter());
                    return self.m.same_literal(v, pattern);
                    View::Rec(its, _) => Some(its),
                    })
                .collect(),
                .map(|&p| self.m.later_with(at, &values, p))
                _ => return ty,
                binder => binder.err(),
                both.is_some_and(|((c, fields), (d, patterns))| {
                found[l] = self.m.later_with(Scope::empty(lv), &found[..l], value);
                if let Some(slot) = at.map(|k| &mut fit.found[k]).filter(|it| **it == Val::NONE) {
                if Machine::is_literal(v) && Machine::is_literal(pattern) {
                its == Some(labels)
                let (_, levels) = m.terms.def(f).filter(|it| it.0 == holder)?;
                let (f, args) = m.terms.app(t).unwrap_or((t, &[]));
                let args = args[usize::from(proof)..].iter();
                let args = Vec::from_iter(args.map(|&a| named(m, [d, holder], a)));
                let at = fit.levels.iter().position(|&it| it == level);
                let both = self.m.as_con(v).zip(self.m.as_con(pattern));
                let f = m.reference(Node::Def(d, levels));
                let its = match self.m.view(v) {
                let mut all = patterns.iter().zip(self.m.terms.labels(labels));
                let own = if v.neutral() { self.own_type(v) } else { None };
                let own = own.map(|ty| self.m.force(ty));
                let proof = (args.first()).is_some_and(|&it| matches!(m.node(it), Node::Star));
                let v = opened(self);
                let v = opened(self);
                Node::Let(_, value, body) => (Err(value), body),
                Node::Pi(dom, cod) => (Ok(dom), cod),
                None => return Some(it),
                None => self.rigid(made),
                Ok(ty) if matches!(self.m.node(ty), Node::PrfSort(_)) => Some(self.mk(Node::Star)),
                Some(_) => (u32::MAX, made),
                Some(m.out().app(f, &args))
                Some(next) => it = next,
                true
                }
                }
                })
                };
            (binder, ty) = match self.m.node(ty) {
            // (the record's earlier fields are binders too)
            _ => &[],
            _ => true,
            binders.push(binder);
            binders.resize(shared.len() + k, Err(self.mk(Node::Star)));
            free.all(|x| found[found.len() - 1 - x as usize] != Val::NONE)
            if let Some(value) = value.filter(|&t| told(self, &found[..l], t)) {
            let (level, x) = match value {
            let binder;
            let equation = self.beneath_binders(equation, &mut binders);
            let made = self.m.later_with(at, &values, value.or(binder.ok())?);
            let may = next.tag() == Tag::Call && self.reads_by_clauses(next, how);
            let mut binders = shared.clone();
            let mut free = tc.m.terms.all_free(t).into_iter();
            let next = self.m.open(it);
            let value = match binder {
            lets,
            lets.push(value);
            levels,
            levels.push(level);
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| {
            match may.then(|| self.by_one_clause(next, how)).flatten() {
            None => tc.m.force(v),
            patterns: patterns
            return known.clone();
            return None;
            right: self.under_its_own_name(d, right),
            self.clause(d, lv, &binders, equation)
            Some(how) => tc.head_form(v, how),
            Some(Node::RecTy(_, equations)) => equations,
            values.push(x);
            View::Con(..) | View::Nat(_) | View::Big | View::Char(_) | View::Str => {
            View::Rec(labels, patterns) => {
            View::Var(level) => {
            }
            }
            }
            }
            }
            })
            };
            };
            };
        (!self.locals.contains(&d)).then_some(())?;
        // (a variable that stands only in forced patterns is not found)
        // (computing picks the clause; the reading then finds its variables, with their calls folded)
        // (the definition that holds a sealed body may take a proof first)
        all
        all.iter().position(|it| self.fit(call, it, None).is_some())
        fits.then_some(fit.found)
        fn named(m: &mut Machine, [d, holder]: [DefId; 2], t: Tm) -> Tm {
        for &binder in over {
        for (l, value) in clause.lets.iter().enumerate() {
        holder.map_or(t, |holder| named(self.m, [d, holder], t))
        if let Some(known) = self.clauses.get(&(d, lv)) {
        let &[_, left, right] = self.m.terms.app(it)?.1 else {
        let (at, mut values) = (Scope::empty(lv), Vec::new());
        let (levels, found) = (&it.levels[..], vec![Val::NONE; it.levels.len()]);
        let (lv, args) = (Lenv::of(self.m.part(call, 0)), self.m.parts(call).from(1));
        let (mut fit, args) = (Fit { levels, found, how }, self.m.parts(call).from(1));
        let (mut lets, mut levels) = (Vec::new(), Vec::new());
        let all = match ty.map(|ty| self.m.node(self.beneath_binders(ty, &mut shared))) {
        let all = Rc::from_iter(all.iter().enumerate().filter_map(clause));
        let all = self.clauses_at(DefId(self.m.aux(call)), Lenv::of(self.m.part(call, 0)));
        let at = self.clause_that_fits(call)?;
        let clause = &self.clauses_at(DefId(self.m.aux(call)), lv)[at];
        let clause = |(k, &equation)| {
        let fits = it.patterns.len() <= args.len() && all.all(|(&p, a)| self.fits(p, a, &mut fit));
        let holder = self.holder(d).unwrap_or(d);
        let holder = self.holder(d);
        let it = self.m.eval_with(Scope::empty(lv), &found, clause.right);
        let kept = self.looks.clauses_of(self.m.outer_id(holder.0).1)?;
        let mut all = it.patterns.iter().zip(args.iter());
        let mut found = self.fit(call, clause, Some(how))?;
        let mut it = self.by_one_clause(call, how)?;
        let mut shared = Vec::new();
        let opened = |tc: &mut Self| match fit.how {
        let pattern = self.m.force(pattern);
        let patterns = written[usize::from(proof)..].iter();
        let proof = matches!(self.m.node(*written.first()?), Node::Star) && self.is_sealed(d);
        let told = |tc: &Self, found: &[Val], t| {
        let ty = self.clauses_of(d).map(|it| self.m.type_text(it));
        let written = self.m.terms.applied(left).1;
        loop {
        loop {
        match self.m.view(pattern) {
        self.clauses.insert((d, lv), all.clone());
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.spend(1);
        self.spend(found.len() as u64);
        self.spend(over.len() as u64);
        Some(Clause {
        Some(self.m.apps(it, args.from(clause.patterns.len()).iter()))
        Some(self.m.def_id(kept))
        told(self, &found, clause.right).then_some(())?;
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
        };
        };
    /// for each binder its value, if that is fixed, as a `let`'s or a proof's is; none for a variable
    /// for each binder the level of its rigid variable; `u32::MAX` if it has a value
    /// for each binder what stands for it; `NONE` until that is found
    /// the arguments on the left, with rigid variables put for the variables
    /// The definition that holds the written clauses of a function; of a sealed one, by the definition that holds its body.
    /// The equation `it`, under the binders `over`, as a clause of `d`.
    /// The number of the first clause that the call's arguments fit, as they compute.
    /// the reading that opens the arguments; none: they are computed
    /// The text with the sealed `d` in place of the definition that holds its body, and without the proof which that may take first.
    /// What lies under the binders of a type. Each is added to `binders`: `Ok` of a variable's type, `Err` of a `let`'s value.
    /// What stands for the clause's variables.
    /// What the call reads as by the clause that its arguments fit. If that is again a call which fits a clause, it is read on.
    /// Whether `v` fits the pattern. A pattern that comes to no variable, constructor, record or literal is forced by the types, and so fits.
    fn beneath_binders(&self, mut ty: Tm, binders: &mut Vec<Result<Tm, Tm>>) -> Tm {
    fn by_one_clause(&mut self, call: Val, how: Reading) -> Option<Val> {
    fn clause(&mut self, d: DefId, lv: Lenv, over: &[Result<Tm, Tm>], it: Tm) -> Option<Clause> {
    fn clauses_at(&mut self, d: DefId, lv: Lenv) -> Rc<[Clause]> {
    fn fit(&mut self, call: Val, it: &Clause, how: Option<Reading>) -> Option<Vec<Val>> {
    fn fits(&mut self, pattern: Val, v: Val, fit: &mut Fit) -> bool {
    fn under_its_own_name(&mut self, d: DefId, t: Tm) -> Tm {
    found: Vec<Val>,
    how: Option<Reading<'x>>,
    lets: Vec<Option<Tm>>,
    levels: &'x [u32],
    levels: Vec<u32>,
    patterns: Vec<Val>,
    pub fn clauses_of(&mut self, d: DefId) -> Option<DefId> {
    pub(crate) fn by_its_clause(&mut self, call: Val, how: Reading) -> Option<Val> {
    pub(crate) fn clause_that_fits(&mut self, call: Val) -> Option<usize> {
    right: Tm,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `h.@clauses`, a record of equations, so the recursive calls in a right side are still calls.
//! A call read as the right side of the clause that its arguments fit (s4 §4.13, "Where it looks"; s6 R6.8.8). The clauses of `h` come from the type of
/// A clause while it is matched against a call.
/// An equation under binders, from a call at patterns to the right side.
/// The clauses of a definition, read under given levels and symbols.
impl Tc<'_, '_> {
pub struct Clause {
pub type Clauses = Map<(DefId, Lenv), Rc<[Clause]>>;
struct Fit<'x> {
use antt_values::{DefId, Lenv, Machine, Map, Node, Scope, Tag, Tm, Val, View};
use crate::calls::Reading;
use crate::Tc;
use std::rc::Rc;
}
}
}
