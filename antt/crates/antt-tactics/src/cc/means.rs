




















                    .iter()
                    .map(|it| (self.tc.m.eval_in(cx.env, it.0), it.1)),
                    .then(|| cc.some_proof(&MANNERS, &mut tried).ok())?
                    let root = self.inferred(roots[it.root].0, roots[it.root].1);
                    let term = found.projected(self.tc, it, root);
                    paths.push((term, it.ty, (it.root < listed).then_some(it.root)));
                    return Ok(it);
                ..Manner::FIRST
                at_once: false,
                By::Field(_) | By::Law { .. }
                by_parts,
                cc.closes_anew()
                cc.s.left_out = Some(it);
                Err(first) => first,
                if (self.tc.check(self.cx, path, self.goal.path)).is_ok() {
                if self.stated(it.ty).is_some() && !self.tc.is_open(cx, it.value) {
                let path = self.tc.path(it.body);
                None => break first,
                None => Came::IllTyped(first, how),
                None => return Came::IllTyped(first, "NotSinceTheStepsWereSpent"),
                None => return Came::IllTyped(first, "WithoutSome"),
                None if self.s.late.has_run => Came::Apart,
                Ok(it) => return Came::Proof(it),
                return self.joined();
                return true;
                roots
                s.classes.join(it.sides[0], it.sides[1], Why::By(e));
                self.s.equations[*e as usize].by,
                self.takes(term, ends, By::Field(of));
                self.tries(Self::in_full)?;
                self.tries_late()?;
                Some(false) => return Came::Apart,
                Some(it) => Came::Proof(it),
                Some(None) => {}
                Some(None) => {}
                Some(Some(it)) => return Came::Proof(it),
                Some(Some(it)) => return Came::Proof(it),
                Some(true) => {}
                }
                }
            "NothingToLeaveOut"
            "WithoutEach"
            && let Came::Proof(it) = self.proof()
            (self.fields, self.missed) = (Some(paths), found.missed);
            )
            );
            ..it
            // (the walk has bounds, and what was bound last is nearest to the goal)
            at_once,
            by_parts,
            carries,
            cc.shares.small && cc.shares.ran_out
            compares: false,
            compares: true,
            first.get_or_insert(it);
            for it in &found.fields {
            from_the_end,
            if it.is_given(s.left_out, s.plain) {
            if let Some(ends) = self.stated(ty) {
            if self.close() || self.computes_all() || cut(self) {
            if self.computes_all() {
            if self.seeks_instances_widely() {
            if tried.insert(it.body) {
            let (listed, cx) = (self.listed.len(), self.cx);
            let body = self.read_off(from, ty, manner).body;
            let first = match self.some_proof(&MANNERS[..1], &mut tried) {
            let found = crate::fields::of(self.tc, cx.depth, &values);
            let it = self.read_off(self.goal.sides, ty, manner);
            let manner = Manner {
            let mut paths = Vec::new();
            let mut roots = self.listed.clone();
            let path = self.tc.path(body);
            let values = Vec::from_iter(
            let without = |cc: &mut Self| {
            match self.aside(upto, without) {
            match self.aside(upto, |cc| cc.some_proof(&MANNERS[1..], &mut tried).ok()) {
            match self.gives_up_a_law(&first) {
            matches!(
            None | Some(Came::Apart) => Ok(()),
            return Came::Proof(it);
            return Err(proof);
            return false;
            return Ok(());
            return self.joined();
            return self.proof_with_instances();
            return self.tries(Self::ahead);
            return Some(it);
            return term;
            return true;
            roots.extend(self.hypotheses().into_iter().rev());
            self.by_lambdas()?;
            self.outside_in()?;
            self.s = before;
            self.shares.anew(false);
            self.shares.anew(small);
            self.tc.check(self.cx, path, stated).is_ok()
            self.tries(Self::in_full)?;
            self.tries_late()?;
            self.tries_late()?;
            Some(came) => Err(came),
            Some(Came::IllTyped(first, how)) => Err(match self.plain_proof(&first) {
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
            }),
            };
            };
            };
        &mut self,
        (!self.for_search && refused.takes().iter().any(by)).then_some(())?;
        (s.computed.iter()).for_each(|&[a, b]| s.classes.join(a, b, Why::Computes));
        (self.s, self.shares) = before;
        (self.s, self.shares.small) = (before, small);
        (self.s.plain, self.s.laws.on) = (true, false);
        // (the steps that fields bring have not come with them, if they came early)
        [false, true].into_iter().any(|by_parts| {
        before < self.s.equations.len()
        Came::IllTyped(first, how)
        done
        Err(first.expect("a manner"))
        for &it in taken.iter().rev() {
        for &manner in manners {
        for (it, e) in s.equations.iter().zip(0..) {
        for (term, ty, of) in self.paths_among_fields().to_vec() {
        if !cut {
        if !matches!(done, Some(Some(_))) {
        if (self.closes_anew() || self.computes_all())
        if cut {
        if had_fields && self.shares.spent_ones() > met && self.shares.once_more() {
        if let Some(Err(proof @ Came::Proof(_))) = crate::tc::within(self, |cc| cc.tc, steps, work)
        if let Some(Some(it)) = self.aside(upto, |cc| cc.some_proof(&comparing, &mut tried).ok()) {
        if self.an_entry_waits() {
        if self.an_entry_waits() {
        if self.close() || self.ahead_at_length() || self.computing_fields_and_laws() {
        if self.computes_all() || cut(self) {
        if self.fields.is_none() {
        if self.for_search {
        if self.takes_the_fields() {
        if self.tc.m.infers(term) {
        if std::mem::replace(&mut self.s.has_fields, true) {
        let (before, small) = (self.s.clone(), self.shares.small);
        let (left, before) = (upto.saturating_sub(self.tc.steps()), self.s.clone());
        let (mut tried, upto) = (Set::default(), self.tc.steps() + FOR_OTHER_PROOFS);
        let (small, cut) = (self.shares.small, |cc: &Self| {
        let (ty, mut first) = (self.written(self.goal.ty, Val::NONE), None);
        let [family, a, b] = [ty, self.s.graph[from[0]].term, self.s.graph[from[1]].term];
        let before = (self.s.clone(), self.shares.clone());
        let before = self.s.equations.len();
        let by = |e: &u32| {
        let comparing = MANNERS.map(|it| Manner {
        let cut = self.shares.ran_out;
        let done = crate::tc::within(self, |cc| cc.tc, left, work);
        let equation = |e: u32| &self.s.equations[e as usize];
        let family = self.tc.m.shift(family, 1);
        let first = loop {
        let given = |e: &u32| !matches!(equation(*e).by, By::Law { .. });
        let had_fields = (self.s.equations.iter()).any(|it| matches!(it.by, By::Field(_)));
        let how = if taken.is_empty() {
        let met = self.shares.spent_ones();
        let s = &mut self.s;
        let stated = self.tc.m.eval_in(self.cx.env, stated);
        let stated = self.tc.path_type(family, a, b);
        let taken = first.takes().into_iter().filter(given);
        let taken = Vec::from_iter(taken.map(|e| equation(e).term));
        let ty = self.tc.m.quote(self.cx, ty);
        let ty = self.ty(from[0]);
        let ty = self.written(ty, Val::NONE);
        let unions = self.s.classes.unions;
        let work = |cc: &mut Self| cc.tries(means);
        Manner {
        manner(false, false, false, false),
        manner(false, false, false, true),
        manner(false, false, true, false),
        manner(false, true, false, false),
        manner(true, false, false, false),
        manner(true, false, false, true),
        manner(true, false, true, false),
        manner(true, true, false, false),
        match means(self).then(|| self.proof()) {
        None
        Ok(())
        s.classes = Classes::of(&s.graph);
        s.forms.joined_by_eta = 0;
        self.by_lambdas()?;
        self.close()
        self.close() || unions < self.s.classes.unions && self.computes_all()
        self.computes_the_sides()
        self.computing_fields_and_laws() || self.computes_the_sides()
        self.fields.as_deref().expect("walked")
        self.in_order().err().unwrap_or(Came::Apart)
        self.last_try()
        self.s.laws.on = true;
        self.shares.anew(false);
        self.shares.anew(false);
        self.shares.anew(true);
        self.shares.reads_long_types = true;
        self.shares.reads_long_types = true;
        self.tc.mk(Node::The(ty, term))
        self.tries(Self::ahead)?;
        self.tries(Self::cheaply)?;
        self.tries(Self::close)?;
        self.tries(Self::in_full)?;
        self.tries_late()?;
        upto: u64,
        work: impl FnOnce(&mut Self) -> Option<T>,
        {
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
        } else {
        })
        });
        });
        };
        };
        };
    ) -> Option<Option<T>> {
    /// `Err`: what it has come to before the last means.
    /// A means that counts only if its proof checks, and else leaves nothing behind.
    /// A means, which tells whether it has joined the sides.
    /// A proof by the list, the hypotheses and computing alone, in the place of one through a field or a law that was refused.
    /// an entry is at fault
    /// The classes anew, from the equations but the one that is left out, and from what was computed. Whether the sides are joined.
    /// The fields of hypotheses and listed terms that are paths, each with its type and the number of the listed term that has it.
    /// The first of the proofs in these manners that is new and checks; else the first.
    /// the first proof, and what else was tried
    /// The sides are joined.
    /// The term, with its type written if the kernel would not infer it.
    /// What `work` finds in the steps up to this count; if it finds nothing, it leaves nothing behind. `None`: it was broken off.
    /// Whether a proof that the two are equal checks.
    /// Whether they gave an equation.
    [
    ]
    Apart,
    const fn manner(by_parts: bool, at_once: bool, from_the_end: bool, carries: bool) -> Manner {
    fn cheaply(&mut self) -> bool {
    fn computing_fields_and_laws(&mut self) -> bool {
    fn in_full(&mut self) -> bool {
    fn in_order(&mut self) -> Result<(), Came> {
    fn plain_proof(&mut self, refused: &Proof) -> Option<Proof> {
    fn proof(&mut self) -> Came {
    IllTyped(Proof, &'static str),
    No(Box<crate::No>),
    Proof(Proof),
    pub fn are_shown_equal(&mut self, from: [super::Id; 2]) -> bool {
    pub fn aside<T>(
    pub fn closes_anew(&mut self) -> bool {
    pub fn inferred(&mut self, term: Tm, ty: Val) -> Tm {
    pub fn paths_among_fields(&mut self) -> &[(Tm, Val, Option<usize>)] {
    pub fn some_proof(&mut self, manners: &[Manner], tried: &mut Set<Tm>) -> Result<Proof, Proof> {
    pub fn takes_the_fields(&mut self) -> bool {
    pub fn tries(&mut self, means: fn(&mut Self) -> bool) -> Result<(), Came> {
    pub fn tries_aside(&mut self, steps: u64, means: fn(&mut Self) -> bool) -> Result<(), Came> {
    pub fn tries_the_means(&mut self) -> Came {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Computing is what costs, so the equations as written come first, then all on small shares of steps, then what the goal needs,
//! The means, in order, and the proofs that are tried once the sides are joined.
//! then all on whole shares. What may change the way of a proof that these find comes after them.
/// The proofs from one set of equations, in the order in which they are tried.
/// The steps for the proofs without one or another equation.
const FOR_OTHER_PROOFS: u64 = 1_000_000;
impl Cc<'_, '_, '_> {
pub const MANNERS: [Manner; 8] = {
pub enum Came {
use antt_values::{Node, Set, Tm, Val};
use super::classes::{Classes, Why};
use super::proof::{Manner, Proof};
use super::{By, Cc};
}
}
};
