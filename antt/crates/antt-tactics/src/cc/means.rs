// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The means, in order, and the proofs that are tried once the sides are joined.
//!
//! Computing is what costs, so the equations as written come first, then all on small shares of steps, then what the goal needs,
//! then all on whole shares. What may change the way of a proof that these find comes after them.

use super::classes::{Classes, Why};
use super::proof::{Manner, Proof};
use super::{By, Cc};
use antt_values::{Node, Set, Tm, Val};

/// The steps for the proofs without one or another equation.
const FOR_OTHER_PROOFS: u64 = 1_000_000;

/// The proofs from one set of equations, in the order in which they are tried.
pub const MANNERS: [Manner; 8] = {
    const fn manner(by_parts: bool, at_once: bool, from_the_end: bool, carries: bool) -> Manner {
        Manner {
            by_parts,
            at_once,
            from_the_end,
            compares: false,
            carries,
        }
    }
    [
        manner(false, true, false, false),
        manner(true, true, false, false),
        manner(false, false, false, false),
        manner(true, false, false, false),
        manner(false, false, true, false),
        manner(true, false, true, false),
        manner(false, false, false, true),
        manner(true, false, false, true),
    ]
};

pub enum Came {
    Proof(Proof),
    Apart,
    /// the first proof, and what else was tried
    IllTyped(Proof, &'static str),
    /// an entry is at fault
    No(Box<crate::No>),
}

impl Cc<'_, '_, '_> {
    pub fn tries_the_means(&mut self) -> Came {
        self.in_order().err().unwrap_or(Came::Apart)
    }

    /// `Err`: what it has come to before the last means.
    fn in_order(&mut self) -> Result<(), Came> {
        self.tries(Self::close)?;
        self.tries(Self::cheaply)?;
        if self.for_search {
            return self.tries(Self::ahead);
        }
        if self.an_entry_waits() {
            self.tries(Self::in_full)?;
            self.tries_late()?;
            if self.seeks_instances_widely() {
                self.tries(Self::in_full)?;
                self.tries_late()?;
            }
            return Ok(());
        }
        let cut = self.shares.ran_out;
        if !cut {
            self.tries_late()?;
            self.by_lambdas()?;
        }
        self.tries(Self::ahead)?;
        if cut {
            self.outside_in()?;
        }
        self.tries(Self::in_full)?;
        self.tries_late()?;
        self.by_lambdas()?;
        self.last_try()
    }

    /// A means, which tells whether it has joined the sides.
    pub fn tries(&mut self, means: fn(&mut Self) -> bool) -> Result<(), Came> {
        match means(self).then(|| self.proof()) {
            None | Some(Came::Apart) => Ok(()),
            Some(Came::IllTyped(first, how)) => Err(match self.plain_proof(&first) {
                Some(it) => Came::Proof(it),
                None if self.s.late.has_run => Came::Apart,
                None => Came::IllTyped(first, how),
            }),
            Some(came) => Err(came),
        }
    }

    /// A means that counts only if its proof checks, and else leaves nothing behind.
    pub fn tries_aside(&mut self, steps: u64, means: fn(&mut Self) -> bool) -> Result<(), Came> {
        let before = (self.s.clone(), self.shares.clone());
        let work = |cc: &mut Self| cc.tries(means);
        if let Some(Err(proof @ Came::Proof(_))) = crate::tc::within(self, |cc| cc.tc, steps, work)
        {
            return Err(proof);
        }
        (self.s, self.shares) = before;
        Ok(())
    }

    fn cheaply(&mut self) -> bool {
        self.shares.anew(true);
        self.computing_fields_and_laws() || self.computes_the_sides()
    }

    fn in_full(&mut self) -> bool {
        let had_fields = (self.s.equations.iter()).any(|it| matches!(it.by, By::Field(_)));
        let met = self.shares.spent_ones();
        self.shares.anew(false);
        self.shares.reads_long_types = true;
        if self.close() || self.ahead_at_length() || self.computing_fields_and_laws() {
            return true;
        }
        // (the steps that fields bring have not come with them, if they came early)
        if had_fields && self.shares.spent_ones() > met && self.shares.once_more() {
            self.shares.anew(false);
            if self.computes_all() {
                return true;
            }
        }
        self.computes_the_sides()
    }

    fn computing_fields_and_laws(&mut self) -> bool {
        let (small, cut) = (self.shares.small, |cc: &Self| {
            cc.shares.small && cc.shares.ran_out
        });
        if self.computes_all() || cut(self) {
            return self.joined();
        }
        if self.takes_the_fields() {
            self.shares.anew(small);
            if self.close() || self.computes_all() || cut(self) {
                return self.joined();
            }
        }
        self.s.laws.on = true;
        let unions = self.s.classes.unions;
        self.close() || unions < self.s.classes.unions && self.computes_all()
    }

    /// The term, with its type written if the kernel would not infer it.
    pub fn inferred(&mut self, term: Tm, ty: Val) -> Tm {
        if self.tc.m.infers(term) {
            return term;
        }
        let ty = self.tc.m.quote(self.cx, ty);
        self.tc.mk(Node::The(ty, term))
    }

    /// The fields of hypotheses and listed terms that are paths, each with its type and the number of the listed term that has it.
    pub fn paths_among_fields(&mut self) -> &[(Tm, Val, Option<usize>)] {
        if self.fields.is_none() {
            let (listed, cx) = (self.listed.len(), self.cx);
            // (the walk has bounds, and what was bound last is nearest to the goal)
            let mut roots = self.listed.clone();
            roots.extend(self.hypotheses().into_iter().rev());
            let values = Vec::from_iter(
                roots
                    .iter()
