// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lemma of one premise, applied to a term that proves it.

use super::{Instance, Seeker};
use crate::matcher::{Binds, Key, Var, Vars};
use crate::search::proof::Proof;
use antt_values::Val;

impl Seeker<'_, '_, '_> {
    /// Fact `n` with all open that the list has not settled, and the place of its premise, if it can be run forward.
    pub fn opened_forward(&mut self, n: usize) -> Option<(Instance, usize)> {
        let facts = self.rules.has.facts.clone();
        let (of, premise) = (&facts[n].of, self.premises_of(&facts[n]));
        let mut it = self.unfilled(Some(n), of.whole, &of.args, premise);
        let premises = Vec::from_iter((0..of.args.len()).filter(|&k| it.premise[k]));
        let plain = Vec::from_iter(premises.iter().filter(|&&k| !it.in_brackets(k)));
        let j = match (&premises[..], &plain[..]) {
            (&[j], _) => j,
            (_, &[&j]) if self.tc.matcher.instances.asked() => j,
            _ => return None,
        };
        it.shown.clone_from(&of.settled_levels);
        let open = |p: &u32| !of.settled_levels.iter().any(|it| it.0 == *p);
        it.open = of.levels.iter().copied().filter(open).collect();
        self.at_its_levels(&mut it)?;
        it.waits.clone_from(&of.proposed);
        it.waits.resize(of.args.len(), None);
        // (its premise is not looked up)
        let brackets = std::mem::take(&mut it.brackets);
        self.lay(&mut it, &of.settled, &[])?;
        if premises.len() > 1 {
            it.brackets = brackets;
        }
        Some((it, j))
    }

    /// What a term's type tells, if it fits the lemma's premise and shows all else.
    pub fn shown_by(&mut self, (it, j): &(Instance, usize), ty: Val) -> Option<Binds> {
        let wanted = it.types[*j];
        self.may_become(wanted, ty).then_some(())?;
