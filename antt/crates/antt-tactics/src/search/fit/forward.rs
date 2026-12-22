




            (&[j], _) => j,
            (_, &[&j]) if self.tc.matcher.instances.asked() => j,
            (fits, b)
            (fits, noted) = reads(self, false);
            (it.filled[k].is_none() && k != *j).then_some(Var { key, own: 0, ty })
            _ => return None,
            b.opens_wheres.0 = opens;
            it.brackets = brackets;
            let (key, ty) = (Key::Rigid(it.stands[k]), it.types[k]);
            let fits = seeker.tc.instance(seeker.cx, vars, (wanted, ty), &mut b);
            let mut b = seeker.binds();
            self.lay(&mut applied, &[], &[])?;
            |b: &Binds| (0..it.filled.len()).any(|k| untold(b, k)) || !b.has_each_of(&it.open);
        &mut self,
        (fits && all && noted.has_each_of(&it.open)).then_some(noted)
        (it, j): &(Instance, usize),
        (proof, ty): (Proof, Val),
        // (a listed term that the fact has for an argument serves with it)
        // (its premise is not looked up)
        applied.uses.extend((0..listed.len()).filter(stands));
        if applied.named {
        if noted.opens_wheres.1 && (!fits || lacks(&noted)) {
        if premises.len() > 1 {
        it.open = of.levels.iter().copied().filter(open).collect();
        it.shown.clone_from(&of.settled_levels);
        it.waits.clone_from(&of.proposed);
        it.waits.resize(of.args.len(), None);
        let (listed, end) = (&self.rules.has.givens[..self.listed()], applied.end);
        let (mut fits, mut noted) = reads(self, true);
        let (of, premise) = (&facts[n].of, self.premises_of(&facts[n]));
        let all = (0..it.filled.len()).all(|k| !untold(&noted, k) || it.waits[k].is_some());
        let brackets = std::mem::take(&mut it.brackets);
        let facts = self.rules.has.facts.clone();
        let j = match (&premises[..], &plain[..]) {
        let lacks =
        let mut applied = self.settled(it, (*j, proof, ty), noted)?;
        let mut it = self.unfilled(Some(n), of.whole, &of.args, premise);
        let open = |k: usize| {
        let open = |p: &u32| !of.settled_levels.iter().any(|it| it.0 == *p);
        let plain = Vec::from_iter(premises.iter().filter(|&&k| !it.in_brackets(k)));
        let premises = Vec::from_iter((0..of.args.len()).filter(|&k| it.premise[k]));
        let reads = |seeker: &mut Self, opens: bool| {
        let stands = |&k: &usize| noted.terms.iter().any(|it| it.1 == listed[k].val);
        let untold = |b: &Binds, k| it.is_unknown(k) && b.of(Key::Rigid(it.stands[k])).is_none();
        let vars = Vars::new(&vars, &it.open, true);
        let vars = Vec::from_iter((0..it.filled.len()).filter_map(open));
        let wanted = it.types[*j];
        noted: &Binds,
        self.at_its_levels(&mut it)?;
        self.lay(&mut it, &of.settled, &[])?;
        self.may_become(wanted, ty).then_some(())?;
        self.premise(&mut applied).is_none().then_some(())?;
        Some((it, j))
        Some((self.made(applied)?, end))
        }
        }
        }
        };
        };
        };
    ) -> Option<(Proof, Val)> {
    /// Fact `n` with all open that the list has not settled, and the place of its premise, if it can be run forward.
    /// The lemma at that term, and the type of that.
    /// What a term's type tells, if it fits the lemma's premise and shows all else.
    pub fn applied_to(
    pub fn opened_forward(&mut self, n: usize) -> Option<(Instance, usize)> {
    pub fn shown_by(&mut self, (it, j): &(Instance, usize), ty: Val) -> Option<Binds> {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A lemma of one premise, applied to a term that proves it.
impl Seeker<'_, '_, '_> {
use antt_values::Val;
use crate::matcher::{Binds, Key, Var, Vars};
use crate::search::proof::Proof;
use super::{Instance, Seeker};
}
