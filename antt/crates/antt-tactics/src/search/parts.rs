









                        free,
                        had_a_proof,
                        levels,
                        None => Left::new(Err(steps)),
                        self.has_served(found);
                        self.puts(AtHand::Facts);
                        Some(ref its) => Left::new(Ok((ty, its.of_a_part()))),
                    came.map_err(Some)
                    if let Some(&found) = came.as_ref().ok().filter(|it| it.1 != "ItsParts") {
                    left.path.insert(0, labels[k]);
                    let came = self.whole_or_by_parts(ty, of)?;
                    let inner = its.as_ref().and_then(|it| it.left.clone());
                    let mut left = inner.unwrap_or(match its {
                    let of = Of::APart {
                    return Ok(None);
                    self.asks_grind_for(goal, tried)?;
                    self.begins_a_part();
                    tried.counted_twice |= its.as_ref().is_some_and(|it| it.counted_twice);
                    tried.cut_short |= its.is_none_or(|it| it.met().is_some());
                    tried.left = Some(left);
                    }
                    });
                    };
                (cx, x) = self.tc.m.assume(cx, ty);
                .saturating_sub(self.asked.spent.iter().sum());
                .steps()
                .tc
                break;
                Err(its) => {
                had.clear();
                if !tried.grind_refused && self.grind_before_parts(goal) {
                let apart = self.kept.began + self.asked.spent.iter().sum::<u64>();
                let for_a_test = self.tc.looks.for_a_test(ForATest::StepsForParts);
                let steps = for_a_test.unwrap_or(steps.max(self.share(SHARE)));
                let steps = self.share(OF_THE_ATTEMPT).saturating_sub(used);
                let used = self.tc.steps().saturating_sub(apart);
                let x;
                None => self.tc.term_pi(rest).expect("a field"),
                None => {
                None if spent && !free => Err(None),
                Ok((proof, _)) => proof,
                rest = self.tc.m.pi_cod(pi, proof.val);
                return Err(Done::Found((proof, "ItsParts")));
                self.doing("search-tries-a-part", goal, tried);
                self.parts_have = (steps, None);
                Some(proof) => Ok((proof, "")),
                Some(types) => (types[k], Val::NONE),
                x
                }
                }
                }
            && !self.rules.search.rewriting.ran_out;
            (self.rules.left, self.rules.spent) = ((self.depth - 1, self.fits), false);
            Err(Done::Found(found)) => Ok(Ok(found)),
            Err(Done::Refused(no)) => Err(no),
            had = self.proved_by_themselves(*telescope, labels.len(), tried)?;
            had.push(proof.is_some());
            if let Some(proof) = self.each_part(parts, &had, (levels - 1, free), tried)? {
            if own {
            if self.rules.gave_up {
            if types.is_none() {
            let (had_a_proof, (steps, from)) = (had(k), self.parts_have);
            let (ty, pi) = match &types {
            let again: Option<Proof> = proofs.iter().flatten().find(same).map(|it| it.0);
            let came = match again {
            let field = proof.map(|it| it.val).unwrap_or_else(|| {
            let free = free || had_a_proof;
            let left = labels.iter().zip(&had).filter(|it| !*it.1);
            let met = self.rules.search.met;
            let mut seeker = Seeker::new(self.tc, &mut self.rules, cx);
            let mut seeker = self.seeker();
            let now = self
            let proof = match came {
            let proof = seeker.deepens(ty, self.depth - 1)?.ok();
            let same = |it: &&(Proof, Val)| seeker.written(it.1) == written;
            let spent = now.saturating_sub(from.unwrap_or(now)) > steps;
            let unnamed = self.tc.rigid(ty).1;
            let written = seeker.written(ty);
            Of::APart { levels, free, .. } => (false, levels, free),
            Of::TheCall => (true, self.parts, false),
            Ok(()) => Ok(Err(tried)),
            order.sort_by_key(|&k| had(k));
            proofs[k] = Some((proof, ty));
            rest = self.tc.m.pi_cod(pi, unnamed);
            seeker.hypotheses.retain(|it| it.level < from);
            self.asks_grind_for(goal, tried)?;
            self.last_means(goal, own, tried)?;
            self.parts_have.1 = from.or(Some(now));
            self.rules.search.met = met;
            telescope = self.tc.m.pi_cod(pi, field);
            tried.fields_left = left.map(|it| *it.0).collect();
            tried.fields_left.retain(|it| *it != labels[k]);
            tried.passes[at] = self.rewriting_pass(ended, self.share(SHARE));
            types.iter_mut().for_each(|it| it.push(ty));
            types.take_if(|_| self.tc.mentions_its_variable(pi));
            unreachable!("a record's value")
            }
            }
            }
            }
            });
            };
            };
            };
        &mut self,
        &mut self,
        ((head, telescope, _), labels): (Built, Vec<Name>),
        (levels, free): (u32, bool),
        (self.rules.rewrites, self.rules.rounds.second) = (false, false);
        // the types, if no text of one names an earlier field
        fields: usize,
        for k in order {
        had: &[bool],
        if let Some(((_, telescope, _), labels)) = parts.as_ref().filter(|_| tried.has.records) {
        if let Some((at, ended)) = tried.rewrote {
        if let Some(parts) = parts.filter(|_| levels > 0) {
        if tried.asked_last {
        if tried.ran_to_the_end {
        if types.is_some() {
        let (cx, n) = (self.tc.cx, labels.len());
        let (Head::Body(body), args) = (head, Vec::from_iter(proofs.into_iter().flatten())) else {
        let (met, marks) = (self.rules.search.met, self.tc.marks());
        let (mut cx, from, mut had) = (self.tc.cx, self.tc.cx.depth, Vec::new());
        let (mut proofs, mut rest) = (vec![None; n], telescope);
        let (mut types, mut rest) = (Some(Vec::new()), telescope);
        let (own, levels, free) = match of {
        let built = constructor(self.tc, self.tc.cx, head).filter(|it| !it.2.contains(&false))?;
        let had = |k: usize| had.get(k) == Some(&true);
        let head = self.tc.m.force(goal);
        let labels = self.tc.m.record_fields(head)?.2;
        let made = Making::Applied((head, cx.depth), args, Vec::new());
        let mut had = Vec::new();
        let mut order = Vec::from_iter(0..n);
        let mut tried = Tried::default();
        let parts = (self.depth > 0).then(|| self.by_parts(goal)).flatten();
        let parts = parts.filter(|_| tried.goes_on && self.fits > 0);
        let val = self.tc.m.eval_with(cx.env, &values, body);
        let values = Vec::from_iter(args.iter().map(|it| it.0.val));
        match self.course(goal, of, &mut tried) {
        mut telescope: Val,
        Ok(())
        Ok(had)
        Ok(Some(self.hands(val, made)))
        self.applies_rules() && self.by_parts(goal).is_some()
        self.as_it_was_tried(tried);
        self.gives(Some(self.share(SHARE)));
        self.means(goal, of, tried)?;
        self.puts(tried.at_hand);
        self.rules.rewrites = tried.rewrote.is_some_and(|it| it.1 != Ended::BrokeOff)
        self.rules.rounds.second = tried.reads_under_binders;
        self.rules.search.may = tried.has;
        self.rules.search.met = met;
        self.tc.m.deeper();
        self.tc.put_back(marks);
        Some((built, self.tc.m.terms.labels(labels).to_vec()))
        tried.asked_last = own && !tried.grind_refused && !tried.grind_ran_on;
        tried.cut_short |= parts.is_some() && levels == 0;
        tried: &mut Tried,
        tried: &mut Tried,
        while let Some((ty, pi)) = self.tc.term_pi(rest).filter(|_| types.is_some()) {
        while let Some((ty, pi)) = self.tc.term_pi(telescope).filter(|_| had.len() < fields) {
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
    ) -> Res<Option<Proof>> {
    ) -> Res<Vec<bool>> {
    /// Empty, if the look breaks off.
    /// Its constructor, if no field's type depends on another; and the labels.
    /// Of each field, whether the means that were tried last prove it at a depth one less, under a variable for each that is left.
    /// The first part that has no proof ends it, and is told in `tried.left`.
    /// The means of the last search that ran to its end.
    /// The means, then the parts; `grind` before those or last.
    fn by_parts(&mut self, goal: Val) -> Option<(Built, Vec<Name>)> {
    fn course(&mut self, goal: Val, of: Of, tried: &mut Tried) -> GoesOn {
    fn each_part(
    fn proved_by_themselves(
    pub fn as_it_was_tried(&mut self, tried: &Tried) {
    pub fn has_parts(&mut self, goal: Val) -> bool {
    pub fn whole_or_by_parts(&mut self, goal: Val, of: Of) -> Res<Result<Found, Tried>> {
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A goal that is a record of independent fields: each part is a goal of the call's own.
/// The parts have what is left of so many steps of the attempt, if that is more than a share.
const OF_THE_ATTEMPT: u64 = 5_000_000;
impl Call<'_, '_, '_> {
use antt_tree::looks::ForATest;
use antt_values::{Name, Val};
use crate::no::Res;
use super::course::{AtHand, Call, Done, Ended, Found, GoesOn, Of, SHARE};
use super::fit::Built;
use super::proof::{Head, Making, Proof};
use super::seeker::Seeker;
use super::shapes::constructor;
use super::words::{Left, Tried};
}
