// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Other readings of a lemma: at the instances that the types in sight have, at a successor, and with keys inside its end.

use super::facts::From;
use super::keys::{Anew, Lemma, Put, With};
use super::says::Says;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Number, Once, undone};
use super::{Search, Try};
use antt_values::{BitSet, Sort, Tag, Val};
use std::rc::Rc;

/// How many choices of types are tried for one lemma, and the steps that all look-ups for them may take.
const CHOICES: usize = 64;
const SHARE: u64 = 200_000;

undone! {
    pub struct InUse {
        /// the types of the terms in sight, how many terms have been looked at, and how many types and lemmas there were at the last look
        types: Once<N>,
        seen: Number,
        done: Number,
        read: Once<(u32, Vec<N>)>,
        /// the means and the number of lemmas at the last look for keys inside
        insides: Number,
    }
}

impl Search<'_, '_, '_> {
    /// See [`Lemma::bundles`]; its terms are those from `from` on.
    pub(super) fn bundles_of(&mut self, it: &Lemma, from: usize) -> BitSet {
        let mut all = BitSet::default();
        for n in (from as u32..self.terms.len() as u32).map(N) {
            let of = matches!(self.head(n), Head::Proj(_)).then(|| self.place(it, self.kid(n, 0)));
            let Some(k) = of
                .flatten()
                .filter(|&k| it.args[k].in_brackets && !all.has(k))
            else {
                continue;
            };
            let mut named = BitSet::from_iter([k]);
            for j in (0..=k).rev() {
                if named.has(j) {
                    named = named.or(&it.args[j].names);
                }
            }
            let told = |j: usize| {
                it.args[j].in_brackets || self.force(it.args[j].ty).as_universe().is_some()
            };
            if named.iter().all(told) {
                all = all.or(&named);
            }
        }
        all
    }

    /// A lemma on the fields of an instance fits no term once the instance has unfolded to a record, so it is read again at what the
    /// look-up finds for the types in sight.
    pub fn at_instances(&mut self) -> Try<bool> {
        let all = self.lemmas.all.iter().filter(|it| !it.bundles.is_empty());
        let all = Vec::from_iter(all.cloned());
        if all.is_empty() {
            return Ok(false);
        }
        while let Some(&n) = self.equal.seen.get(self.lemmas.anew.seen.at()) {
            self.lemmas.anew.seen.0 += 1;
            self.note_the_types(n);
        }
        let types = self.lemmas.anew.types.all().to_vec();
        let now = (types.len() << 16 | all.len()) as u64;
        if std::mem::replace(&mut self.lemmas.anew.done.0, now) == now {
            return Ok(false);
        }
        let mut some = false;
        for it in all {
            let (began, mut choices) = (self.steps(), vec![Vec::new()]);
            for _ in it.bundles.iter().filter(|&k| !it.args[k].in_brackets) {
                let longer = |had: &Vec<N>| {
                    Vec::from_iter(types.iter().map(|&ty| [&had[..], &[ty]].concat()))
                };
                choices = choices.iter().flat_map(longer).collect();
                choices.retain(|at| self.has_instances(&it, at));
                choices.truncate(CHOICES);
            }
            for at in choices {
                let key = (it.number, at);
                if self.lemmas.anew.read.insert(key.clone()) {
                    let read = self.anew(key, |s, at| s.at_types(&it, at))?;
                    some |= read.map_or(Ok(false), |it| self.comes_into_use(it, From::Instance))?;
                }
            }
            self.of_lemmas.spent_anew += self.steps() - began;
        }
        Ok(some)
    }

    /// Whether the look-up finds what these first types ask for.
    fn has_instances(&mut self, it: &Lemma, types: &[N]) -> bool {
        let key = (it.number, types.to_vec());
        let known = self.of_lemmas.found.get(&key).copied();
        let look = || self.of_lemmas.spent_anew < SHARE && self.instances_for(it, types).is_some();
        let has = known.unwrap_or_else(look);
        self.of_lemmas.found.insert(key, has);
        self.toil(1);
        has
    }

    fn anew(
        &mut self,
        key: (u32, Vec<N>),
        read: impl FnOnce(&mut Self, &[N]) -> Try<Option<Rc<Lemma>>>,
    ) -> Try<Option<Rc<Lemma>>> {
        Ok(kept!(self.of_lemmas.anew, key, {
            self.has_steps()?;
            read(self, &key.1)?
        }))
    }

    /// Notes the type of the term unless it is a function, the term itself if it is a type, and the type of its last argument if that
    /// is a function.
    fn note_the_types(&mut self, n: N) {
        let argument = (self.head(n) == Head::App).then(|| self.kid(n, 1));
        for (n, functions) in [(Some(n), false), (argument, true)] {
            let Some((n, ty)) = n.and_then(|n| Some((n, self.type_of(n).some()?))) else {
                continue;
