













                    && it.args[k].in_brackets
                    && it.args[k].names.iter().all(told) =>
                    let put = [vec![Put::Hole; k], vec![Put::Successor]].concat();
                    let read = self.anew(key, |s, at| s.at_types(&it, at))?;
                    named = named.or(&it.args[j].names);
                    self.is_in_scope(dom).then_some(())?;
                    some |= read.map_or(Ok(false), |it| self.comes_into_use(it, From::Instance))?;
                    some |= self.read_again(&it, k as u32, put, false)?;
                    Some(self.look_up_here(dom)?)
                    Vec::from_iter(types.iter().map(|&ty| [&had[..], &[ty]].concat()))
                && matches!(self.tc.m.sort_of(self.cx.depth, ty), Sort::Kan(_))
                (own, self.tc.m.sort_of(self.cx.depth, self.node(ty).val))
                .and_then(|l| self.tc.m.terms.atom(l))
                .filter(|&k| it.args[k].in_brackets && !all.has(k))
                .filter(|p| p.1 == 0 && it.levels.contains(&p.0));
                .flatten()
                _ => continue,
                all = all.or(&named);
                choices = choices.iter().flat_map(longer).collect();
                choices.retain(|at| self.has_instances(&it, at));
                choices.truncate(CHOICES);
                continue;
                continue;
                fixed.push((p, l));
                if (a_pair || waited.contains(&x)) && self.is_a_number(x) {
                if named.has(j) {
                if self.lemmas.anew.read.insert(key.clone()) {
                it.args[j].in_brackets || self.force(it.args[j].ty).as_universe().is_some()
                let key = (it.number, at);
                let longer = |had: &Vec<N>| {
                let put = it.args.iter().map(|it| it.put).collect();
                let ty = self.read(ty, Val::NONE);
                let x = it.args[k].hole;
                None => None,
                None if it.bundles.has(k)
                Says::Opaque if self.truncates(it.end).is_some() => With::Proofs,
                Says::Record => With::WiderFits,
                self.lemmas.anew.types.insert(n);
                self.lemmas.anew.types.insert(ty);
                some |= self.read_again(&it, u32::MAX, put, true)?;
                Some(&(_, &ty)) => Some(Some(self.shown(ty)).filter(|&v| self.lies_in(v, dom))?),
                {
                }
                }
                }
                }
                };
            .all
            .filter(|it| !it.listed && it.number == it.origin)
            .into_iter()
            .lemmas
            .so_far()
            else {
            for _ in it.bundles.iter().filter(|&k| !it.args[k].in_brackets) {
            for at in choices {
            for j in (0..=k).rev() {
            for k in it.variables() {
            if head.as_universe().is_some() {
            if let (Some((p, _)), Sort::Kan(l)) =
            if named.iter().all(told) {
            if self.is_in_use(with) {
            let (began, mut choices) = (self.steps(), vec![Vec::new()]);
            let (dom, pi) = self.tc.term_pi(ty)?;
            let a_pair = self.says(it.end) == Says::Record;
            let at = self.force(it.args[k].ty).as_universe();
            let head = self.force(ty);
            let heads = (it.keys.iter().flat_map(|key| &key.calls)).map(|&n| self.spine(n).0);
            let matches = heads.filter(|&f| matches!(self.head(f), Head::Elim(_)));
            let mut named = BitSet::from_iter([k]);
            let of = matches!(self.head(n), Head::Proj(_)).then(|| self.place(it, self.kid(n, 0)));
            let own = at
            let Some((n, ty)) = n.and_then(|n| Some((n, self.type_of(n).some()?))) else {
            let Some(k) = of
            let told = |j: usize| {
            let told = |j| put[j] != Put::Hole;
            let v = match given.iter().find(|it| it.0 == k) {
            let waited = Vec::from_iter(matches.map(|f| self.kid(f, 0)));
            let with = match self.says(it.end) {
            put.push(v.map_or(Put::Hole, Put::Given));
            read(self, &key.1)?
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(None);
            s.lemma(it.of, it.ty, (&marks, &it.levels), how, anew)
            self.has_steps()?;
            self.lemmas.anew.seen.0 += 1;
            self.note_the_types(n);
            self.of_lemmas.spent_anew += self.steps() - began;
            ty = (self.tc.m).pi_cod(pi, v.unwrap_or(self.node(it.args[k].hole).val));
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
            } else if (head.tag() == Tag::Pi) == functions
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        /// the means and the number of lemmas at the last look for keys inside
        /// the types of the terms in sight, how many terms have been looked at, and how many types and lemmas there were at the last look
        all
        done: Number,
        for &(k, &ty) in &given {
        for (n, functions) in [(Some(n), false), (argument, true)] {
        for it in all {
        for it in self
        for it in self.lemmas.all.so_far().into_iter().filter(|it| !it.inside) {
        for k in 0..=it.bundles.last()? {
        for n in (from as u32..self.terms.len() as u32).map(N) {
        has
        if !self.lemmas.anew.read.insert(key.clone()) {
        if all.is_empty() {
        if std::mem::replace(&mut self.lemmas.anew.done.0, now) == now {
        if std::mem::replace(&mut self.lemmas.anew.insides.0, now) == now {
        insides: Number,
        it: &'l Lemma,
        key: (u32, Vec<N>),
        let (given, mut fixed) = (Vec::from_iter(places.zip(types)), Vec::new());
        let (mut ty, mut put) = (whole, Vec::new());
        let all = self.lemmas.all.iter().filter(|it| !it.bundles.is_empty());
        let all = Vec::from_iter(all.cloned());
        let anew = Some((it, it.fixed.clone(), put));
        let argument = (self.head(n) == Head::App).then(|| self.kid(n, 1));
        let has = known.unwrap_or_else(look);
        let how = [it.listed, false, false];
        let how = [it.listed, it.large, inside];
        let key = (it.number, types.to_vec());
        let key = (it.number, vec![N(u32::MAX), N(which)]);
        let known = self.of_lemmas.found.get(&key).copied();
        let look = || self.of_lemmas.spent_anew < SHARE && self.instances_for(it, types).is_some();
        let marks = Vec::from_iter(it.args.iter().map(|it| it.in_brackets));
        let marks = Vec::from_iter(it.args.iter().map(|it| it.in_brackets));
        let mut all = BitSet::default();
        let mut levels = it.levels.clone();
        let mut some = false;
        let mut some = false;
        let mut some = false;
        let now = (types.len() << 16 | all.len()) as u64;
        let now = self.epoch() << 32 | self.lemmas.all.len() as u64;
        let open = Vec::from_iter(levels.iter().map(|&p| (p, self.tc.m.level_param(p))));
        let places = it.bundles.iter().filter(|&k| !it.args[k].in_brackets);
        let read = self.anew(key, |s, _| {
        let Some((whole, levels, anew)) = self.instances_for(it, types) else {
        let types = self.lemmas.anew.types.all().to_vec();
        let whole = self.lemma_at(it, &[&fixed[..], &open].concat())?.1;
        levels.retain(|p| fixed.iter().all(|it| it.0 != *p));
        Ok(kept!(self.of_lemmas.anew, key, {
        Ok(some)
        Ok(some)
        Ok(some)
        read.map_or(Ok(false), |it| self.comes_into_use(it, From::Instance))
        read: impl FnOnce(&mut Self, &[N]) -> Try<Option<Rc<Lemma>>>,
        read: Once<(u32, Vec<N>)>,
        seen: Number,
        self.lemma(it.of, whole, (&marks, &levels), how, Some(anew))
        self.of_lemmas.found.insert(key, has);
        self.toil(1);
        Some((whole, levels, (it, fixed, put)))
        types: &[N],
        types: Once<N>,
        while let Some(&n) = self.equal.seen.get(self.lemmas.anew.seen.at()) {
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
        }))
        })?;
        };
    ) -> Option<(Val, Vec<u32>, Anew<'l>)> {
    ) -> Try<Option<Rc<Lemma>>> {
    /// A lemma on the fields of an instance fits no term once the instance has unfolded to a record, so it is read again at what the
    /// Brings the lemma into use with `put` for its arguments, once.
    /// is a function.
    /// look-up finds for the types in sight.
    /// Notes the type of the term unless it is a function, the term itself if it is a type, and the type of its last argument if that
    /// Reads a function at hand at the successor of a number variable, if a key waits on that or the function ends in a dependent record.
    /// See [`Lemma::bundles`]; its terms are those from `from` on.
    /// The lemma's type, its open levels and what stands for its arguments, with these types for its first type arguments.
    /// Whether the look-up finds what these first types ask for.
    /// With the means for it, a lemma that ends in a dependent record or a truncation gets keys inside its end.
    fn anew(
    fn at_types(&mut self, it: &Lemma, types: &[N]) -> Try<Option<Rc<Lemma>>> {
    fn has_instances(&mut self, it: &Lemma, types: &[N]) -> bool {
    fn instances_for<'l>(
    fn note_the_types(&mut self, n: N) {
    fn read_again(&mut self, it: &Lemma, which: u32, put: Vec<Put>, inside: bool) -> Try<bool> {
    pub fn at_instances(&mut self) -> Try<bool> {
    pub fn at_successors(&mut self) -> Try<bool> {
    pub struct InUse {
    pub(super) fn bundles_of(&mut self, it: &Lemma, from: usize) -> BitSet {
    pub(super) fn for_their_insides(&mut self) -> Try<bool> {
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
//! Other readings of a lemma: at the instances that the types in sight have, at a successor, and with keys inside its end.
/// How many choices of types are tried for one lemma, and the steps that all look-ups for them may take.
const CHOICES: usize = 64;
const SHARE: u64 = 200_000;
impl Search<'_, '_, '_> {
undone! {
use antt_values::{BitSet, Sort, Tag, Val};
use std::rc::Rc;
use super::facts::From;
use super::keys::{Anew, Lemma, Put, With};
use super::says::Says;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Number, Once, undone};
use super::{Search, Try};
}
}
