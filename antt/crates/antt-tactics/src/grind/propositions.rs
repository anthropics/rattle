// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening and proving truncations, and joining two proofs of a proposition. `hlevel` proves that a type is a proposition.

use super::facts::{Fact, From};
use super::proof::{Of, P, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::trail::{Number, Once, Stack, Table, undone};
use super::{FOR_PROPOSITIONS, Search, Try};
use crate::hlevel;
use crate::lemma::Lemma;
use antt_values::cube::FIELDS;
use antt_values::{Binder, ConId, Entry, Lenv, Map, Name, Node, Scope, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps that `hlevel` has in a search, and those of a try with truncations or proofs.
const FOR_LEVELS: u64 = 100_000;
const A_TRY: u64 = 30_000;

undone! {
    pub struct Propositions {
        /// the truncations at hand, and how many have been opened
        pub truncated: Stack<Fact>,
        opened: Number,
        known: Table<St, Option<P>>,
        /// goals that were tried beside truncations, or from what they hold
        tried: Once<(St, u64)>,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// the steps that `hlevel` has taken
    took: u64,
    /// it has proved something
    found: bool,
    looked: bool,
    /// whether an entry ends in a level, once that is asked
    listed: Option<bool>,
    /// whether a type asks for no value, is plainly a proposition, or ends in a level
    no_values: Map<St, bool>,
    plain: Map<St, bool>,
    levels: Map<St, bool>,
}

impl Search<'_, '_, '_> {
    /// For the prelude's `∥ A ∥₁`: `A`, and the constructor.
    pub fn truncates(&mut self, it: St) -> Option<(Val, ConId)> {
        let head = self.former(it);
        let View::Data(d, _, _, args) = self.view(head) else {
            return None;
        };
        let data = self.tc.m.data(d);
        (args.len() == 1 && data.cons.len() == 2 && data.cons[1].dims == 1).then_some(())?;
        let rec = self.tc.built_in(FOR_PROPOSITIONS[0])?;
        let (mut ty, mut last) = (self.tc.m.type_text(rec), None);
        while let Node::Pi(dom, rest) = self.tc.m.node(ty) {
            (ty, last) = (rest, Some(dom));
        }
        let head = self.tc.m.node(self.tc.m.terms.head_of(last?));
        matches!(head, Node::Data(it, ..) if it == d).then_some((args.get(0), data.first_con))
    }

    /// The same, if `Means::proofs` is on; else that is noted as wanted.
    pub fn holds_inside(&mut self, it: St) -> Option<(Val, ConId)> {
        let found = self.truncates(it).filter(|_| !self.call.for_search)?;
        self.met.wants.proofs = true;
        self.how.means.proofs.then_some(found)
    }

    pub fn has_a_shut_truncation(&self) -> bool {
        self.propositions.opened.at() < self.propositions.truncated.len()
    }

    /// Two terms differed in what may be proofs, and no type was shown to be a proposition.
    pub fn proofs_stay_apart(&self) -> bool {
        self.met.proofs_apart && !self.of_propositions.found
    }

    /// A proof that any two elements of the type are equal.
    pub fn is_a_proposition(&mut self, it: St) -> Option<P> {
        kept!(self.propositions.known, it, {
            self.by_hlevel(it).map(|(proof, wanted)| {
                let proof = self.tc.m.later_in(self.cx.env, proof);
                self.val(proof, wanted)
            })
        })
    }

    /// The same as a term of the context in hand, with its type.
    fn by_hlevel(&mut self, it: St) -> Option<(Tm, Val)> {
        self.is_a_statement(it).ok()?.then_some(())?;
        let at_hand = self.levels_as_values();
        let (cx, call, ty) = (self.cx, self.call, self.ty(it));
        let entry = |s: &mut Self, listed: &super::list::Listed| {
            let f = &listed.function;
            let at_0 = s.tc.at_level_0(call.cx, (f.term, f.ty), &f.levels).1;
            let here = s.tc.m.shift(f.term, cx.depth - call.cx.depth);
            (
                Lemma::Term(here),
                Rc::from(&f.in_brackets[..]),
                at_0,
                f.levels.len(),
            )
        };
        let mut entries = Vec::from_iter(call.list.iter().map(|it| entry(self, it)));
        let listed = entries.len();
        for (value, its) in at_hand {
            let term = (self.tc.reading(cx, value)).filter(|_| self.tc.reading(cx, its).is_some());
            entries.extend(term.map(|t| (Lemma::Term(t), Rc::default(), its, 0)));
        }
        let says_one = |s: &mut Self, it: &(Lemma, Rc<[bool]>, Val, usize)| {
            hlevel::says_a_level(s.tc, cx, it.2)
        };
        let needs_a_lemma = self.says(it) != Says::Empty
            && matches!(self.says(it), Says::Opaque | Says::Le(..))
            && self.truncates(it).is_none();
        if needs_a_lemma && entries.len() == listed && !entries.iter().any(|it| says_one(self, it))
        {
            return None;
        }
        self.is_in_scope(ty).then_some(())?;
        // (x y : A) → x ≡ y
        let [a, inner, family, x, y] = [0, 1, 3, 1, 0].map(|k| self.tc.m.out().var(k));
        let path = self.tc.path_type(family, x, y);
        let text = self.tc.m.out().pis(&[a, inner], path);
        let wanted = self.tc.m.eval_with(Scope::empty(Lenv::NONE), &[ty], text);
        let left = FOR_LEVELS.saturating_sub(self.of_propositions.took);
        let began = self.steps();
        let reach = self.tc.reach.len();
        let bound = self.bound_here().into_iter();
        let terms = bound.filter(|&l| self.tc.m.entry_at(cx, l) == Entry::Var);
        let terms = Vec::from_iter(terms);
        self.tc.reach.extend(terms);
        let found = self.tc.a_look(left, |tc| {
            let rules = hlevel::rules_of(tc, cx, &entries)?;
            hlevel::by_these_rules(tc, cx, &rules, wanted)
        });
        self.tc.reach.truncate(reach);
        let took = self.steps() - began;
        (self.of_propositions.took, self.until) =
            (self.of_propositions.took + took, self.until + took);
        self.of_propositions.found |= matches!(found, Some(Some(_)));
        Some((found.or_broken(&self.broken)??, wanted))
    }

    /// Whether the term may be a proof and `Means::proofs` is on. If only the first, the means is noted as wanted.
    pub fn may_be_a_proof(&mut self, n: N) -> bool {
        let ty = self.type_of(n);
        if ty == Val::NONE || self.call.for_search {
            return false;
        }
        let it = self.stated(ty);
        let looks_so = *(self.of_propositions.no_values.entry(it))
            .or_insert_with(|| super::plain::no_value(self.tc, &self.kit, self.cx, ty));
        let may = looks_so || self.says(it) == Says::Opaque && !self.levels_at_hand().is_empty();
        self.met.wants.proofs |= may;
        may && self.how.means.proofs
    }

    /// By its form alone.
    pub fn is_plainly_a_proposition(&mut self, it: St) -> bool {
        let ty = self.ty(it);
        *(self.of_propositions.plain.entry(it))
            .or_insert_with(|| super::plain::a_proposition(self.tc, &self.kit, self.cx, ty))
    }

    /// An entry or a function at hand says that a type is a proposition, a set or the like.
    pub fn a_level_is_said(&mut self) -> bool {
        let (call, tc) = (self.call, &mut *self.tc);
        let says = |it: &super::list::Listed| hlevel::says_a_level(tc, call.cx, it.function.ty);
        let listed =
            *(self.of_propositions.listed).get_or_insert_with(|| call.list.iter().any(says));
        listed || !self.levels_at_hand().is_empty()
    }

    /// Joins the arguments and fields that prove one proposition, however deep they stand. Whether there were such.
    pub fn join_proofs(&mut self) -> Try<bool> {
        if !self.how.means.proofs || !self.a_level_is_said() {
            return Ok(false);
        }
        let (mut met, mut proofs) = (Set::default(), Vec::new());
        self.toil(self.terms.len() as u64);
        for n in (0..self.terms.len() as u32).map(N) {
            let from = match self.head(n) {
                _ if !self.is_added(n) => continue,
                Head::App => 1,
                Head::Con(_)
                | Head::Rec(_)
                | Head::Data(..)
                | Head::Record(..)
                | Head::Code(..) => 0,
                _ => continue,
            };
            for x in Vec::from(&self.fields(n)[from..]) {
                if met.insert(x)
                    && !self.is_a_former(x)
                    && !self.is_a_number(x)
                    && self.may_be_a_proof(x)
                {
                    let ty = self.type_of(x);
