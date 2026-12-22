






















                        .map(|t| self.tc.mk(Node::Lam(Binder::Dim, t)));
                        let ty = self.type_of(n);
                        quoted(self.tc.m, outer, self.shown(n), ty)
                    && !self.is_a_former(x)
                    && !self.is_a_number(x)
                    && self.may_be_a_proof(x)
                    let ends = [x, y].map(|n| {
                    let equal = self.by_hlevel(it);
                    let family = self.tc.m.entry_type(head, which, k, |_, j| at[j]);
                    let it = self.stated(family);
                    let level = self.tc.m.sort_of(cx.depth, family).level().ok()?;
                    let lines = [quoted(self.tc.m, cx, family, Val::NONE)?, equal?.0]
                    let over = self.tc.built_in(FOR_PROPOSITIONS[1])?;
                    let over = self.tc.def(over, &[level]);
                    let path = self.tc.app(over, &[lines[0], lines[1], ends[0]?, ends[1]?]);
                    let says = self.stated(ty);
                    let ty = self.type_of(x);
                    let ty = self.type_term(says);
                    proofs.push((x, ty));
                    self.add(ty);
                    self.cx = cx;
                    self.cx = outer;
                    Some(self.tc.m.eval_in(outer.env, path))
                    });
                && let Some(path) = self.equal_proofs(other, x)
                .copied()
                .iter()
                .or_insert_with(|| hlevel::says_a_level(self.tc, self.cx, ty))
                .zip(self.fields(b).iter().copied()),
                _ => continue,
                _ if !self.is_added(n) => continue,
                any = true;
                at_0,
                Err(_) => return Ok(None),
                f.levels.len(),
                Head::App => 1,
                Head::Con(_)
                if met.insert(x)
                Lemma::Term(here),
                let (path, says) = (self.explain(x, y), self.equation(x, y));
                let proof = self.tc.m.later_in(self.cx.env, proof);
                None => {
                None if x == y => None,
                Ok(p) => p,
                path => path,
                Rc::from(&f.in_brackets[..]),
                return Ok(Some(body));
                self.as_value(path, self.ty(says))
                self.join(path);
                self.val(proof, wanted)
                {
                | Head::Code(..) => 0,
                | Head::Data(..)
                | Head::Rec(_)
                | Head::Record(..)
                }
                }
            && matches!(self.says(it), Says::Opaque | Says::Le(..))
            && self.truncates(it).is_none();
            (
            (self.as_value(it.by, ty), ty)
            (self.of_propositions.took + took, self.until + took);
            (ty, last) = (rest, Some(dom));
            (x != y && self.same(x, y)).then(|| {
            )
            *(self.of_propositions.levels.entry(it.says))
            *(self.of_propositions.listed).get_or_insert_with(|| call.list.iter().any(says));
            .map(value))
            .or_insert_with(|| super::plain::a_proposition(self.tc, &self.kit, self.cx, ty))
            .or_insert_with(|| super::plain::no_value(self.tc, &self.kit, self.cx, ty));
            _ => FIELDS,
            _ => self.tc.m.record_value(self.tc.m.labels(head), &at),
            at.push(path.map_or(self.shown(x), |it| self.tc.m.ext_at(it, &[i])));
            entries.extend(term.map(|t| (Lemma::Term(t), Rc::default(), its, 0)));
            false => match self.a_stage(A_TRY, inside) {
            false if !self.propositions.tried.insert((it, u64::MAX)) => return Ok(None),
            for x in Vec::from(&self.fields(n)[from..]) {
            Head::Con(c) => self.tc.m.con_ref(c).at,
            Head::Con(c) => self.tc.m.con_value(c, &at),
            hlevel::by_these_rules(tc, cx, &rules, wanted)
            hlevel::says_a_level(s.tc, cx, it.2)
            if !s.proofs.names(body, place) {
            if !self.same(other, x)
            let (x, _) = s.assume(place, Name(0), inside, it.from)?;
            let args = [s.a_type(inside), s.a_type(ty), equal, from, it.by];
            let at_0 = s.tc.at_level_0(call.cx, (f.term, f.ty), &f.levels).1;
            let body = s.close(goal)?;
            let f = &listed.function;
            let from = match self.head(n) {
            let from = s.lam(place, &[x], body, Of::Untold);
            let here = s.tc.m.shift(f.term, cx.depth - call.cx.depth);
            let other = *first.entry(self.root(ty)).or_insert(x);
            let path = match path {
            let rec = s.pf(Pf::Tm(rec), Of::Untold);
            let rec = s.tc.def(rec, &[l, k]);
            let rules = hlevel::rules_of(tc, cx, &entries)?;
            let term = (self.tc.reading(cx, value)).filter(|_| self.tc.reading(cx, its).is_some());
            let ty = self.ty(it.says);
            let ty = self.ty(it.says);
            Ok(Some(s.app(rec, &args, Of::Type(ty))))
            return false;
            return None;
            return None;
            return None;
            return Ok(false);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Some(self.absurd((no, self.kit.absurd), ty)));
            return self.beside_truncations(goal);
            return self.open_a_truncation(goal);
            s.prove(it)
            s.witnesses.free.0 = true;
            self.by_hlevel(it).map(|(proof, wanted)| {
            self.fields(a)
            self.has_steps()?;
            true => self.under(|s, _| inside(s))?,
            {
            || !(self.has_a_shut_truncation() || self.a_level_is_said())
            || self.call.for_search
            || std::mem::replace(&mut self.of_propositions.looked, true)
            }
            }
            }
            })
            })
            },
            };
            };
        (!self.has_a_private_field(head)).then_some(())?;
        (all.filter(|it| !matches!(it.from, From::List(_)))
        (args.len() == 1 && data.cons.len() == 2 && data.cons[1].dims == 1).then_some(())?;
        (on || looks_so && !self.met.proofs_apart).then_some(())?;
        (other != Val::NONE && self.one_type(ty, other)).then_some(())?;
        (self.of_propositions.took, self.until) =
        );
        *(self.of_propositions.plain.entry(it))
        .collect()
        // (x y : A) → x ≡ y
        /// goals that were tried beside truncations, or from what they hold
        /// the truncations at hand, and how many have been opened
        all
        all.retain(|it| {
        else {
        for (k, (&(x, y), path)) in pairs.iter().zip(paths).enumerate() {
        for (value, its) in at_hand {
        for (x, ty) in proofs {
        for n in (0..self.terms.len() as u32).map(N) {
        found
        if !due
        if !self.how.means.proofs || !self.a_level_is_said() {
        if !self.how.means.proofs || !self.has_a_shut_truncation() {
        if late || !(self.propositions.tried).insert((goal.is, shut << 16 | self.way.depth.0)) {
        if let Ok(no) = self.a_try(A_TRY, |s| s.close(Goal { is, ..goal })) {
        if needs_a_lemma && entries.len() == listed && !entries.iter().any(|it| says_one(self, it))
        if ty == Val::NONE || self.call.for_search {
        kept!(self.propositions.known, it, {
        known: Table<St, Option<P>>,
        let ([Some(l), Some(k)], Some(rec)) = (levels, self.tc.built_in(FOR_PROPOSITIONS[0]))
        let (call, tc) = (self.call, &mut *self.tc);
        let (cx, call, ty) = (self.cx, self.call, self.ty(it));
        let (cx, i) = self.tc.m.assume(outer, Val::INTERVAL);
        let (inside, _) = self.truncates(it.says).expect("a truncation");
        let (is, ty) = (self.stated(self.kit.absurd), self.ty(goal.is));
        let (it, ty) = (self.stated(inside), self.ty(goal.is));
        let (mut first, mut any) = (Map::default(), false);
        let (mut met, mut proofs) = (Set::default(), Vec::new());
        let (mut ty, mut last) = (self.tc.m.type_text(rec), None);
        let (path, says) = (self.tc.path(body), self.equation(a, b));
        let [a, inner, family, x, y] = [0, 1, 3, 1, 0].map(|k| self.tc.m.out().var(k));
        let [ty, other] = [a, b].map(|n| self.type_of(n));
        let [ty, other] = [a, b].map(|n| self.type_of(n));
        let all = self.levels_at_hand().into_iter();
        let at_hand = self.levels_as_values();
        let began = self.steps();
        let body = match self.head(a) {
        let body = quoted(self.tc.m, cx, body, ty)?;
        let both = [self.term(a), self.term(b)];
        let bound = self.bound_here().into_iter();
        let data = self.tc.m.data(d);
        let due = self.tries == 0 && !self.how.means.proofs && !self.how.means.holds_back;
        let entry = |s: &mut Self, listed: &super::list::Listed| {
        let equal = on.then(|| self.is_a_proposition(it))??;
        let found = self.a_stage(A_TRY, |s| s.close(goal)).ok();
        let found = self.tc.a_look(left, |tc| {
        let found = self.truncates(it).filter(|_| !self.call.for_search)?;
        let head = self.force(ty);
        let head = self.former(it);
        let head = self.tc.m.node(self.tc.m.terms.head_of(last?));
        let inside = |s: &mut Self| {
        let it = self.propositions.truncated[self.propositions.opened.at()];
        let it = self.stated(ty);
        let it = self.stated(ty);
        let late = self.way.stage.0 > 0 && self.chooses();
        let left = FOR_LEVELS.saturating_sub(self.of_propositions.took);
        let levels = [inside, ty].map(|ty| self.tc.m.sort_of(self.cx.depth, ty).level().ok());
        let listed =
        let listed = entries.len();
        let looks_so = *(self.of_propositions.no_values.entry(it))
        let looks_so = self.of_propositions.no_values.get(&it) == Some(&true);
        let may = looks_so || self.says(it) == Says::Opaque && !self.levels_at_hand().is_empty();
        let mut all = Vec::from(&*self.facts.functions);
        let mut at = Vec::new();
        let mut entries = Vec::from_iter(call.list.iter().map(|it| entry(self, it)));
        let needs_a_lemma = self.says(it) != Says::Empty
        let on = self.may_be_a_proof(a);
        let outer = self.cx;
        let p = match last {
        let pairs = Vec::from_iter(
        let path = self.as_path(path, a, b);
        let path = self.tc.m.later_in(outer.env, path);
        let path = self.tc.path_type(family, x, y);
        let path = self.val(path, self.ty(says));
        let paths = Vec::from_iter(pairs.iter().map(|&(x, y)| {
        let reach = self.tc.reach.len();
        let rec = self.tc.built_in(FOR_PROPOSITIONS[0])?;
        let says = |it: &super::list::Listed| hlevel::says_a_level(tc, call.cx, it.function.ty);
        let says_one = |s: &mut Self, it: &(Lemma, Rc<[bool]>, Val, usize)| {
        let shut = self.propositions.truncated.len() as u64;
        let Some((inside, c)) = self.holds_inside(goal.is) else {
        let Some(equal) = self.is_a_proposition(goal.is) else {
        let terms = bound.filter(|&l| self.tc.m.entry_at(cx, l) == Entry::Var);
        let terms = Vec::from_iter(terms);
        let text = self.tc.m.out().pis(&[a, inner], path);
        let took = self.steps() - began;
        let ty = self.ty(goal.is);
        let ty = self.ty(it);
        let ty = self.type_of(n);
        let value = |it: Fact| {
        let View::Data(d, _, _, args) = self.view(head) else {
        let wanted = self.tc.m.eval_with(Scope::empty(Lenv::NONE), &[ty], text);
        let which = match self.head(a) {
        listed || !self.levels_at_hand().is_empty()
        matches!(head, Node::Data(it, ..) if it == d).then_some((args.get(0), data.first_con))
        may && self.how.means.proofs
        Ok(any)
        Ok(None)
        Ok(Some(self.pf(Pf::Con(c, [p].into()), Of::Type(ty))))
        opened: Number,
        pub truncated: Stack<Fact>,
        self.follow()?;
        self.how.means.proofs = found.is_some();
        self.how.means.proofs = true;
        self.how.means.proofs.then_some(found)
        self.is_a_statement(it).ok()?.then_some(())?;
        self.is_in_scope(ty).then_some(())?;
        self.join(path);
        self.levels_as_values();
        self.met.proofs_apart && !self.of_propositions.found
        self.met.proofs_apart |= looks_so;
        self.met.wants.proofs = true;
        self.met.wants.proofs |= may;
        self.of_propositions.found |= matches!(found, Some(Some(_)));
        self.one_type(ty, other).then_some(())?;
        self.probe();
        self.propositions.opened.0 += 1;
        self.propositions.opened.at() < self.propositions.truncated.len()
        self.tc.check(outer, path, self.ty(says)).ok()?;
        self.tc.reach.extend(terms);
        self.tc.reach.truncate(reach);
        self.toil(all.len() as u64);
        self.toil(self.terms.len() as u64);
        self.under(|s, place| {
        Some(())
        Some((found.or_broken(&self.broken)??, wanted))
        Some(self.app(equal, &both, Of::Path(a, b)))
        tried: Once<(St, u64)>,
        while let Node::Pi(dom, rest) = self.tc.m.node(ty) {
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
        })
        })
        }));
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    /// A goal `∥ A ∥₁` from `A`: as a try, once in a case; or, if `last`, with all that is left.
    /// A proof that any two elements of the type are equal.
    /// An entry or a function at hand says that a type is a proposition, a set or the like.
    /// At the first dead end, a short try under `Means::proofs`, which stays on if it succeeds.
    /// By its form alone.
    /// For a goal that is no proposition: by way of ⊥, and not in a case that a late means has made, if a choice hangs on it.
    /// For the prelude's `∥ A ∥₁`: `A`, and the constructor.
    /// it has proved something
    /// Joins the arguments and fields that prove one proposition, however deep they stand. Whether there were such.
    /// Joins two values of one constructor or record type whose fields are the same, but for proofs whose types move with them.
    /// The functions at hand that say that a type is a proposition, a set or the like.
    /// The path between two elements of one proposition.
    /// The same as a term of the context in hand, with its type.
    /// The same, if `Means::proofs` is on; else that is noted as wanted.
    /// the steps that `hlevel` has taken
    /// The values of those that are not listed, with their types. The context may grow by variables that stand for them.
    /// Two terms differed in what may be proofs, and no type was shown to be a proposition.
    /// Where a proposition is to be proved, the next truncation at hand gives what it holds. Elsewhere see `beside_truncations`.
    /// whether a type asks for no value, is plainly a proposition, or ends in a level
    /// whether an entry ends in a level, once that is asked
    /// Whether the term may be a proof and `Means::proofs` is on. If only the first, the means is noted as wanted.
    fn beside_truncations(&mut self, goal: Goal) -> Try<Option<P>> {
    fn by_hlevel(&mut self, it: St) -> Option<(Tm, Val)> {
    fn levels_as_values(&mut self) -> Vec<(Val, Val)> {
    fn levels_at_hand(&mut self) -> Vec<Fact> {
    found: bool,
    levels: Map<St, bool>,
    listed: Option<bool>,
    looked: bool,
    no_values: Map<St, bool>,
    plain: Map<St, bool>,
    pub fn a_level_is_said(&mut self) -> bool {
    pub fn a_look_inside(&mut self, goal: Goal) -> Option<P> {
    pub fn by_what_it_holds(&mut self, goal: Goal, last: bool) -> Try<Option<P>> {
    pub fn equal_proofs(&mut self, a: N, b: N) -> Option<P> {
    pub fn has_a_shut_truncation(&self) -> bool {
    pub fn holds_inside(&mut self, it: St) -> Option<(Val, ConId)> {
    pub fn is_a_proposition(&mut self, it: St) -> Option<P> {
    pub fn is_plainly_a_proposition(&mut self, it: St) -> bool {
    pub fn join_over_proofs(&mut self, a: N, b: N) -> Option<()> {
    pub fn join_proofs(&mut self) -> Try<bool> {
    pub fn may_be_a_proof(&mut self, n: N) -> bool {
    pub fn open_a_truncation(&mut self, goal: Goal) -> Try<Option<P>> {
    pub fn proofs_stay_apart(&self) -> bool {
    pub fn truncates(&mut self, it: St) -> Option<(Val, ConId)> {
    pub struct Propositions {
    took: u64,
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Opening and proving truncations, and joining two proofs of a proposition. `hlevel` proves that a type is a proposition.
/// The steps that `hlevel` has in a search, and those of a try with truncations or proofs.
/// What lasts for the search.
const A_TRY: u64 = 30_000;
const FOR_LEVELS: u64 = 100_000;
impl Search<'_, '_, '_> {
pub struct Kept {
undone! {
use antt_values::cube::FIELDS;
use antt_values::{Binder, ConId, Entry, Lenv, Map, Name, Node, Scope, Set, Tm, Val, View};
use crate::hlevel;
use crate::lemma::Lemma;
use std::rc::Rc;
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
}
}
}
