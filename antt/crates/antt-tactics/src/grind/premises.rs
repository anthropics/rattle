// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Implications and instances that wait for their premises; how a statement stands at the values; proofs that need no split.

use super::facts::{Fact, From};
use super::learn::Known;
use super::proof::{Of, P, Pf};
use super::says::{Says, St};
use super::search::FINAL;
use super::search::Goal;
use super::splits::Split;
use super::terms::{Brought, Head, N};
use super::told::Count;
use super::trail::{Flag, Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::FIELDS;
use antt_values::{ConId, Map, Name, Set, Tag, Val, View};
use std::rc::Rc;

/// How deep a statement is gone into, what stuck types compute to included.
const DEEP: u32 = 64;
/// Values with more fields than this are not told apart by splits on fields of which nothing else speaks.
const FEW_FIELDS: usize = 4;
/// From this depth on, a part of a statement is judged once.
const FAR: u32 = 6;
/// The steps of a premise that is proved as a goal, and of one that asks for a value or was put off; how many such tries nest.
const A_TRY: u64 = 500_000;
const A_SHORT_TRY: u64 = 30_000;
const TRIES: usize = 2;
/// How many parts of a type are weighed.
const PARTS: u32 = 200;

undone! {
    pub struct Premises {
        all: Stack<Rc<Waits>>,
        /// by their places in `all`
        concluded: Once<u32>,
        /// the first split for a premise that holds at the values, and for one that they leave open
        asked: Now<[Option<Split>; 2]>,
        proved: Table<St, P>,
        /// how many of the orders that were lacked have been looked at
        lacked: Number,
        /// premises tried as goals, each with the depth of the case, `last`, and the means that were on
        tried: Once<(St, u64, bool, u64)>,
        /// how many of `all` have been judged, and `what_premises_go_by` at that time
        judged: Number,
        judged_at: Number,
        /// the tries that were put off are due
        last: Flag,
        /// the premises in hand are those of a lemma that was asked for
        pub of_an_ask: Flag,
        out_of_sight: Flag,
        /// one idle split for a value is due
        pub idle: Flag,
        /// the premises that are being proved as goals, the outermost first
        pub trying: Stack<St>,
        /// how many of `Kept::unfolded` are under way
        unfolded: Number,
    }
}

/// A function at terms for its variables, which waits for its premises.
struct Waits {
    f: (P, Val),
    terms: Vec<Option<Val>>,
    premises: Vec<St>,
    end: St,
    /// a later type names the proof of a premise
    named: bool,
    from: From,
    lemma: Option<u32>,
    brought: Brought,
}

/// How a statement stands at the values.
#[derive(Clone, Copy, PartialEq)]
pub enum Truth {
    Holds,
    Fails,
    /// the values do not tell; this split would
    Open(Split),
}

/// A proof; else the split that would help, if any.
pub type Outright = Result<P, Option<Split>>;

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    applied: Set<u32>,
    /// what was proved as a goal of its own
    proved: Map<St, P>,
    /// the stuck types that are being gone into by what they have computed to, the outermost first
    unfolded: Vec<N>,
    /// for the parts from depth `FAR` on, which may be met in many ways: how each stands, and those with no proof
    truths: Map<(St, bool, Val), Truth>,
    unproved: Map<(St, bool, Val), Option<Split>>,
    /// the steps that outermost tries have taken in vain: for instances that wait, and for lemmas that a goal or a pair has asked for
    lost: [u64; 2],
    /// an idle split was left out
    idle: bool,
    /// a try was put off
    pub put_off: bool,
    /// those whose last try was broken off
    cut: Set<St>,
    /// the orders for want of which alone a record was not built
    pub lacked: Vec<(N, N)>,
}

impl Search<'_, '_, '_> {
    /// The function `f`, with its type, at these terms; an argument with none is a premise. Its end becomes a fact once the premises
    /// are proved, or now if it has none. What it brings is marked as `terms.brought` says now. `lemma`: its number, for the refusal.
    pub fn waits(
        &mut self,
        f: (P, Val),
        terms: &[Option<Val>],
        from: From,
        lemma: Option<u32>,
    ) -> Try {
        let (mut premises, mut named, mut end) = (Vec::new(), false, f.1);
        for term in terms {
            let (dom, pi) = self.tc.term_pi(end).expect("an argument");
            let x = term.unwrap_or_else(|| {
                premises.push(self.stated(dom));
                let its = self.tc.mentions_its_variable(pi);
                named |= its;
                if its { self.tc.rigid(dom).1 } else { Val::STAR }
            });
            end = self.tc.m.pi_cod(pi, x);
        }
        // (`grind` chooses no type for a premise)
        if !self.ground && (premises.iter()).any(|&it| self.is_a_family(self.ty(it))) {
            return Ok(());
        }
        let (end, brought, terms) = (self.stated(end), self.terms.brought, terms.to_vec());
        let it = Rc::new(Waits {
            f,
            terms,
            premises,
            end,
            named,
            from,
            lemma,
            brought,
        });
        if it.premises.is_empty() {
            return self.concluded(&it, true).map(|_| ());
        }
        // (one that ends in its own premise says nothing, but the terms of its equations may fit keys)
        let idle = it.premises.contains(&end);
        if !idle || matches!(self.says(end), Says::Eq(..)) {
            it.premises.iter().for_each(|&p| self.see_statement(p));
        }
        if idle {
            return Ok(());
        }
        self.add_statement(end, 0, &mut Set::default());
        self.premises.all.push(it);
        Ok(())
    }

    /// A function at hand waits for its first arguments, as far as no type depends on them. `grind` leaves out one that ends in data.
    pub fn an_implication(&mut self, it: Fact) -> Try {
        let (mut end, mut premises) = (it.says, 0);
        while let Says::Implies(_, rest) = self.says(end) {
            (end, premises) = (rest, premises + 1);
        }
        if !(self.ground || self.is_a_statement(end)?) {
            return Ok(());
        }
        let ty = self.ty(it.says);
        self.waits((it.by, ty), &vec![None; premises], it.from, None)
    }

    pub fn note_applied(&mut self, lemma: u32) {
        self.of_premises.applied.insert(lemma);
    }

    /// Whether an instance of the lemma has been concluded in this search.
    pub fn was_applied(&self, lemma: u32) -> bool {
        self.of_premises.applied.contains(&lemma)
    }

    /// Adds to the graph the terms by which it stands or falls.
    fn add_statement(&mut self, it: St, deep: u32, met: &mut Set<St>) {
        self.probe();
        self.toil(1);
        let parts = match self.says(it) {
            _ if self.is_far_inside(deep) || !met.insert(it) => return,
            Says::Le(a, b) | Says::Eq(a, b) => return [a, b].into_iter().for_each(|n| self.add(n)),
            Says::Implies(..) | Says::Each | Says::Sum => self.inner(it),
            Says::Empty | Says::Cube => return,
            _ => {
                let ty = self.type_term(it);
                return self.add(ty);
            }
        };
        (parts.into_iter()).for_each(|p| self.add_statement(p, deep + 1, met));
    }

    /// `hopes`: what only a try could prove counts as holding.
    fn truth_of(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
        if deep < FAR {
            if !self.of_premises.truths.is_empty() {
                self.of_premises.truths = Map::default();
            }
            return self.truth_anew(it, hopes, deep);
        }
        self.toil(1);
        let key = (it, hopes, self.cx.env.list);
        Ok(kept!(self.of_premises.truths, key, {
            self.truth_anew(it, hopes, deep)?
        }))
    }

    /// Whether a part of a statement stands too deep to be looked at. `grind_qf` has no such count.
    pub fn is_far_inside(&self, deep: u32) -> bool {
        deep > DEEP && !self.ground
    }

    fn truth_anew(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
        use Truth::*;
        self.probe();
        self.toil(1);
        let of = |holds| if holds { Holds } else { Fails };
        Ok(match self.says(it) {
            _ if self.is_far_inside(deep) => Fails,
            Says::Le(a, b) => of(self.value(a) <= self.value(b)),
            Says::Eq(a, b) => self.equal_at_the_values((a, b), hopes, deep)?,
            Says::Empty => Fails,
            Says::Each => {
                let parts = self.parts(it);
                self.truth_of_all(&parts, hopes, deep)?
            }
            Says::Implies(a, b) => match self.truth_of(b, hopes, deep + 1)? {
                Holds => Holds,
                end => match (self.truth_of(a, !hopes, deep + 1)?, end) {
                    (Fails, _) => Holds,
                    _ if self.at_hand(it).is_some() => Holds,
                    (Holds, end) => end,
                    (open, _) => open,
                },
            },
            Says::ForAll | Says::Record if hopes && self.is_tried_now(it) => Holds,
            Says::Data if self.a_bare_constructor(it).is_some() => Holds,
            _ if hopes && self.premises.proved.get(&it).is_some() || self.at_hand(it).is_some() => {
                Holds
            }
            Says::Sum => {
                let mut best = Fails;
                let sides = self.sides(it);
                for side in sides.chunk_by(|a, b| a == b).flat_map(|same| &same[0]) {
                    match self.truth_of_all(side, hopes, deep)? {
                        Holds => return Ok(Holds),
                        its if best == Fails => best = its,
                        _ => {}
                    }
                }
                best
            }
            Says::Opaque if let Some((inside, _)) = self.holds_inside(it) => {
                let inside = self.stated(inside);
                match hopes && !self.is_of_numbers(inside, deep) {
                    true => Holds,
                    false => self.truth_of(inside, false, deep + 1)?,
                }
            }
            Says::Opaque => match self.computed(it) {
                Ok((ty, to)) => (self.unless_met(ty, |s| s.truth_of(to, hopes, deep + 1)))
                    .unwrap_or(Ok(Fails))?,
                Err(on) => on.map_or(Fails, Open),
            },
            _ => Fails,
        })
    }

    /// A record with a field that cannot be written comes from a fact as a rule, so it is tried last.
    fn is_tried_now(&mut self, it: St) -> bool {
        let waits = !self.premises.last.0 && self.is_shut(it);
        self.of_premises.put_off |= waits;
        !waits
    }

    /// Made of orders and equations of numbers alone, so that the values tell how it stands.
    fn is_of_numbers(&mut self, it: St, deep: u32) -> bool {
        self.probe();
        match self.says(it) {
            _ if deep > DEEP => false,
            Says::Le(..) => true,
            Says::Eq(a, _) => self.is_a_number(a),
            Says::Sum | Says::Each => {
                (self.inner(it).into_iter()).all(|it| self.is_of_numbers(it, deep + 1))
            }
            _ => (self.truncates(it).map(|it| self.stated(it.0)))
                .is_some_and(|it| self.is_of_numbers(it, deep + 1)),
        }
    }

    fn truth_of_all(&mut self, all: &[St], hopes: bool, deep: u32) -> Try<Truth> {
        let mut worst = Truth::Holds;
        for &it in all.chunk_by(|a, b| a == b).map(|same| &same[0]) {
            match self.truth_of(it, hopes, deep + 1)? {
                Truth::Fails => return Ok(Truth::Fails),
                its if worst == Truth::Holds => worst = its,
                _ => {}
            }
        }
        Ok(worst)
    }

    /// Numbers go by their values, values of one constructor by their fields, and functions by `hopes`.
    fn equal_at_the_values(&mut self, (a, b): (N, N), hopes: bool, deep: u32) -> Try<Truth> {
        self.probe();
        self.toil(1);
        if self.same(a, b) {
            return Ok(Truth::Holds);
        } else if self.is_a_number(a) {
            let equal = self.is_a_number(b) && self.value(a) == self.value(b);
            return Ok(if equal { Truth::Holds } else { Truth::Fails });
        } else if deep > DEEP || self.is_denied(a, b) {
            return Ok(Truth::Fails);
        } else if hopes && (self.type_head(a).tag() == Tag::Pi || self.may_be_a_proof(a)) {
            return Ok(Truth::Holds);
        }
        self.face_to_face(a, b)?;
        let Some(mut pairs) = self.like_fields(a, b) else {
            let open = self.side_to_split(a, b);
            return Ok(open.map_or(Truth::Fails, |n| Truth::Open(Split::Term(n))));
        };
        pairs.dedup();
        let (mut worst, wide, mut idle) = (Truth::Holds, pairs.len() > FEW_FIELDS, 0);
        for pair in pairs {
            match self.equal_at_the_values(pair, hopes, deep + 1)? {
                Truth::Fails => return Ok(Truth::Fails),
                Truth::Open(it) if wide && self.one_too_many(it, &mut idle) => {
                    return Ok(Truth::Fails);
                }
                its if worst == Truth::Holds => worst = its,
                _ => {}
            }
        }
        Ok(worst)
    }

    /// Counts the idle splits of one value, of which one is made among the last means.
    fn one_too_many(&mut self, it: Split, idle: &mut u32) -> bool {
        *idle += u32::from(self.is_idle(it));
        self.of_premises.idle |= *idle > 0;
        *idle > self.premises.idle.0.into()
    }

    /// An idle split waits for [`Search::an_idle_split`].
    pub fn waits_as_idle(&mut self, n: N) -> bool {
        !self.premises.idle.0 && self.one_too_many(Split::Term(n), &mut 0)
    }

    /// A late means: a value that differs in one idle field asks for the split.
    pub fn an_idle_split(&mut self) -> bool {
        let due = self.has_met_idle_fields() && self.way.kept_whole.get().is_none();
        due && !std::mem::replace(&mut self.premises.idle.0, true)
    }

    pub fn has_met_idle_fields(&self) -> bool {
        self.of_premises.idle
    }

    /// A split on a term with several constructors that no denial, match or call names: its cases tell nothing.
    fn is_idle(&mut self, it: Split) -> bool {
        let Split::Term(n) = it else { return false };
        let (ty, root) = (self.type_head(n), self.root(n));
        let plain = |s: &Self, it| matches!(s.head(it), Head::Var(..) | Head::Proj(_));
        let holds = |s: &Self, it| matches!(s.head(it), Head::Con(_) | Head::Rec(_));
        self.toil(self.denied().len() as u64);
        self.data_of(ty).is_some_and(|it| it.0.cons.len() > 1)
            && self.class(n).into_iter().all(|it| plain(self, it))
            && self.users(n).into_iter().all(|it| holds(self, it))
            && (self.denied().iter()).all(|it| self.root(it.0) != root && self.root(it.1) != root)
    }

    pub fn is_denied(&mut self, a: N, b: N) -> bool {
        let (a, b) = (self.root(a), self.root(b));
        let is = |it: &(N, N, P, Val)| {
            let (x, y) = (self.root(it.0), self.root(it.1));
            (x, y) == (a, b) || (x, y) == (b, a)
        };
        let (found, looked) = (self.denied().iter().any(is), self.denied().len());
        self.toil(looked as u64);
        found
    }

    /// For two terms that are known as values of one constructor or record type: their parts, side by side.
    pub fn like_fields(&self, a: N, b: N) -> Option<Vec<(N, N)>> {
        let (x, y) = (self.form(a)?, self.form(b)?);
        let like =
            self.head(x) == self.head(y) && matches!(self.head(x), Head::Con(_) | Head::Rec(_));
        like.then(|| self.side_by_side(x, y))
    }

    /// It is of data with no index, path or recursion, and may be split.
    pub fn is_flat(&mut self, n: N) -> bool {
        let ty = self.type_head(n);
        matches!(self.view(ty), View::Data(d, ..) if self.data_is_flat(d)) && self.may_be_split(n)
    }

    /// What a stuck type has computed to, as a term and as a statement, which is in sight if the type is; else a split on what it
    /// waits for.
    fn computed(&mut self, it: St) -> Result<(N, St), Option<Split>> {
        let ty = self.type_term(it);
        self.add(ty);
        match self.form(ty) {
            Some(to) if to != ty => {
                let (now, seen) = (self.stated(self.shown(to)), self.equal.seen.len());
                if self.is_seen(ty) {
                    self.see_statement(now);
                }
                if self.equal.seen.len() > seen {
                    self.follow().map_err(|_| None)?;
                }
                Ok((to, now))
            }
            Some(_) => Err(None),
            None => Err(self.waits_for(ty).map(Split::Term)),
        }
    }

    /// Work on what a stuck type has computed to, unless such work on the same type is under way.
    pub fn unless_met<T>(&mut self, form: N, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let outer = self.premises.unfolded;
        self.of_premises.unfolded.truncate(outer.at());
        let around = &self.of_premises.unfolded;
        (!around.iter().any(|&it| self.same(it, form))).then_some(())?;
        self.of_premises.unfolded.push(form);
        self.premises.unfolded.0 += 1;
        let done = work(self);
        self.premises.unfolded = outer;
        Some(done)
    }

    /// The term on which a stuck term's match waits, if it may be split.
    pub fn waits_for(&mut self, mut n: N) -> Option<N> {
        while matches!(self.head(n), Head::App | Head::Proj(_)) {
            n = self.kid(n, 0);
        }
        let on = matches!(self.head(n), Head::Elim(_)).then(|| self.kid(n, 0))?;
        let unrolls = self.would_unroll(n);
        (self.form(on).is_none() && !unrolls && self.may_be_split(on)).then_some(on)
    }

    /// A proof with no split, for which parts that bind a variable may be tried as goals of their own.
    pub fn with_tries(&mut self, it: St) -> Try<Outright> {
        self.outright_or_tried(it, true, 0)
    }

    pub fn outright_or_tried(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
        self.probe();
        self.toil(1);
        if let Some(&known) = self.premises.proved.get(&it) {
            return Ok(Ok(known));
        } else if self.is_far_inside(deep) {
            return Ok(Err(None));
        }
        let (key, kept) = ((it, tries, self.cx.env.list), &mut self.of_premises);
        if deep < FAR && !(kept.unproved.is_empty() && kept.truths.is_empty()) {
            (kept.unproved, kept.truths) = Default::default();
        } else if let Some(&known) = kept.unproved.get(&key) {
            return Ok(Err(known));
        }
        let found = self.proof_anew(it, tries, deep)?;
        match found {
            Ok(p) => self.premises.proved.insert(it, p),
            Err(split) if deep >= FAR => _ = self.of_premises.unproved.insert(key, split),
            Err(_) => {}
        }
        Ok(found)
    }

    fn proof_anew(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
        self.probe();
        let (ty, head, says) = (self.ty(it), self.former(it), self.says(it));
        if let Says::Eq(a, b) = says {
            return self.equal_outright(a, b, deep);
        } else if says == Says::Data
            && let Some(p) = self.some_datum(it)
        {
            return Ok(Ok(p));
        } else if (says != Says::Sum || self.held_inside(it).further_in)
            && (says != Says::Each || self.predicate(it).is_some() || !self.is_a_statement(it)?)
            && let Some(p) = self.at_hand(it)
        {
            return Ok(Ok(p));
        } else if matches!(says, Says::ForAll | Says::Record | Says::Implies(..)) {
            self.wants_an_element(it);
        }
        Ok(match says {
            Says::Le(a, b) if self.value(a) > self.value(b) => Err(None),
            Says::Le(a, b) => self.follows_le(a, b)?.ok_or(Some(Split::Order(a, b))),
            Says::Each => {
                let (parts, labels) = (self.parts(it), self.tc.m.labels(head));
                let all = self.proofs_of(&parts, tries, deep)?;
                all.map(|all| self.pf(Pf::Rec(labels, all.into()), Of::Type(ty)))
            }
            // (`grind_qf` takes a side that needs no try first)
            Says::Sum
                if tries
                    && self.ground
                    && let Ok(p) = self.proof_anew(it, false, deep)? =>
            {
                Ok(p)
            }
            Says::Sum => {
                let View::Data(d, ..) = self.view(head) else {
                    unreachable!("a sum")
                };
                let (first, mut asked) = (self.tc.m.data(d).first_con.0, None);
                let (own, mut past) = (self.witnesses.for_the_goal.0, false);
                for (side, c) in self.sides(it).iter().zip(first..) {
                    let Some(side) = side else { continue };
                    let since = self.breaks();
                    match self.truth_of_all(side, tries, deep)? {
                        Truth::Fails => {}
                        Truth::Open(split) => asked = asked.or(Some(split)),
                        Truth::Holds => match self.proofs_of(side, tries, deep)? {
                            Ok(all) => {
                                self.call.chose_past_a_cut.update(|it| it || past);
                                return Ok(
                                    Ok(self.pf(Pf::Con(ConId(c), all.into()), Of::Type(ty))),
                                );
                            }
                            Err(split) => asked = asked.or(split),
                        },
                    }
                    self.met.passed_a_cut = false;
                    if own && !self.may_pass_over(side, since) {
                        let open = side.iter().find_map(|&it| self.unsettled(it, deep + 1));
                        return Ok(Err(asked.or(open)));
                    }
                    past |= self.met.passed_a_cut;
                }
                self.at_hand(it).ok_or(asked)
            }
            Says::Opaque if let Some((inside, c)) = self.holds_inside(it) => {
                let inside = self.stated(inside);
                let sum = self.says(inside) == Says::Sum;
                match self.outright_or_tried(inside, tries && sum, deep + 1)? {
                    Ok(p) => Ok(self.pf(Pf::Con(c, [p].into()), Of::Type(ty))),
                    Err(asked) if tries && !self.is_of_numbers(inside, deep) => {
                        self.as_a_goal(it)?.ok_or(asked)
                    }
                    asked => asked,
                }
            }
            Says::Opaque => match self.computed(it) {
                Ok((from, to)) => {
                    let its = self.unless_met(from, |s| s.outright_or_tried(to, tries, deep + 1));
                    its.unwrap_or(Ok(Err(None)))?.map(|p| {
                        let here = self.type_term(it);
                        let path = self.explain(from, here);
                        self.moved(path, p, ty)
                    })
                }
                Err(on) => Err(on),
            },
            Says::Implies(a, b) => self.an_implication_outright(it, (a, b), tries, deep)?,
            Says::ForAll | Says::Record if tries && self.is_tried_now(it) => {
                self.as_a_goal(it)?.ok_or(None)
            }
            _ => Err(None),
        })
    }

    fn proofs_of(
        &mut self,
        all: &[St],
        tries: bool,
        deep: u32,
    ) -> Try<Result<Vec<P>, Option<Split>>> {
        let mut proofs = Vec::new();
        for &it in all {
            match self.outright_or_tried(it, tries, deep + 1)? {
                Ok(p) => proofs.push(p),
                Err(split) => return Ok(Err(split)),
            }
        }
        Ok(Ok(proofs))
    }

    /// Proves numbers equal by the arithmetic, and values by their fields.
    pub fn equal_outright(&mut self, a: N, b: N, deep: u32) -> Try<Outright> {
        self.probe();
        self.toil(1);
        if self.same(a, b) {
            return Ok(Ok(self.explain(a, b)));
        } else if self.is_a_number(a) {
            if self.value(a) != self.value(b) {
                return Ok(Err(None));
            }
            let found = self.follows_eq(a, b)?;
            found.into_iter().for_each(|p| self.join(p));
