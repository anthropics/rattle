


















                        "Unshown",
                        vec![argument, ("under_a_binder", Part::Flag(under))],
                    (Short::Endless(it), Part::Form("WouldNeverEnd", vec![why]))
                    (Short::Rounds, Part::Form("AfterItsRounds", vec![rounds]))
                    )
                    let argument = ("argument", Part::Name(name));
                    let rounds = ("rounds", Part::Number(ROUNDS as i128));
                    let why = ("why", it.part(self.rules));
                    Part::Form(
                    || it.levels.is_empty() && self.list.facts.iter().any(a_lemma));
                && !bound.contains(&it.entry)
                && (state.rewriting.applied.contains(&it.entry)
                && any_node(self.tc.m.terms, term, &mut Default::default(), a_let)
                && served
                ("ended", ended.part(share)),
                ("equation", rules.entry(equation)),
                ("equations", Part::List(named.collect())),
                ("fits_a_part_of", of),
                ("more_equations", more(entries.len(), NAMED.0)),
                ("more_wanted", more(all.len(), NAMED.1)),
                ("premise", Part::Tm(cx, premise)),
                ("rewritten_to", left),
                ("stopped", Part::List(stopped.collect())),
                ("wanted", Part::List(told.collect())),
                .all(|it: &(usize, _)| it.0 != equation.of.entry)
                .into_iter()
                .iter()
                .map(|it| (it.0.entry, why(it.0.why), it.1));
                bound.push(it.entry);
                break (None, used);
                entries.push((equation.of.entry, n));
                Err(Short::Endless(it)) => {
                Err(Short::Refused(_)) => break (None, used),
                Err(Short::Rounds) => {
                let (term, ty) = self.tc.at_level_0(cx, (term, it.ty), &it.levels);
                let (ty, body) = (self.tc.m.quote(cx, ty), self.tc.m.shift(proof, 1));
                let entry = self.rules.has.equations[n].of.entry;
                let row = vec![("entry", listed[entry].written()), ("why", why)];
                Ok(it) => break (Some(it), used),
                once.push(entry);
                proof = self.tc.m.out().let_in(Name(0), ty, term, body);
                rows.push(Part::Row(row));
                self.rules.barred.push(n);
                self.rules.search.rewriting.looped.push(entry);
                Unfit::Bare(_) => Part::Form("BareVariable", Vec::new()),
                Unfit::LineVaries => Part::Form("LineVaries", Vec::new()),
                Unfit::NoEnds => Part::Form("NoEnds", Vec::new()),
                Unfit::Unshown(name, under) => {
                }
                }
                }
            "Rewriting",
            (it.wanted, it.left) = (was.0, was.1);
            (self.rules.barred, self.rules.by_eta.held_back) = (barred, true);
            (self.rules.search.rewriting.lemmas).extend(term.is_none().then_some(it.entry));
            (Short::Endless(one), Short::Endless(other)) => one == other,
            (Short::Rounds, Short::Rounds) => true,
            // (the rounds forget where nothing fitted while an equation was barred)
            ])
            ],
            _ => false,
            asked: Asked::default(),
            cx,
            goal,
            height,
            if !again {
            if !once.contains(&entry) {
            if !self.rules.barred.contains(&n) && self.rules.nests(self.tc, self.cx, n) {
            if entries
            if let Lemma::Term(term) = it.lemma
            it.looped.truncate(was.2);
            it.uses = self.served(used);
            let (equations, unfit) = self.tc.equations_of(self.list.kept.clone(), rules);
            let (stop, told) = match came {
            let a_lemma = |f: &Fact| f.of.entry == it.entry;
            let a_let = |node: Node| matches!(node, Node::Let(..));
            let again = matches!(stop, Short::Endless(_)) && self.bars(&used.0);
            let another = goal != call && tc.reading(here, call) != Some(of);
            let beside = rules.takes_back_from(0);
            let came = self.rules.rounds_of_their_own(self.tc, cx, goal)?;
            let entries = vec![("entries", Part::List(rows))];
            let it = &mut self.rules.search.rewriting;
            let of = of.map_or(Part::Absent, |t| Part::Tm(cx, t));
            let of = tc.reading(here, goal)?;
            let served = state.served.entries.contains(&it.entry)
            let stop = vec![("stop", stop.1.clone())];
            let term = (0..listed).find(|&k| has.givens[k].entry == Some(it.entry));
            let told = unfit
            let used = self.rules.marks();
            let why = |it| match it {
            None => {}
            None if fails => self.wanted.push((equation, of, premise)),
            own,
            Part::Row(vec![
            place,
            return Ok((None, Asked::default()));
            return Ok((None, paused.asked));
            return Ok(None);
            return;
            return;
            rules.puts_at_hand(beside);
            rules.rewrite_by(self.tc, equations);
            rules.rewrite_by(self.tc, rules.has.equations.to_vec());
            rules.search.rewriting.unfit = told.collect();
            self.rules.put_marks(clear.clone());
            self.rules.search.rewriting.applied.push(it.entry);
            self.rules.search.rewriting.left = Some(left);
            self.rules.search.rewriting.stops(stopped);
            self.tc.note(at, "search-a-rewriting-was-stopped", stop);
            self.tc.note(at, "search-does-not-rewrite-by", entries);
            Some((another.then_some(of), tc.reading(here, premise)?))
            Some(k) => _ = self.wanted.remove(k),
            Some(k) if fails => self.wanted[k].1 = self.wanted[k].1.and(of),
            stopped = stopped.or(Some((stop, told)));
            table: std::mem::take(&mut self.table),
            under_a_face: self.rules.under_a_face,
            used.extend(term.iter().chain(&it.settled_by));
            vec![
            {
            {
            }
            }
            }
            }
            }
            };
            };
        &mut self,
        (it.ended, it.cut, it.ran_out, it.left) = (false, false, false, None);
        (place, height, own): (usize, u32, bool),
        (rules.by_eta.held_back, rules.by_eta.wanted) = (true, false);
        (rules.most_rounds, rules.rounds.second) = (ROUNDS, false);
        (rules.search.rewriting).wants(tc, (equation, goal, ty), came.is_none());
        (self.rules.has.facts.iter().filter(served)).for_each(|f| f.fitted.set(true));
        )
        // (as it is written, with the projections of written records computed)
        // (nobody looks at what the telescope ends in)
        // (what did not fit once a count had run out may fit now)
        // (with more fits they may have proofs)
        as_it_was && !(depth..cx.depth).any(binds) && !rules.kept.written.may_name(tc, ty, depth);
        for (entry, why) in unfit.chain(looped) {
        for (n, equation) in rules.has.equations.iter().enumerate() {
        for it in (has.equations.iter().zip(equations)).filter_map(|it| it.1.then_some(&it.0.of)) {
        for it in (self.list.kept.iter()).filter(|_| state.rewriting.proved) {
        for n in (0..used.len()).filter(|&n| used[n]) {
        for stop in it.stopped.iter().filter(|_| !refused && it.proved) {
        goal: Val,
        if !fails && self.wanted.is_empty() || !self.asked.insert((it, fails)) {
        if !matches!(self.tc.m.sort_of(cx.depth, goal), Sort::Kan(_)) {
        if !rows.is_empty() {
        if !self.rules.by_eta.wanted {
        if !std::mem::replace(&mut rules.search.rewriting.read, true) {
        if goal == self.tc.goal {
        if let Some(it) = &mut fitted {
        if proof.is_none() {
        it.asked.clear();
        it.cut |= std::mem::take(&mut self.rules.cut_at_the_count) && !it.ended;
        it.cut || !it.stopped.is_empty()
        it.ended = true;
        it.proved |= proved;
        it.stopped.clear();
        it.wanted.clear();
        let ((equation, goal, premise), call, here) = (it, tc.goal, tc.cx);
        let (came, used) = loop {
        let (cx, state, mut bound) = (self.tc.cx, &self.rules.search, Vec::new());
        let (has, listed) = (&self.rules.has, self.listed());
        let (it, at, listed) = (&self.rules.search.rewriting, self.tc.at, &self.list.listed);
        let (it, mut entries) = (&rules.search.rewriting, Vec::new());
        let (mut once, mut rows) = (Vec::new(), Vec::new());
        let (rules, cx) = (&self.rules, self.tc.cx);
        let all = if it.ran_out { &[] } else { &it.wanted[..] };
        let back = self.tc.carried_back(cx, &turns, None, (x, 1));
        let barred = self.rules.barred.clone();
        let changed = came.filter(|it| !it.0.is_empty() && !self.rules.spent);
        let clear = (vec![false; marks.0.len()], vec![false; marks.1.len()]);
        let cut = rules.search.rewriting.cut;
        let cx = self.cx;
        let end = self.tc.mk(Node::Type(zero));
        let ended = if cut { Ended::BrokeOff } else { ended };
        let from = self.tc.m.eval_with(cx.env, &[left], from);
        let from = self.tc.m.out().pi(Name(0), x, end);
        let had = self.rules.barred.len();
        let it = &mut rules.search.rewriting;
        let it = &mut self.rules.search.rewriting;
        let it = &mut self.rules.search.rewriting;
        let it = &mut self.rules.search.rewriting;
        let it = &self.rules.search.rewriting;
        let known = (self.wanted.iter()).position(|it| (it.0, it.2) == (equation, premise));
        let left = it.left.map_or(Part::Absent, |it| Part::Val(cx, it));
        let left = self.tc.m.eval_in(cx.env, left);
        let left = self.written(left);
        let lemmas = std::mem::take(&mut it.lemmas);
        let looped = (it.looped.iter()).map(|&k| (k, Part::Form("FitsItsOwnResult", Vec::new())));
        let marks = self.rules.marks();
        let more = |all: usize, named| Part::Number(all.saturating_sub(named) as i128);
        let mut fitted = self.built((Head::Body(back), from, [true].into()), None);
        let mut stopped = None;
        let mut used = Vec::from_iter((0..listed).filter(|&k| givens[k]));
        let named = entries.iter().take(NAMED.0).map(|it| rules.entry(it.1));
        let new = |stop: &_| !self.ended && !self.stopped.iter().any(|it| same(it, stop));
        let paused = (self.rules.search.rewriting.paused.take()).expect("it was put back");
        let proof = self.searches(goal, self.depth, may)?.ok();
        let rules = &mut self.rules;
        let same = |it: &(Short, Part), stop: &(Short, Part)| match (&it.0, &stop.0) {
        let served = |f: &&Fact| proved && lemmas.contains(&f.of.entry);
        let Some((of, premise)) = tc.for_a_note(TO_TELL, write).flatten() else {
        let Some((turns, left)) = changed else {
        let stop = stop.filter(new);
        let stopped = it.stopped.iter().map(|it| it.1.clone());
        let told = all.iter().take(NAMED.1).map(wanted);
        let told = |it: &&(usize, Part, bool)| listed[it.0].by.is_none() && (it.2 || refused);
        let unfit = it.unfit.iter().filter(told).map(|it| (it.0, it.1.clone()));
        let wanted = |&(equation, of, premise): &(usize, Option<Tm>, Tm)| {
        let was = (it.wanted.clone(), it.left, it.looped.len());
        let write = |tc: &mut Tc| {
        let x = self.tc.m.out().var(0);
        let zero = self.tc.m.level_nat(0);
        match known {
        Ok((fitted, paused.asked))
        Ok(proof)
        Part::Form(
        proof
        return Ok(None);
        rules.barred.clear();
        rules.rewrites
        rules.rewrites = !rules.has.equations.is_empty();
        rules.rounds.may_differ(trying);
        rules.rounds.trying,
        rules.under_a_face,
        seeker.for_the_rounds(ty, at, &mut paused.asked)
        self.gives(Some(steps));
        self.rules.barred.len() > had
        self.rules.by_eta.held_back = false;
        self.rules.put_marks(marks);
        self.rules.search.rewriting.left.is_some()
        self.rules.search.rewriting.paused = Some(Paused {
        self.rules.search.table = Default::default();
        self.stopped.extend(stop);
        self.table = paused.table;
        self.tc.counts_anew();
        std::mem::take(&mut rules.rounds.left_open),
        tc.m.outer(cx, depth).env == paused.cx.env,
        used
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
        } else if !rules.barred.is_empty() {
        });
        };
        };
        };
        };
        };
        };
    ) -> Res<(Option<Instance>, Asked)> {
    );
    );
    // (a face may assume something of what was bound since, as at an end of a path, and leave all else as it is)
    // (a look that is broken off unwinds through here, and the search that waits needs its table back)
    // (if it unwound from rounds further in, those have the table)
    /// A search that rewrites has ended.
    /// a search that rewrites has proved its goal
    /// Bars the equations that were used and fit their own result. Whether there was one.
    /// no binder of a goal was entered on the way to the place
    /// Notes a premise that has no proof, if it can be shown where the call stands; or takes it off, once it has one.
    /// rounds were cut short at the search's count of steps
    /// Sets `rules.rewrites`, if an entry rewrites. Fits by η are held back.
    /// the entries that end in a path and rewrite nothing, with why, and whether they are marked
    /// the entries that have rewritten a goal
    /// the equation, the goal if it is not the call's, and the premise
    /// the equations have been read
    /// the fits ran out under a premise of an equation
    /// The listed terms that serve with a rewriting. A lemma that has rewritten has served if the search finds a proof.
    /// The notes on entries that rewrite nothing, and on stops where a proof was found.
    /// The pass, for a refusal.
    /// The proof under an idle `let` for each term with `let`s that has served a rewriting search as an equation or a lemma.
    /// The rounds write such a term without them, and the declaration rests on what they name.
    /// The rule from what the rounds leave of the goal, if they change it.
    /// The search once more, if a fit by η was held back. Where it fails, all stands as the first search has left it.
    /// the search that waits for the rounds
    /// the searches have ended, so no stop is told any more
    /// The searches that rewrite have ended. Whether a rewriting was stopped, so that not every way was tried.
    /// those of the search in hand that are no listed terms
    /// those that have fitted their own result
    /// what has been looked at for that
    /// what the call's goal came to
    /// Whether the equations have changed the call's goal.
    /// why goals were left as they stood
    applied: Vec<usize>,
    asked: Asked,
    asked: Set<((usize, Val, Val), bool)>,
    cut: bool,
    cx: Cx,
    fn bars(&mut self, used: &[bool]) -> bool {
    fn served(&mut self, (equations, givens): (Vec<bool>, Vec<bool>)) -> Vec<usize> {
    fn stops(&mut self, stop: Option<(Short, Part)>) {
    fn wants(&mut self, tc: &mut Tc, it: (usize, Val, Val), fails: bool) {
    goal: Val,
    height: u32,
    if let Some(equation) = trying.filter(|_| own && as_it_was) {
    if rules.rounds.left_open && !second {
    left: Option<Val>,
    lemmas: Vec<usize>,
    let (at, second) = ((paused.place, paused.height), seeker.rules.rounds.second);
    let (face, as_it_was) = (
    let (goal, own) = (paused.goal, paused.own && !paused.under_a_face);
    let (trying, open) = (
    let binds = |l| matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let);
    let came = came.unwrap_or_else(|it| resume_unwind(it))?;
    let came = catch_unwind(AssertUnwindSafe(|| {
    let depth = paused.cx.depth;
    let inner = seeker.rules.search.rewriting.paused.take();
    let mut seeker = Seeker::new(tc, rules, if outside { paused.cx } else { cx });
    let outside =
    let Some(mut paused) = rules.search.rewriting.paused.take() else {
    let used = came.map(|it| rules.search.used_by(it.by));
    looped: Vec<usize>,
    Ok(came.map(|it| it.val))
    own: bool,
    paused.table = inner.map_or(seeker.table, |it| it.table);
    paused: Option<Paused>,
    place: usize,
    pub fn a_rewriting_was_stopped(&mut self) -> bool {
    pub fn begins_to_rewrite(&mut self) -> bool {
    pub fn has_rewritten(&mut self, proved: bool) {
    pub fn notes_of_rewriting(&mut self, refused: bool) {
    pub fn rewrites_by_eta_too(&mut self, goal: Val, may: Means, steps: u64) -> Res<Option<Proof>> {
    pub fn rewriting_pass(&self, ended: Ended, share: u64) -> Part {
    pub fn rewrote_the_goal(&self) -> bool {
    pub fn with_the_lets(&mut self, mut proof: Tm) -> Tm {
    pub(super) ended: bool,
    pub(super) fn rewrites(
    pub(super) proved: bool,
    pub(super) ran_out: bool,
    read: bool,
    rules.rounds.left_open |= open;
    rules.rounds.second = second;
    rules.search.rewriting.paused = Some(paused);
    rules.tried.extend(used.into_iter().flatten());
    rules.under_a_face &= paused.under_a_face || !outside;
    rules.under_a_face = face;
    seeker.table = std::mem::take(&mut paused.table);
    stopped: Vec<(Short, Part)>,
    table: Table,
    under_a_face: bool,
    unfit: Vec<(usize, Part, bool)>,
    wanted: Vec<(usize, Option<Tm>, Tm)>,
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
    }));
    };
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Rewriting as a rule: `simp`'s rounds rewrite the goal by the list's equations, and what is left is the rule's premise.
/// How many equations, and how many premises that were wanted, a refusal names.
/// The rounds of one rewriting.
/// The rounds that a search has begun ask that search for the premise `ty` of the equation that they try at a place of `cx`.
/// The steps in which such a premise is written.
/// What the rewritings of an attempt keep.
const NAMED: (usize, usize) = (8, 3);
const ROUNDS: usize = 64;
const TO_TELL: u64 = 10_000;
impl Call<'_, '_, '_> {
impl Seeker<'_, '_, '_> {
impl State {
pub fn premise_of_a_rewriting(tc: &mut Tc, cx: Cx, rules: &mut Rules, ty: Val) -> Res<Option<Val>> {
pub struct State {
pub(super) struct Paused {
use antt_values::data::any_node;
use antt_values::{Cx, Entry, Name, Node, Set, Sort, Tm, Val};
use crate::added::*;
use crate::lemma::Lemma;
use crate::no::{Part, Res};
use crate::rules::{Fact, Rules, Unfit};
use crate::simp::rounds::Short;
use crate::tc::Tc;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use super::course::{Call, Ended};
use super::fit::Instance;
use super::Means;
use super::proof::{Head, Proof};
use super::seeker::Seeker;
use super::table::{Asked, Table};
}
}
}
}
}
}
