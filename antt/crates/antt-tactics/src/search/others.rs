





















                    "Grind",
                    ..may
                    .1;
                    .for_each(|(it, &took)| it.fitted.update(|it| it || took));
                    .open_some(ty, &[], if beside { 0 } else { usize::MAX })
                    .tc
                    continue;
                    Err(Ended::EveryWay) if ended.is_some() => {}
                    Err(it) => ended = Some((it, may.unknowns)),
                    Ok(proof) => return Ok(Ok(self.absurd(goal, level, (proof, empty)))),
                    return Ok(Err(ended));
                    strict: true,
                    vec![("refusal", Part::No(no)), checked],
                "AnEmptyType",
                && !all.contains(&end)
                && (args.len(), it.levels, it.cons.len(), it.sorts.len()) == (0, 0, 0, 1)
                && let it = seeker.tc.m.data(d)
                && let View::Data(d, _, _, args) = seeker.tc.m.view(end)
                (constants.iter().zip(names))
                ));
                all.push(end);
                break;
                if may.unknowns && ended.is_some() && !self.rules.search.met.passed_over {
                if self.rules.gave_up {
                let (terms, names) = took.split_at(self.list.givens.len());
                let checked = ("checked", Part::Flag(no.goal_fails));
                let cut_short = ("cut_short", Part::Flag(cut_short));
                let end = seeker
                let strict = Means {
                let uses = (0..terms.len()).filter(|&k| terms[k]).collect();
                match self.searches(empty, self.depth, strict)? {
                None => end(&mut seeker),
                None => self.tc.m.quote_at(cx, it.val, it.ty),
                Part::Form("DoesNotJoinTheSides", vec![cut_short])
                Part::Form("GivenUp", vec![("after", Part::Number(after.into()))])
                Part::Form("Refused", vec![("refusal", Part::No(no))])
                Part::Word("RanToTheCeiling")
                passes.push(Part::Form(
                return Ok(Some(self.found(term, Vec::new(), "Omega")));
                return Some(self.found(term, uses, "Closure"));
                self.asked.broken_off += 1;
                self.asked.cut = true;
                self.asked.cut = true;
                self.asked.cut |= cut_short;
                self.asked.cut |= no.class == Class::BoundMet;
                self.asked.cut |= no.class == Class::BoundMet;
                self.asked.goal_fails |= no.goal_fails;
                self.asked.refused = true;
                self.asked.spent[0] += self.tc.steps().saturating_sub(from);
                Some(it) => self.tc.lemma_term(&it.lemma, cx.depth, &[]),
                Some(k) => seeker.looks_at(k, end),
                Some(seeker.tc.m.force(end))
                vec![("ended", ended.part(steps))],
                }
                }
                }
                };
            && !(self.tc.read_by_others() || self.tc.stands.named || self.tc.stands.unfoldable)
            && !self.tc.read_by_others()
            && grind::asks_for_no_value(self.tc, (self.tc.cx, goal), &self.list.arith)
            && grind::is_plainly_a_proposition(self.tc, (self.tc.cx, goal), &self.list.arith)
            (FOR_A_FIT * u64::from(self.fits)).min(grind::STEPS),
            (it.lemma.clone(), brackets, it.ty, it.levels.len(), text)
            ));
            ..plain
            // (its own text keeps the sharing and the `let`s of the entry)
            // (what stands beside the list is no rule)
            0 => 2 * omega::SHARE,
            all.push((self.tc.m.eval_in(self.tc.cx.env, term), it.of.whole));
            cc::Closed::Apart { cut_short } => {
            cc::Closed::IllTyped => Part::Word("NoProofIsWellTyped"),
            cc::Closed::NothingToGoBy => Part::Word("NothingToGoBy"),
            cc::Closed::Proof(term, took) => {
            for &may in tries {
            grind::Closed::NotRead => {}
            grind::Closed::Proof(term) => return Ok(Some(self.found(term, Vec::new(), "Grind"))),
            grind::Closed::RanOn => self.asked.grind_ran_on = true,
            grind::Closed::Refused(no) => {
            if !seeker.goes_on() {
            if let Some(end) = end
            in_brackets: it.of.in_brackets.to_vec(),
            k => omega::SHARE.checked_shr(3 + k).unwrap_or(0),
            let beside = given.is_some_and(|k| k >= seeker.listed());
            let brackets = it.in_brackets.clone();
            let end = match given {
            let end = |seeker: &mut super::seeker::Seeker| {
            let is_it = |it: &&crate::rules::Unopened| matches!(it.taken, Taken::Fact { given, .. } if given == Some(k));
            let kit = (&list.arith[..], fits);
            let lemmas = &mut |tc: &mut Tc| Self::lemmas(list, tc);
            let term = match self.list.kept.iter().find(is_it) {
            let term = term_of(self.tc, &it);
            let text = (!it.back).then(|| self.list.listed[it.entry].whole);
            levels: it.of.levels.to_vec(),
            listed.push((term, it.ty));
            None => {
            omega::closes(tc, (tc.cx, goal), kit, &listed, lemmas, spent)
            passes.push(Part::Form(
            return Ok(Err(None));
            return Ok(None);
            return Ok(None);
            self.depth.min(grind::GENERATIONS.into()) as u8,
            self.rules.search.met.passed_over = false;
            self.share(1_000),
            Some(omega::Closed::GaveUp(after)) => {
            Some(omega::Closed::NotRead) => Part::Word("GoalIsNotRead"),
            Some(omega::Closed::Proof(term)) => {
            Some(omega::Closed::Refused(no)) => {
            term: term_of(tc, it),
            ty: it.of.whole,
            unknowns: true,
            unreachable!("an empty type")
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
            };
            };
            };
        !self.list.arith.is_empty() && self.fits > 0
        &mut self,
        &mut self,
        (!self.list.arith.is_empty()).then_some(())?;
        (self.hands(val, made), "AnEmptyType")
        (self.hands(val, Making::Applied(head, Vec::new(), uses)), by)
        (self.list.facts.iter()).filter(move |it| is_a_constant(it) && !is_a_term(it.of.entry))
        );
        all
        all
        all.dedup_by(|a, b| a.of.entry == b.of.entry && a.of.lemma == b.of.lemma);
        all.into_iter().map(function).collect()
        for (given, ty) in types {
        for (k, it) in self.list.givens.iter().enumerate() {
        for empty in self.empty_types() {
        for it in Vec::from_iter(self.constants().cloned()) {
        goal: Val,
        goal: Val,
        if !self.may_ask_grind() {
        if let Err(Some((ended, _))) = came {
        if self.list.arith.is_empty() {
        let (cx, lists) = (self.tc.cx, (&self.list.arith[..], &entries[..]));
        let (cx, mut listed) = (self.tc.cx, Vec::new());
        let (cx, tc) = (self.tc.cx, &mut *self.tc);
        let (levels, family, blank) = (tc.m.levels(&[level]), tc.m.shift(goal, 1), tc.m.name("_"));
        let (list, listed, from) = (self.list, self.statements(), self.tc.steps());
        let (listed, lemmas) = (self.statements(), Self::lemmas(self.list, self.tc));
        let (steps, fits, spent) = (self.share(steps), self.fits.into(), &mut self.asked.spent);
        let (steps, plain) = (self.share(FOR_AN_EMPTY_TYPE), Means::default());
        let bounds = (
        let broke_off = self.rules.gave_up.then_some((Ended::BrokeOff, false));
        let came = self.looks_for_an_empty_type(goal, steps, &[plain, unknowns])?;
        let came = self.tc.a_later_step(steps, |tc| {
        let came_to = match came.transpose()? {
        let came_to = match cc::closes(self.tc, (cx, goal), &listed) {
        let constants = Vec::from_iter(self.constants().cloned());
        let cx = self.tc.cx;
        let cx = self.tc.cx;
        let elim = tc.m.elim_node(d, sort, levels);
        let entries = Vec::from_iter(self.list.kept.iter().map(entry));
        let entry = |it: &crate::rules::Unopened| {
        let function = tc.m.eval_in(cx.env, term);
        let function = |it: &Fact| Function {
        let goal = tc.m.quote(cx, goal);
        let head = (Head::Function(term, None), cx.depth);
        let head = (Head::Function(term, None), cx.depth);
        let held_back = [&self.asked.more, &self.asked.last];
        let is_a_term = |entry| (self.list.givens.iter()).any(|it| it.entry == Some(entry));
        let made = Making::Applied(head, vec![it], Vec::new());
        let motive = tc.m.out().lam(blank, Binder::Term, family);
        let mut all = Vec::from_iter(list.facts.iter().filter(|it| !is_a_constant(it)));
        let mut all = Vec::from_iter(self.list.givens.iter().map(|it| (it.val, it.ty)));
        let mut all = Vec::new();
        let mut ended = None;
        let mut seeker = self.seeker();
        let mut types = Vec::from_iter(seeker.hypotheses.iter().map(|it| (None, it.ty)));
        let Sort::Kan(level) = self.tc.m.sort_of(cx.depth, goal) else {
        let steps = match self.asked.broken_off {
        let term = tc.app(elim, &[motive]);
        let unknowns = Means {
        let val = self.tc.m.later_in(cx.env, term);
        let val = tc.m.app(function, it.0.val);
        let View::Data(d, sort, ..) = tc.m.view(it.1) else {
        listed.extend((constants.iter()).map(|it| (term_of(self.tc, it), it.of.whole)));
        match grind::closes(self.tc, (cx, goal), lists, held_back, bounds)? {
        None
        Ok(came)
        Ok(Err(ended.or(broke_off)))
        Ok(None)
        Ok(None)
        omega::flag_advice(self.tc, self.tc.cx, &self.list.arith, &listed, lemmas)
        passes.push(pass("Closure", came_to));
        passes.push(pass("Omega", came_to));
        passes: &mut Vec<Part>,
        self.gives(Some(steps));
        self.may_ask_grind()
        self.may_ask_grind()
        steps: u64,
        tries: &[Means],
        types.extend((seeker.rules.has.givens.iter().enumerate()).map(|(k, it)| (Some(k), it.ty)));
        types.extend(seeker.rules.has.facts.iter().map(|it| (None, it.proves)));
        }
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Res<Result<Found, Option<(Ended, bool)>>> {
    ) -> Res<Result<Found, Option<(Ended, bool)>>> {
    /// `grind` has checked values at which the goal fails
    /// `tries`: the means with which each type is sought, in turn.
    /// A proof that another tactic has written.
    /// as `omega::closes` keeps them, for one attempt; a question that was broken off counts in the first
    /// For a refusal's `@more`: an equation that `omega` does not read, and that no rule among the lemmas takes.
    /// how often `omega` was broken off
    /// it has refused
    /// its later readings, and its last course
    /// one of them has left something out
    /// Pushes its pass, if it is asked and finds no proof.
    /// The empty types in which what is at hand ends, each once.
    /// The goal from a proof of an empty type, on so many steps. Else how the look ended, if it was made.
    /// The listed constants that are no listed terms.
    /// The listed lemmas, each once and whole.
    /// The listed statements, for `omega`.
    /// Whether `grind` is asked at the call's own goal right after the search with the fields.
    /// Whether it is asked before the parts of the goal.
    /// With the fields and the made facts that are at hand. `Err`: how it ended, and whether that search had unknowns.
    broken_off: u32,
    fn absurd(&mut self, goal: Val, level: antt_values::Level, it: (Proof, Val)) -> Found {
    fn constants(&self) -> impl Iterator<Item = &Fact> {
    fn empty_types(&mut self) -> Vec<Val> {
    fn found(&mut self, term: Tm, uses: Vec<usize>, by: &'static str) -> Found {
    fn lemmas(list: &super::List, tc: &mut Tc) -> Vec<Function> {
    fn may_ask_grind(&self) -> bool {
    fn statements(&mut self) -> Vec<(Val, Val)> {
    it.of.args.is_empty() && it.of.levels.is_empty()
    let own = Vec::from_iter(it.of.levels.iter().map(|&p| tc.m.level_param(p)));
    Part::Form(form, vec![("came_to", came_to)])
    pub cut: bool,
    pub fn asks_grind(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
    pub fn asks_omega(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
    pub fn asks_the_closure(&mut self, goal: Val, passes: &mut Vec<Part>) -> Option<Found> {
    pub fn by_an_empty_type(
    pub fn flag_advice(&mut self) -> Option<Val> {
    pub fn grind_before_parts(&mut self, goal: Val) -> bool {
    pub fn grind_is_early(&mut self, goal: Val) -> bool {
    pub fn looks_for_an_empty_type(
    pub goal_fails: bool,
    pub grind_ran_on: bool,
    pub last: HeldBack,
    pub more: HeldBack,
    pub refused: bool,
    pub spent: [u64; 2],
    tc.lemma_term(&it.of.lemma, tc.cx.depth, &own)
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
//! The other tactics that `search` asks, and the look for an empty type.
/// The steps of `grind` for each of `fits`.
/// The steps of the look for an empty type.
/// What the other tactics have come to in a call.
const FOR_A_FIT: u64 = 2_000;
const FOR_AN_EMPTY_TYPE: u64 = 1_000_000;
fn is_a_constant(it: &Fact) -> bool {
fn pass(form: &'static str, came_to: Part) -> Part {
fn term_of(tc: &mut Tc, it: &Fact) -> Tm {
impl Call<'_, '_, '_> {
pub(super) struct Asked {
use antt_values::{Binder, Sort, Tm, Val, View};
use crate::list::Function;
use crate::matcher::HeldBack;
use crate::no::{Class, Part, Res};
use crate::rules::{Fact, Taken};
use crate::tc::Tc;
use crate::{cc, grind, omega};
use super::course::{Call, Ended, Found};
use super::Means;
use super::proof::{Head, Making, Proof};
}
}
}
}
}
