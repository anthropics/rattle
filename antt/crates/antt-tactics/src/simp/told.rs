// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals, notes and the hover. They speak of the attempt that stands.

use super::apply::Why;
use super::call::{A_LOOK, Attempt, Call, may_be_a_loop};
use super::rounds::{Endless, Plan, Refused, Short};
use super::{bounds, not_closed, once};
use crate::added::*;
use crate::fields;
use crate::no::{Class, Fields, Part};
use crate::rules::{Gives, quoted};
use crate::{No, Tc};
use antt_tree::call::Remark;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Cx, DefId, Node, Set, Tm, Val};

/// How many missing arguments are named at most.
const WANTED: usize = 3;

/// What one attempt leaves to be told.
#[derive(Clone, Default)]
pub struct Told {
    /// of the call's own rounds, each equation with each kind of reason once, in the order met
    pub not_applied: Vec<(usize, Why)>,
    /// a look-up waited for the reading under binders
    pub put_off: bool,
    /// equations that a numeral kept out
    pub at_a_numeral: Vec<usize>,
    /// equations that would have been applied at a place which was left alone, and the givens that they would have used
    pub left_alone: Vec<usize>,
    pub left_alone_with: Vec<usize>,
    /// the first of the call's own rounds that was refused at every place
    pub refused: Option<Refused>,
    /// side conditions that would never end, with the equation that wanted them
    pub endless: Vec<(Option<usize>, Endless)>,
}

impl Told {
    pub fn not_applied(&mut self, equation: usize, why: Why) {
        let kind = std::mem::discriminant(&why);
        let met = |it: &(usize, Why)| it.0 == equation && std::mem::discriminant(&it.1) == kind;
        if !self.not_applied.iter().any(met) {
            self.not_applied.push((equation, why));
        }
    }
}

/// What is rewritten: as a finding's `Rewritten`, and in words.
pub(super) fn names_of(a_hypothesis: bool) -> (&'static str, &'static str) {
    match a_hypothesis {
        true => ("TheTypeOfAHypothesis", "the hypothesis's type"),
        false => ("TheGoal", "the goal"),
    }
}

/// What has come of an entry.
#[derive(Clone, Copy, Default)]
struct Use {
    /// it gives an equation by a path or by `↔`
    rewrites: bool,
    /// that, or it is a fact for which `Unit` may be put
    steps: bool,
    a_given: bool,
    a_fact: bool,
    applied: bool,
    /// it has filled an argument or fitted a side condition
    lent: bool,
    /// it would have served at a place that was left alone
    held: bool,
}

impl Use {
    fn served(self) -> bool {
        self.applied || self.lent
    }
}

impl Call {
    fn uses(&self, it: &Attempt) -> Vec<Use> {
        let (mut all, told) = (vec![Use::default(); self.listed.len()], &it.rules.told);
        for (n, equation) in self.lists.equations.iter().enumerate() {
            let of = &mut all[equation.of.entry];
            of.rewrites |= equation.gives != Gives::Proof;
            of.steps = true;
            of.applied |= it.marks.0[n];
            of.held |= told.left_alone.contains(&n);
        }
        for (n, given) in self.lists.givens.iter().enumerate() {
            if let Some(of) = given.entry.map(|k| &mut all[self.roles[k].first]) {
                of.a_given = true;
                of.lent |= it.marks.1[n];
                of.held |= told.left_alone_with.contains(&n);
            }
        }
        for fact in self.lists.facts.iter() {
            all[fact.of.entry].a_fact = true;
            all[fact.of.entry].lent |= fact.fitted.get();
        }
        all
    }

    /// The places in the list from which these equations come, without repeats.
    fn entries_of(&self, equations: &[usize]) -> Vec<usize> {
        once(equations.iter().map(|&n| self.lists.equations[n].of.entry))
    }

    fn written(&self, entries: &[usize]) -> Part {
        Part::List(entries.iter().map(|&k| self.listed[k].written()).collect())
    }

    fn parts(&self, equations: &[usize]) -> Part {
        let entries = self.entries_of(equations).into_iter();
        Part::List(entries.map(|k| self.listed[k].part()).collect())
    }

    fn written_equation(&self, equation: Option<usize>) -> Part {
        let entry = equation.map(|n| self.lists.equations[n].of.entry);
        entry.map_or(Part::Absent, |k| self.listed[k].written())
    }

    /// Notes that are told however the call ends.
    pub(super) fn tells_of_the_rounds(&self, tc: &mut Tc, it: &Attempt) {
        for (whose, how) in &it.rules.told.endless {
            let fields = vec![
                ("entry", self.written_equation(*whose)),
                ("how", how.part(&it.rules)),
            ];
            tc.note(tc.at, "simp-a-side-condition-would-never-end", fields);
        }
        if it.seen.kept_the_calls {
            tc.note(tc.at, "tactic-kept-the-calls", Vec::new());
        }
        if it.came.is_ok() && !it.seen.begun_again_for_eta.is_empty() {
            let entries = self.written(&self.entries_of(&it.seen.begun_again_for_eta));
            let entries = vec![("entries", entries)];
            tc.note(tc.at, "simp-started-again-for-eta", entries);
        }
    }

    /// The entries, but for those that repeat an earlier one.
    fn firsts(&self) -> impl Iterator<Item = usize> {
        (0..self.roles.len()).filter(|&k| self.roles[k].first == k)
    }

    /// The equations that have not served. A set is told as one entry, if none of its members has served.
    fn never_applied(&self, uses: &[Use]) -> Vec<Part> {
        let live = |j: usize| match &self.roles[j] {
            role if role.first != j => uses[role.first].served(),
            role => uses[j].applied || !role.written && (uses[j].lent || role.opens.is_some()),
        };
        let (mut never, mut sets) = (Vec::new(), Vec::new());
        for k in self.firsts().filter(|&k| uses[k].steps) {
            let Some(set) = self.listed[k].by else {
                never.extend((!uses[k].served()).then(|| self.listed[k].written()));
                continue;
            };
            if !sets.contains(&set) {
                sets.push(set);
                let mut members = (0..uses.len()).filter(|&j| self.listed[j].by == Some(set));
                never.extend((!members.any(live)).then(|| quoted(set)));
            }
        }
        never
    }

    /// Notes and the hover of rounds that have rewritten something.
    pub(super) fn tells_what_served(&self, tc: &mut Tc, it: &Attempt) {
        let (uses, told) = (self.uses(it), &it.rules.told);
        let rounds = || {
            let rounds = it.came.as_ref().map_or(0, |it| it.0.len());
            ("rounds", Part::Number(rounds as i128))
        };
        let opens = |k: usize| self.roles[k].opens.is_some();
        let of_no_use = |&k: &usize| {
            let (role, of) = (&self.roles[k], uses[k]);
            let told = (of.a_given || of.a_fact && !opens(k)) && role.shut.is_none();
            told && role.written && !(of.steps || of.served())
        };
        let of_no_use = Vec::from_iter(self.firsts().filter(of_no_use));
        if !of_no_use.is_empty() {
            let entries = vec![("entries", self.written(&of_no_use))];
            tc.note(tc.at, "simp-made-no-use-of", entries);
        }
        let never = self.never_applied(&uses);
        if !never.is_empty() {
            let mut kept_out = self.entries_of(&told.at_a_numeral);
            kept_out.retain(|&k| self.listed[k].by.is_none() && !uses[k].served());
            let whole = names_of(self.subject.is_some()).1;
            let fields = vec![
                rounds(),
                ("whole", Part::Word(whole)),
                ("entries", Part::List(never)),
                ("at_a_numeral", self.written(&kept_out)),
            ];
            tc.note(tc.at, "simp-never-applied", fields);
        }
        if !told.left_alone.is_empty() {
            let entries = self.written(&self.entries_of(&told.left_alone));
            tc.note(tc.at, "simp-left-a-place-alone", vec![("entries", entries)]);
        }
        if !it.rules.cut.is_empty() {
            let row = |(count, whose)| {
                let entry = self.written_equation(whose);
                Part::Row(vec![("entry", entry), ("bound", bounds(tc, count))])
            };
            let cut = once(it.rules.cut.iter().copied()).into_iter().map(row);
            let cut = vec![("cut", Part::List(cut.collect()))];
            tc.note(tc.at, "simp-a-search-was-cut-short", cut);
        }
        tc.hover("simp", |tc| {
            let used = (self.firsts()).filter(|&k| uses[k].served() || uses[k].held || opens(k));
            let used = used.map(|k| Part::Row(self.as_an_entry(tc, k)));
            vec![
                ("used", Part::List(used.collect())),
                rounds(),
                ("of", Part::Number(self.firsts().count() as i128)),
            ]
        });
    }

    /// For the hover. A set's member comes with what its `use` line passes to it.
    fn as_an_entry(&self, tc: &mut Tc, k: usize) -> Fields {
        let mut row = vec![("whole", Part::Text(self.listed[k].whole))];
        if let ([head], Some(_)) = (&self.roles[k].heads[..], self.listed[k].by)
            && !(head.args.is_empty() && head.levels.is_empty())
            && let Some((d, _)) = tc.definition(head)
        {
            let (own, zero) = (tc.own_levels(head), tc.m.level_nat(0));
            let term = tc.def_at(head, d, &vec![zero; own as usize]);
            row.push(("term", Part::Tm(tc.cx, term)));
            row.push(("own", Part::Number(own.into())));
        }
        row
    }

    /// The names that cannot be opened here and have served nothing: the facts first, whose calls were most likely meant.
    fn shut(&self, it: &Attempt) -> impl Iterator<Item = (usize, &No)> {
        let uses = self.uses(it);
        let idle = |&k: &usize| !(uses[k].served() || uses[k].rewrites);
        let mut all = Vec::from_iter(self.firsts().filter(idle));
        all.sort_by_key(|&k| !uses[k].a_fact);
        (all.into_iter()).filter_map(|k| Some((k, &**self.roles[k].shut.as_ref()?)))
    }

    /// The first of these that the list writes, or that one of the types names.
    fn shut_and_named(&self, tc: &mut Tc, it: &Attempt, types: &[Val]) -> Option<&No> {
        let mut named = None;
        let mut is_named = |tc: &mut Tc, k: usize| {
            let all = named.get_or_insert_with(|| definitions_in(tc, types));
            let mut heads = self.roles[k].heads.iter();
            heads.any(|head| tc.definition(head).is_some_and(|it| all.contains(&it.0)))
        };
        let told = |it: &(usize, _)| self.roles[it.0].written || is_named(tc, it.0);
        self.shut(it).find(told).map(|it| it.1)
    }

    /// After a success.
    pub(super) fn tells_what_is_shut(&self, tc: &mut Tc, it: &Attempt) {
        for (_, no) in self.shut(it).filter(|it| self.roles[it.0].written) {
            tc.note(tc.at, "shut-and-idle", refusal(no));
        }
    }

    /// Equations that were never applied, and lacked an argument whose type can be shown.
    fn wanted(&self, tc: &mut Tc, it: &Attempt) -> Vec<Fields> {
        if tc.stands.tried {
            return Vec::new();
        }
        let wants = |(n, why): &(usize, Why)| match *why {
            Why::NotSupplied {
                of_type, differs, ..
            } if !it.marks.0[*n] && differs != Some(true) => {
                let ty = Part::Tm(tc.cx, shown(tc, of_type)?);
                Some(vec![("entry", self.written_equation(Some(*n))), ("ty", ty)])
            }
            _ => None,
        };
        let all = it.rules.told.not_applied.iter();
        all.filter_map(wants).take(WANTED).collect()
    }

    /// Whether means that were wanted and not tried would rewrite what is left.
    fn a_second_call_goes_on(&mut self, tc: &mut Tc, it: &Attempt, left: Val) -> bool {
