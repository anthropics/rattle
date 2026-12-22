

















                    all.push(Part::Form("Hypothesis", vec![("shown", shown)]));
                    all.push(Part::Form("Lemma", vec![entry, ("shown", shown)]));
                    last = *part;
                    let after = ("after", Part::Number((*steps).into()));
                    let entry = ("entry", list.listed[of.entry].part());
                    let it = [("path", path), ("part", Part::says(cx, *part))];
                    let of = &list.facts[n].of;
                    let shown = (fitted.function()).filter(|_| !matches!(of.lemma, Lemma::Con(_)));
                    let shown = Part::Tm(cx, seeker.tc.var(cx, level));
                    let shown = shown.map_or(Part::Absent, |it| Part::Tm(cx, it));
                    Part::Form("BrokeOff", vec![after, ("before", path)])
                    Part::Form("Left", [&it[..], told].concat())
                    told.push(of.entry);
                "at_listed_terms",
                ..Tried::default()
                .iter()
                .map_or(passes.len(), |it| it + 1);
                .position(forward)
                _ => None,
                _ => {}
                alike[k] = self.tc.term_pi(ty).is_some() && self.tc.end_of(ty, depth) == its;
                at,
                break;
                continue;
                Err(steps) => {
                let way = unknowns.then_some(Part::Number(A_WAY.into()));
                Ok((part, told)) => {
                Part::Form("AFactLeftOut", vec![("lemma", lemma.part())]),
                Part::Form("Count", vec![("a_way_takes", way.unwrap_or(Part::Absent))])
                Part::Form(name, fields) if *name == form => Some(fields.first()?.1.clone()),
                Part::List(self.entries(|k| settled[k] == Some(true))),
                passes.len() - usize::from(tried.asked_last && passes.last().is_some_and(grind));
                reads_under_binders,
                Rule::Fact(n) if !told.contains(&list.facts[n].of.entry) => {
                Rule::Hypothesis(level, ..) => {
                }
                }
                }
                }
            && let Some(equation) = self.flag_advice()
            (
            ("by_omega", came_to("Omega")),
            ("by_the_closure", came_to("Closure")),
            ("depth", Part::Number(self.depth.into())),
            ("entered_the_goal", Part::Flag(entered.contains(&true))),
            ("fields_left_unproved", Part::List(labels.collect())),
            ("fits", Part::Number(self.fits.into())),
            ("goal", Part::says(cx, goal)),
            ("has_a_list", Part::Flag(self.has_a_list)),
            ("lists_a_bare_name", Part::Flag(list.kept.iter().any(bare))),
            ("met", self.met().map_or(Part::Absent, Bound::part)),
            ("passes", Part::List(passes)),
            ("shut", shut.unwrap_or(Part::Absent)),
            ),
            );
            *settled[it.entry].get_or_insert(true) &= by_a_term;
            .and_then(|it| list.listed.get(it));
            .left_out
            .map(|it| self.tc.fold(it).tag() == Tag::Pi && self.tc.term_pi(it).is_some());
            .rules
            .search
            _ => false,
            Bound::Count(unknowns) => {
            Bound::Depth => Part::Word("Depth"),
            Bound::Grind => Part::Word("ByGrind"),
            Bound::Later => Part::Word("OfALaterSearch"),
            Ended::Depth => Some(Bound::Depth),
            Ended::EveryWay | Ended::BrokeOff => None,
            Ended::Fits => Some(Bound::Count(unknowns)),
            fitting = self.fitting(goal, &tried, false);
            if !seeker.goes_on() {
            if let Some(k) = entry.filter(|&k| !alike[k]) {
            it => it,
            let at =
            let at = passes
            let by_a_term = it.settled.iter().chain(&it.proposed).any(Option::is_some);
            let came_to = match &left.came {
            let cx = seeker.cx;
            let equation = Part::Clipped(Part::Val(cx, equation).into(), 4_000);
            let forward = |it: &Part| matches!(it, Part::Form("Forward", _));
            let grind = |it: &Part| matches!(it, Part::Form("Grind", _));
            let it = vec![("equation", equation)];
            let its = |it: &Part| match it {
            let path = Part::List(left.path.iter().map(|&it| Part::label(it)).collect());
            let reads_under_binders = true;
            let Some(fitted) = (seeker.fits(&rule, goal)).filter(Instance::ends_in_the_goal) else {
            let tried = Tried {
            match rule {
            no = no.with("@beside", Part::Word("AGuessWasHeldBack"));
            no = no.with("@more", Part::Form("omega-reads-no-flag", it));
            no = no.with("@more", Part::Word("search-looks-up"));
            no = no.with("met", met.part());
            no.class = Class::NothingFound;
            no.fields.iter_mut().find(|it| it.0 == "searched")
            None => (Class::NothingFound, "search-no-proof"),
            Part::Form("Omega", it) => matches!(it[..], [(_, Part::Form("Refused", _))]),
            passes.insert(
            passes.insert(at, Part::Form("ItsParts", vec![("came_to", came_to)]));
            return no;
            return Vec::new();
            searched.push(("end_alike", Part::List(alike.unwrap_or_default())));
            searched.push(("fitting", Part::List(fitting)));
            self.list,
            self.passes.iter().find_map(its).unwrap_or(Part::Absent)
            self.rules.search.may,
            self.rules.search.met,
            self.share(SHARE),
            Some(_) => (Class::BoundMet, "search-no-proof-within-its-bounds"),
            Some(Bound::Count(_)) => Some(Bound::Count(self.kept_unknowns)),
            }
            }
            }
            }
            };
            };
            };
            };
        (grind.or(self.bound)).or(self.cut_short.then_some(Bound::Later))
        (list.facts.iter().zip(fitted)).for_each(|(it, was)| it.fitted.set(was));
        (self.rules.search.met, self.rules.search.may) = (met, may);
        );
        ]
        ];
        all
        all.filter(|it| which(it.0)).map(|it| it.1.part()).collect()
        ended
        few.unwrap_or_default()
        fitting.extend((tried.rewriting_fits).then_some(Part::Word("Rewriting")));
        fitting.extend(built.then_some(Part::Word("TheGoalsConstructor")));
        fitting.extend(congruent.then_some(Part::Word("TheConstructorsCongruence")));
        for (entry, ty) in facts.chain(list.givens.iter().map(|it| (it.entry, it.ty))) {
        for it in list.facts.iter().map(|it| &it.of) {
        for rule in seeker.rules_for(goal) {
        if !self.tc.advises() {
        if !whole || its.0 > 0 || matches!(its.1, None | Some(Ending::RECORD | Ending::UNIVERSE)) {
        if (self.list.facts.iter()).any(|it| it.of.in_brackets.contains(&true)) {
        if let Some((_, Part::Form(_, searched))) =
        if let Some(goal) = tried.written_out.filter(|_| fitting.is_empty()) {
        if let Some(left) = &tried.left {
        if let Some(lemma) = left_out {
        if let Some(met) = met {
        if tried.beside {
        if tried.bound_of_a_guess {
        if tried.passes.iter().any(refused)
        Left { path, came }
        let (class, code) = match met {
        let (cx, list, mut passes) = (self.tc.cx, self.list, tried.passes.clone());
        let (list, depth) = (self.list, self.tc.cx.depth);
        let (marks, cx) = (self.tc.marks(), self.tc.cx);
        let (met, may, list, share) = (
        let (mut seeker, mut all, mut told) = (self.seeker(), Vec::new(), Vec::new());
        let alike = fitting.is_empty().then(|| self.end_alike(goal));
        let all = self.list.listed.iter().enumerate();
        let bare = |it: &crate::rules::Unopened| !matches!(it.lemma, Lemma::Term(_));
        let built = tried.has.records && shapes::constructor(self.tc, cx, head).is_some();
        let came_to = |form| {
        let congruent = tried.has.congruence && self.seeker().congruence(goal).is_some();
        let entered = [goal, last]
        let facts = list.facts.iter().map(|it| (Some(it.of.entry), it.of.whole));
        let few = Some(self.entries(|k| alike[k])).filter(|it| it.len() <= ALIKE);
        let fitted = Vec::from_iter(list.facts.iter().map(|it| it.fitted.get()));
        let found = Part::No(self.refusal(goal, tried));
        let grind = (self.grind_ran_on && !self.grind_refused).then_some(Bound::Grind);
        let head = self.tc.m.force(goal);
        let head = self.tc.m.force(last);
        let its = self.tc.end_of(goal, depth);
        let labels = tried.fields_left.iter().map(|&it| Part::label(it));
        let left_out = self
        let met = tried.met().or(left_out.map(|_| Bound::Later));
        let mut alike = vec![false; list.listed.len()];
        let mut fitting = self.fitting(goal, tried, false);
        let mut last = goal;
        let mut no = No::new(Kind::NoProofFound, class, code, self.tc.at);
        let mut no = self.refusal(goal, tried);
        let mut settled = vec![None; list.listed.len()];
        let no = no.with("searched", Part::Form("@searched", searched));
        let path = Vec::new();
        let refused = |it: &Part| match it {
        let searched = vec![
        let shut = fields::declared_record(self.tc.m, head).and_then(|r| fields::shut(self.tc, r));
        let whole = self.tc.term_pi(goal).is_none();
        match ended {
        match self {
        no
        no.goal_fails = self.asked.goal_fails;
        no.with("@vain", Part::says(cx, last))
        self.as_it_was_tried(tried);
        self.bound = match Bound::of(ended, unknowns).or(self.bound) {
        self.cut_short |= ended == Ended::BrokeOff;
        self.gives(Some(share));
        self.kept_unknowns |= unknowns && ended != Ended::BrokeOff;
        self.notes_of_rewriting(true);
        self.puts(AtHand::Fields);
        self.puts(AtHand::Listed);
        self.rules.rewrites = false;
        self.rules.rounds.second = false;
        self.rules.search.may.unknowns |= unknowns;
        self.tc.doing = Part::Form(code, vec![("found", found)]);
        self.tc.has_refused(&no);
        self.tc.put_back(marks);
        vec![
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
        }
        }
        }
        }
        };
        };
        };
        };
    /// `fits`; whether a search with unknowns has ended by itself
    /// `grind` ran on
    /// `grind` was asked after the parts
    /// a guess was held back
    /// A search has ended so.
    /// a search with unknowns has ended by itself
    /// As a finding's `Met`.
    /// As far as it needs no work that takes long.
    /// of the last search that ended by itself at a bound
    /// something broke off, was cut short or was left out
    /// something was cut short
    /// the bound is told, and the refusal is still of the class "nothing found"
    /// the equations have changed the goal
    /// the fits ran out while a hypothesis that is listed bare counted twice
    /// the goal as the last try has read it
    /// The lemmas that take arguments and end in the goal's relation, if they are few.
    /// the means of the last search that ran to its end
    /// the parts may be searched for
    /// the place of the pass that rewrites, and its end
    /// The refusal, with what fits the goal if advice is sought.
    /// The rules that fit the goal whole, as `Fitting`s of a finding.
    /// the search under binders ran out at the call's own goal, with a rule fitted whole and inside
    /// What a call that breaks off from here on was deciding, and what it had come to.
    /// What the refusal of the whole keeps of a part's.
    came: Result<(Val, Fields), u64>,
    Count(bool),
    Depth,
    fn end_alike(&mut self, goal: Val) -> Vec<Part> {
    fn entries(&self, mut which: impl FnMut(usize) -> bool) -> Vec<Part> {
    fn part(self) -> Part {
    Grind,
    kept_unknowns: bool,
    Later,
    pub asked_last: bool,
    pub at_hand: AtHand,
    pub beside: bool,
    pub bound: Option<Bound>,
    pub bound_of_a_guess: bool,
    pub counted_twice: bool,
    pub cut_short: bool,
    pub fields_left: Vec<Name>,
    pub fn doing(&mut self, code: &'static str, goal: Val, tried: &Tried) {
    pub fn fitting(&mut self, goal: Val, tried: &Tried, unknowns: bool) -> Vec<Part> {
    pub fn met(&self) -> Option<Bound> {
    pub fn new(came: Result<(Val, Fields), u64>) -> Left {
    pub fn notes(&mut self, ended: Ended, unknowns: bool) -> Ended {
    pub fn of(ended: Ended, unknowns: bool) -> Option<Bound> {
    pub fn of_a_part(&self) -> Fields {
    pub fn refusal(&mut self, goal: Val, tried: &Tried) -> Box<No> {
    pub fn refusal_with_advice(&mut self, goal: Val, tried: &Tried) -> Box<No> {
    pub goes_on: bool,
    pub grind_ran_on: bool,
    pub grind_refused: bool,
    pub has: Means,
    pub left: Option<Left>,
    pub passes: Vec<Part>,
    pub path: Vec<Name>,
    pub ran_to_the_end: bool,
    pub reads_under_binders: bool,
    pub records_broke_off: bool,
    pub rewriting_fits: bool,
    pub rewrote: Option<(usize, Ended)>,
    pub second_fit_ran_out: bool,
    pub written_out: Option<Val>,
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
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What was tried, and the refusal that tells it.
/// How many lemmas that end as the goal does are named.
/// The first part that has no proof, by the fields that lead to it: its type and what is told of it; or the steps that were spent before it.
/// What the means at a goal have come to.
/// Why not every way was tried.
const ALIKE: usize = 3;
impl Bound {
impl Call<'_, '_, '_> {
impl Left {
impl Tried {
pub(super) enum Bound {
pub(super) struct Left {
pub(super) struct Tried {
use antt_tree::finding::Kind;
use antt_values::{Name, Tag, Val};
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::no::{Class, Fields, No, Part};
use super::course::{AtHand, Call, Ended, SHARE};
use super::fit::{A_WAY, Instance, Rule};
use super::seeker::Ending;
use super::{Means, shapes};
}
}
}
}
}
}
}
