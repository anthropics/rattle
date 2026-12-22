




































                    ("a_field_has_it", field.unwrap_or(Part::Absent)),
                    ("at_a_numeral", Part::Flag(at_a_numeral)),
                    ("cut_short_by", cut),
                    ("of_type", ty.map_or(Part::Absent, |it| Part::Tm(tc.cx, it))),
                    ..self.plan()
                    .with("by", self.parts(&refused.by))
                    .with("could_apply", self.parts(&by))
                    .with("gives", Part::Word(gives))
                    .with("how", how.part(&it.rules))
                    .with("rewrites", rewrites.clone())
                    false => "ALineOfTypes",
                    found.push(d);
                    parts,
                    todo.extend(tc.m.body_text(d, tc.cx.held()));
                    true => "AFunction",
                ("at_a_numeral", self.written(&kept_out)),
                ("besides", besides),
                ("entries", Part::List(never)),
                ("entry", self.written_equation(*whose)),
                ("how", how.part(&it.rules)),
                ("looked", looked),
                ("not_applied", self.not_applied(tc, it)),
                ("of", Part::Number(self.firsts().count() as i128)),
                ("used", Part::List(used.collect())),
                ("whole", Part::Word(whole)),
                ];
                _ => {}
                _ if seen.insert(t) => todo.extend(tc.m.terms.children(t)),
                again.is_ok_and(|it| it.came.is_ok_and(|it| !it.0.is_empty()))
                by_the_kernel(tc, "simp-applies-only-where-the-kernel-refuses", refused)
                by_the_kernel(tc, "simp-kernel-refuses-a-round", refused)
                continue;
                let again = self.attempt(tc, left, &plan, false);
                let at_a_numeral = it.rules.told.at_a_numeral.contains(&n);
                let by = (of.settled_by.iter()).filter_map(|&g| self.lists.givens[g].entry);
                let by = [&told.left_alone[..], &refused.by].concat();
                let by = self.written(&once(by.filter(|&k| k != of.entry)));
                let code = "simp-goes-on-for-ever";
                let cut = it.rules.cut.iter().filter(|it| it.1 == Some(n));
                let cut = once(cut.map(|it| it.0)).into_iter();
                let cut = Part::List(cut.map(|count| bounds(tc, count)).collect());
                let entry = self.written_equation(whose);
                let field = field.and_then(|ty| a_field_of_type(tc, ty));
                let field = ty.filter(|_| a_premise);
                let fields = vec![
                let gives = match refused.a_function {
                let mut members = (0..uses.len()).filter(|&j| self.listed[j].by == Some(set));
                let of = &self.lists.equations[n].of;
                let plan = Plan {
                let ty = Part::Tm(tc.cx, shown(tc, of_type)?);
                let ty = shown(tc, of_type);
                never.extend((!members.any(live)).then(|| quoted(set)));
                never.extend((!uses[k].served()).then(|| self.listed[k].written()));
                no.class = Class::NothingFound;
                No::new(Kind::RewriteUndetermined, Class::EntryUnusable, code, tc.at)
                Node::Def(d, _) if !found.contains(&d) => {
                of.a_given = true;
                of.held |= told.left_alone_with.contains(&n);
                of.lent |= it.marks.1[n];
                of_type, a_premise, ..
                of_type, differs, ..
                Part::Row(vec![("entry", entry), ("bound", bounds(tc, count))])
                return Part::Form("ArgumentNotSupplied", fields);
                return Part::Form("IllTypedAsSettled", vec![("by", by)]);
                rounds(),
                rounds(),
                sets.push(set);
                Some(vec![("entry", self.written_equation(Some(*n))), ("ty", ty)])
                tc.tells_of_an_open_entry(tc.at, self.listed[k].whole, given.ty);
                }
                };
                };
            && !(head.args.is_empty() && head.levels.is_empty())
            && let Some((d, _)) = tc.definition(head)
            (!self.may_try_last(tc) || may_be_a_loop(tc, whole)) && tc.refl(tc.cx, whole).is_some()
            ("field", Part::Tm(cx, all.projected(tc, field, root))),
            ("of_iff", Part::Word(self.of_iff())),
            ("rewrites", rewrites),
            ("rounds", Part::Number(rounds as i128))
            ("whole", Part::says(tc.cx, whole)),
            ("written", Part::Form("@field", written)),
            (false, _) => "NoEquation",
            (no.fields).extend(marks.filter(|it| it.0 == "@abstract").cloned());
            (None, false) => found_nothing(tc, "simp-no-instance"),
            (None, true) => found_nothing(tc, "simp-no-equation-applies"),
            (Some(refused), _) => {
            (tc.later).push((Remark::Advice, (at, "besides", refusal(no))));
            (true, false) => "EveryEquation",
            (true, true) => "SomeEquations",
            // (the name that cannot be opened is the likely cause)
            ]
            ];
            ];
            ];
            _ => None,
            all[fact.of.entry].a_fact = true;
            all[fact.of.entry].lent |= fact.fitted.get();
            false => Part::Absent,
            heads.any(|head| tc.definition(head).is_some_and(|it| all.contains(&it.0)))
            if !sets.contains(&set) {
            if !tc.refused_a_line {
            if let Some(k) = given.entry.filter(|&k| self.roles[k].heads.is_empty()) {
            if let Some(of) = given.entry.map(|k| &mut all[self.roles[k].first]) {
            kept_out.retain(|&k| self.listed[k].by.is_none() && !uses[k].served());
            let (own, zero) = (tc.own_levels(head), tc.m.level_nat(0));
            let (role, of) = (&self.roles[k], uses[k]);
            let advice = (at, "at-the-recursive-call", Vec::new());
            let again = (at, "simp-a-second-call", vec![("rest", Part::Text(rest))]);
            let all = named.get_or_insert_with(|| definitions_in(tc, types));
            let besides = shut.map_or(Part::Absent, |it| Part::No(it.clone().into()));
            let cut = once(it.rules.cut.iter().copied()).into_iter().map(row);
            let cut = vec![("cut", Part::List(cut.collect()))];
            let entries = self.written(&self.entries_of(&it.seen.begun_again_for_eta));
            let entries = self.written(&self.entries_of(&told.left_alone));
            let entries = vec![("entries", entries)];
            let entries = vec![("entries", self.written(&of_no_use))];
            let fields = vec![
            let fields = vec![
            let first = self.shut(it).next();
            let marks = first.iter().flat_map(|it| &it.1.fields);
            let mut heads = self.roles[k].heads.iter();
            let mut kept_out = self.entries_of(&told.at_a_numeral);
            let mut no = Box::new(shut.clone()).with("@more", beside_a_name);
            let mut rewrites = |parts| {
            let none = vec![
            let of = &mut all[equation.of.entry];
            let rounds = it.came.as_ref().map_or(0, |it| it.0.len());
            let row = |(count, whose)| {
            let Some(set) = self.listed[k].by else {
            let term = tc.def_at(head, d, &vec![zero; own as usize]);
            let told = (of.a_given || of.a_fact && !opens(k)) && role.shut.is_none();
            let used = (self.firsts()).filter(|&k| uses[k].served() || uses[k].held || opens(k));
            let used = used.map(|k| Part::Row(self.as_an_entry(tc, k)));
            let wanted = (at, "simp-an-argument-was-wanted", fields);
            let whole = names_of(self.subject.is_some()).1;
            let why = self.why(tc, it, *n, why);
            match tc.m.node(t) {
            no = no.with("looked", looked).with("@more", besides(shut));
            no = no.with("none", Part::Row(none));
            no.says_little = Some(3);
            of.applied |= it.marks.0[n];
            of.held |= told.left_alone.contains(&n);
            of.rewrites |= equation.gives != Gives::Proof;
            of.steps = true;
            Part::Row(vec![("entry", it.rules.entry(*n)), ("why", why)])
            return false;
            return no.with("@more", besides(shut.filter(|_| !lacked)));
            return no;
            return no;
            return Vec::new();
            return;
            rewrites(false) || wanted.parts && rewrites(true)
            role => uses[j].applied || !role.written && (uses[j].lent || role.opens.is_some()),
            role if role.first != j => uses[role.first].served(),
            row.push(("own", Part::Number(own.into())));
            row.push(("term", Part::Tm(tc.cx, term)));
            self.not_applied.push((equation, why));
            Short::Endless(how) => {
            Short::Refused(refused) => {
            Short::Rounds => unreachable!("the call's rounds are not counted"),
            tc.later.push((Remark::Advice, advice));
            tc.later.push((Remark::Later, again));
            tc.later.push((Remark::Later, wanted));
            tc.m.tick();
            tc.note(tc.at, "refl-proves-the-goal", Vec::new());
            tc.note(tc.at, "shut-and-idle", refusal(no));
            tc.note(tc.at, "simp-a-search-was-cut-short", cut);
            tc.note(tc.at, "simp-a-side-condition-would-never-end", fields);
            tc.note(tc.at, "simp-an-argument-was-wanted", fields);
            tc.note(tc.at, "simp-left-a-place-alone", vec![("entries", entries)]);
            tc.note(tc.at, "simp-made-no-use-of", entries);
            tc.note(tc.at, "simp-never-applied", fields);
            tc.note(tc.at, "simp-started-again-for-eta", entries);
            tc.note(tc.at, "tactic-kept-the-calls", Vec::new());
            told && role.written && !(of.steps || of.served())
            true => Part::Word("looked-up"),
            vec![
            Why::AsWritten => "WouldLeaveItAsWritten",
            Why::CongruenceDoesNotTake => "CongruenceDoesNotTakeTheResult",
            Why::CongruenceNotShown => "ArgumentOfACongruenceNotShown",
            Why::IllTypedAsSettled => {
            Why::LevelNotShown => "LevelNotShown",
            Why::NotOfItsType => "ArgumentNotOfItsType",
            Why::NotSmaller => "WouldNotMakeItSmaller",
            Why::NotSupplied {
            Why::NotSupplied {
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
            } => {
            } if !it.marks.0[*n] && differs != Some(true) => {
            };
            };
            };
        (0..self.roles.len()).filter(|&k| self.roles[k].first == k)
        (all.into_iter()).filter_map(|k| Some((k, &**self.roles[k].shut.as_ref()?)))
        .with("line", refused.kernel.clone())
        .with("refusal", refused.kernel.clone())
        // (a line that this look has refused is none of the call's)
        ]))
        ]);
        all
        all.filter_map(wants).take(WANTED).collect()
        all.sort_by_key(|&k| !uses[k].a_fact);
        entry.map_or(Part::Absent, |k| self.listed[k].written())
        false => ("TheGoal", "the goal"),
        for (_, no) in self.shut(it).filter(|it| self.roles[it.0].written) {
        for (n, equation) in self.lists.equations.iter().enumerate() {
        for (n, given) in self.lists.givens.iter().enumerate() {
        for (whose, how) in &it.rules.told.endless {
        for fact in self.lists.facts.iter() {
        for fields in self.wanted(tc, it) {
        for fields in self.wanted(tc, it) {
        for given in &self.lists.givens {
        for k in self.firsts().filter(|&k| uses[k].steps) {
        found
        goes_on
        if !it.rules.cut.is_empty() {
        if !never.is_empty() {
        if !of_no_use.is_empty() {
        if !self.not_applied.iter().any(met) {
        if !tc.advises() {
        if !told.left_alone.is_empty() {
        if !untried || tc.stands.tried || tc.refused_a_line {
        if fired.wanted.get() && !fired.on {
        if it.came.is_ok() && !it.seen.begun_again_for_eta.is_empty() {
        if it.seen.kept_the_calls {
        if lacked || passed || shut.is_none() {
        if let ([head], Some(_)) = (&self.roles[k].heads[..], self.listed[k].by)
        if let Some((_, shut)) = written.filter(|_| !lacked) {
        if let Some(no) = self.shut_and_named(tc, it, &[self.whole, left]) {
        if passed {
        if self.a_second_call_goes_on(tc, it, left) {
        if self.subject.is_none() && tc.for_a_note(A_LOOK, holds) == Some(true) {
        if tc.stands.tried {
        if tc.stands.tried {
        if told.refused.is_some() {
        let (mut all, told) = (vec![Use::default(); self.listed.len()], &it.rules.told);
        let (mut found, mut seen) = (Vec::new(), Set::default());
        let (mut never, mut sets) = (Vec::new(), Vec::new());
        let (told, whole) = (&it.rules.told, self.whole);
        let (uses, told) = (self.uses(it), &it.rules.told);
        let (wanted, on) = (it.seen.wanted, it.rules.rounds.on);
        let [beside_a_name, alone] = [true, false].map(looked_up);
        let all = fields::of_any_universe(tc, cx.depth, &roots);
        let all = it.rules.told.not_applied.iter();
        let at = tc.at;
        let brackets = (self.lists.equations.iter()).any(|it| it.of.in_brackets.contains(&true));
        let entries = self.entries_of(equations).into_iter();
        let entry = equation.map(|n| self.lists.equations[n].of.entry);
        let field = all.fields.iter().find(has)?;
        let fired = &it.rules.at_what_fired;
        let goes_on = tc.for_a_note(A_LOOK, goes_on) == Some(true);
        let goes_on = |tc: &mut Tc| {
        let has = |gives| self.lists.equations.iter().any(|it| it.gives == gives);
        let has = |it: &&fields::Field| tc.m.conv_ty(cx.depth as usize, ty, it.ty);
        let holds = |tc: &mut Tc| {
        let idle = |&k: &usize| !(uses[k].served() || uses[k].rewrites);
        let kind = std::mem::discriminant(&why);
        let lacked = told.not_applied.iter().any(wants);
        let live = |j: usize| match &self.roles[j] {
        let looked = Part::Row(vec![
        let looked_up = |shut: bool| match brackets && !tc.refused_a_line && (passed || !shut) {
        let met = |it: &(usize, Why)| it.0 == equation && std::mem::discriminant(&it.1) == kind;
        let mut all = Vec::from_iter(self.firsts().filter(idle));
        let mut is_named = |tc: &mut Tc, k: usize| {
        let mut named = None;
        let mut no = no.with("@more", alone);
        let mut row = vec![("whole", Part::Text(self.listed[k].whole))];
        let mut todo = Vec::from_iter(types.iter().map(|&ty| tc.m.quote(tc.cx, ty)));
        let never = self.never_applied(&uses);
        let no = match (&told.refused, passed) {
        let no = not_closed(tc, "simp", left);
        let of_no_use = Vec::from_iter(self.firsts().filter(of_no_use));
        let of_no_use = |&k: &usize| {
        let Ok((_, left)) = it.came else { return };
        let opens = |k: usize| self.roles[k].opens.is_some();
        let passed = !told.not_applied.is_empty();
        let path = all.path(field).into_iter().map(Part::Name).collect();
        let rewrites = Part::Word(names_of(self.subject.is_some()).0);
        let root = tc.var(cx, levels[field.root]);
        let rounds = || {
        let row = |(n, why): &(usize, Why)| {
        let shut = self.shut_and_named(tc, it, &[self.whole, left]);
        let shut = self.shut_and_named(tc, it, &[whole]);
        let told = |it: &(usize, _)| self.roles[it.0].written || is_named(tc, it.0);
        let ty = tc.m.eval_in(cx.env, ty);
        let untried = wanted.cases && !on.cases || wanted.computed && !on.computed || wanted.parts;
        let uses = self.uses(it);
        let wants = |(n, why): &(usize, Why)| match *why {
        let wants = |it: &(usize, Why)| matches!(it.1, Why::NotSupplied { .. });
        let written = self.shut(it).find(|it| self.roles[it.0].written);
        let written = vec![("of", Part::Tm(cx, root)), ("path", Part::List(path))];
        match (has(Gives::Iff), has(Gives::Path)) {
        match short {
        never
        no.with("@more", besides(shut))
        no.with("@vain", Part::Val(tc.cx, whole))
        once(equations.iter().map(|&n| self.lists.equations[n].of.entry))
        Part::List(entries.iter().map(|&k| self.listed[k].written()).collect())
        Part::List(entries.map(|k| self.listed[k].part()).collect())
        Part::List(it.rules.told.not_applied.iter().map(row).collect())
        Part::Word(match *why {
        return None;
        row
        self.applied || self.lent
        self.shut(it).find(told).map(|it| it.1)
        Some(Part::Row(vec![
        tc.has_refused(&no);
        tc.has_refused(&no);
        tc.hover("simp", |tc| {
        tc.refused_a_line = false;
        true => ("TheTypeOfAHypothesis", "the hypothesis's type"),
        while let Some(t) = todo.pop() {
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
        } else {
        })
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
    (!faced || tc.sort(tc.cx, it).is_ok()).then_some(it)
    // (it may be a type under a face alone)
    /// a look-up waited for the reading under binders
    /// After a success.
    /// As a finding's `WhyNot`.
    /// equations that a numeral kept out
    /// Equations that were never applied, and lacked an argument whose type can be shown.
    /// equations that would have been applied at a place which was left alone, and the givens that they would have used
    /// For the hover. A set's member comes with what its `use` line passes to it.
    /// How many of the equations end in `↔`.
    /// it gives an equation by a path or by `↔`
    /// it has filled an argument or fitted a side condition
    /// it would have served at a place that was left alone
    /// Notes and the hover of rounds that have rewritten something.
    /// Notes that are told however the call ends.
    /// of the call's own rounds, each equation with each kind of reason once, in the order met
    /// side conditions that would never end, with the equation that wanted them
    /// that, or it is a fact for which `Unit` may be put
    /// The entries, but for those that repeat an earlier one.
    /// The equations that have not served. A set is told as one entry, if none of its members has served.
    /// the first of the call's own rounds that was refused at every place
    /// The first of these that the list writes, or that one of the types names.
    /// The names that cannot be opened here and have served nothing: the facts first, whose calls were most likely meant.
    /// The places in the list from which these equations come, without repeats.
    /// The refusal of a bare call that has rewritten something and is not closed.
    /// The refusal of rounds that came to no rest.
    /// What is told if the last term is refused.
    /// Whether means that were wanted and not tried would rewrite what is left.
    a_fact: bool,
    a_given: bool,
    applied: bool,
    fn a_second_call_goes_on(&mut self, tc: &mut Tc, it: &Attempt, left: Val) -> bool {
    fn as_an_entry(&self, tc: &mut Tc, k: usize) -> Fields {
    fn entries_of(&self, equations: &[usize]) -> Vec<usize> {
    fn firsts(&self) -> impl Iterator<Item = usize> {
    fn never_applied(&self, uses: &[Use]) -> Vec<Part> {
    fn not_applied(&self, tc: &mut Tc, it: &Attempt) -> Part {
    fn of_iff(&self) -> &'static str {
    fn parts(&self, equations: &[usize]) -> Part {
    fn served(self) -> bool {
    fn shut(&self, it: &Attempt) -> impl Iterator<Item = (usize, &No)> {
    fn shut_and_named(&self, tc: &mut Tc, it: &Attempt, types: &[Val]) -> Option<&No> {
    fn uses(&self, it: &Attempt) -> Vec<Use> {
    fn wanted(&self, tc: &mut Tc, it: &Attempt) -> Vec<Fields> {
    fn why(&self, tc: &mut Tc, it: &Attempt, n: usize, why: &Why) -> Part {
    fn written(&self, entries: &[usize]) -> Part {
    fn written_equation(&self, equation: Option<usize>) -> Part {
    held: bool,
    if tc.may_be_passed_over() {
    lent: bool,
    let class = Class::KernelRefusedWhatWasBuilt;
    let cx = tc.cx;
    let faced = tc.m.outer(cx, tc.cx.depth).env != tc.cx.env;
    let it = tc.m.strengthen(antt_values::At { tm, cx }, tc.cx.depth)?;
    let levels = Vec::from_iter(tc.reach.iter().rev().copied());
    let look = |tc: &mut Tc| {
    let look = |tc: &mut Tc| {
    let root = |&l: &u32| (tc.m.value_at(cx, l), tc.m.type_at(cx, l));
    let roots = Vec::from_iter(levels.iter().map(root));
    let tm = tc.reading(cx, ty)?;
    match a_hypothesis {
    No::new(Kind::RewriteMotiveIllTyped, class, code, tc.at)
    No::new(Kind::RewriteNoOccurrence, Class::NothingFound, code, tc.at)
    pub at_a_numeral: Vec<usize>,
    pub endless: Vec<(Option<usize>, Endless)>,
    pub fn not_applied(&mut self, equation: usize, why: Why) {
    pub left_alone: Vec<usize>,
    pub left_alone_with: Vec<usize>,
    pub not_applied: Vec<(usize, Why)>,
    pub put_off: bool,
    pub refused: Option<Refused>,
    pub(super) fn cut_short(&self, tc: &Tc, it: &Attempt, short: &Short) -> Box<No> {
    pub(super) fn left_open(&self, tc: &mut Tc, it: &Attempt, left: Val) -> Box<No> {
    pub(super) fn nothing_was_rewritten(&self, tc: &mut Tc, it: &Attempt) -> Box<No> {
    pub(super) fn tells_later(&mut self, tc: &mut Tc, it: &Attempt, rest: TmId) {
    pub(super) fn tells_of_the_rounds(&self, tc: &mut Tc, it: &Attempt) {
    pub(super) fn tells_what_is_shut(&self, tc: &mut Tc, it: &Attempt) {
    pub(super) fn tells_what_served(&self, tc: &mut Tc, it: &Attempt) {
    rewrites: bool,
    shut.map_or(Part::Absent, |it| Part::Form("besides", refusal(it)))
    steps: bool,
    tc.for_a_note(A_LOOK, look).unwrap_or_default()
    tc.for_a_note(fields::STEPS, look)?
    tc.needs_the_hypotheses();
    vec![("refusal", Part::No(shut.clone().into()))]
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
    }
    }
    }
    }
    }
    }
    }
    };
    };
#[derive(Clone, Copy, Default)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Refusals, notes and the hover. They speak of the attempt that stands.
/// A field of a hypothesis in reach that has this type, the innermost first, as a finding's `FieldToList`.
/// How many missing arguments are named at most.
/// The definitions that types of the call's context name, also behind what unfolds here.
/// The type as a term of the call's context, if it names nothing that is bound inside.
/// What a refusal adds of a name that cannot be opened.
/// What has come of an entry.
/// What is rewritten: as a finding's `Rewritten`, and in words.
/// What one attempt leaves to be told.
const WANTED: usize = 3;
fn a_field_of_type(tc: &mut Tc, ty: Tm) -> Option<Part> {
fn besides(shut: Option<&No>) -> Part {
fn by_the_kernel(tc: &Tc, code: &'static str, refused: &Refused) -> Box<No> {
fn definitions_in(tc: &mut Tc, types: &[Val]) -> Vec<DefId> {
fn found_nothing(tc: &Tc, code: &'static str) -> Box<No> {
fn refusal(shut: &No) -> Fields {
fn shown(tc: &mut Tc, (cx, ty): (Cx, Val)) -> Option<Tm> {
impl Call {
impl Told {
impl Use {
pub struct Told {
pub(super) fn names_of(a_hypothesis: bool) -> (&'static str, &'static str) {
struct Use {
use antt_tree::call::Remark;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Cx, DefId, Node, Set, Tm, Val};
use crate::added::*;
use crate::fields;
use crate::no::{Class, Fields, Part};
use crate::rules::{Gives, quoted};
use crate::{No, Tc};
use super::apply::Why;
use super::call::{A_LOOK, Attempt, Call, may_be_a_loop};
use super::rounds::{Endless, Plan, Refused, Short};
use super::{bounds, not_closed, once};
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
