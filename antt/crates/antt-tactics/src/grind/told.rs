













































                    "@unfold",
                    (ty.as_universe().and_then(|l| self.tc.m.terms.atom(l))).map(|it| it.0),
                    [Some(Head::Con(c)), Some(Head::Con(d))] => c != d,
                    _ => self.is_denied(a, b),
                    false
                    false
                    let field = self.stated(field);
                    let field = self.tc.m.entry_type(ty, c, k, |_, _| Val::STAR);
                    matches!(self.is_a_statement(field), Ok(true))
                    Part::List(sealed.iter().map(|d| Part::Ref(d.0)).collect()),
                    todo.extend(self.parts(it).iter());
                "Steps",
                ("more", Part::Number(more as i128)),
                ("part", self.part_shown(goal)),
                ("shut", shut.unwrap_or(Part::Absent)),
                ("tactic", tactic(ground)),
                ("values", Part::List(values)),
                (0..con.fields.len()).any(|k| {
                ),
                );
                .with("at", at);
                .with("equations", Part::List(equations))
                .with("terms", Part::List(terms))
                break;
                Class::NothingFound,
                crate::tc::within(it, |it| it.tc, A_LOOK, |it| it.a_side_is_data(goal))
                false => "grind-level-left-open",
                false => it,
                false => self.with_what_was_idle(unseen),
                false => Vec::new(),
                it = advised(it, "grind-a-side-is-data", Vec::new());
                Kind::TacticRefused,
                let ty = self.force(x.ty);
                match self { $($name::$form { .. } => stringify!($form)),* }
                OUTSIDE,
                return true;
                says => says == Says::Empty,
                Says::Each => {
                Says::Eq(a, b) => match [a, b].map(|n| self.form(n).map(|it| self.head(it))) {
                Says::Eq(a, b) if self.is_a_number(a) => self.value(a) != self.value(b),
                Says::Le(a, b) => self.value(a) > self.value(b),
                Says::Le(a, b) | Says::Eq(a, b) if self.node(a).holes || self.node(b).holes => {
                self.count_met(count, Part::Absent)
                self.count_met(Count::Steps, Part::Absent)
                self.not_looked_into(goal, if in_full { FEW - equations.len() } else { 0 });
                self.tc.at,
                told.extend(
                true => "grind-qf-level-left-open",
                true => facts,
                true => it.with(
                true => self.equations_left(goal),
                vec![("most", Part::Number(self.tc.more(self.call.steps).into()))],
                }
                }
                })
                },
            !self.ground && matches!(cut, Some(Instances | Ways | Reach | Comparisons));
            "FailsAt",
            && (info.cons.iter().zip(0..)).any(|(con, c)| {
            && info.cons.iter().all(flat)
            (beyond.with("parts", Part::List(parts)).with("more", more)).with("at", at)
            (false, Some(count)) => Err(Stop::Count(count)),
            (it.fields).extend(part.map(|it| ("@parts", Part::List(vec![it]))));
            (Kind::NoProofFound, "grind-goal-fails"),
            (Kind::NoProofFound, "grind-not-looked-into"),
            (Kind::NoProofFound, "grind-qf-not-from-the-facts"),
            (Kind::TacticRefused, "grind-qf-beyond-the-fragment"),
            (self.how.checks, cut) = (false, Some(Check));
            )
            ),
            .1
            .and_then(|r| crate::fields::shut(self.tc, r));
            .broken
            .filter(|_| checked.is_none())
            .filter(|_| self.breaks() > since)
            .get()
            .or(before);
            .with("count", form)
            .with("facts_alone", Part::Flag(ground)),
            .with("fit_nothing", fit_nothing)
            .with("lowered", Part::Flag(lowered))
            .with("met", Part::Word(met.name()))
            .with("never_applied", never_applied)
            .with("not_taken", self.not_taken_row())
            .with("not_taken", self.not_taken_row())
            .with("so_far", so_far)
            .with("tactic", tactic(ground))
            .with("tactic", tactic(self.ground))
            .with("too_deep", Part::Flag(count == Splits { too_deep: true }))
            // What is read lasts for the search, so such a cut holds in all cases.
            ],
            _ => false,
            _ => Ok(()),
            _ => Part::Word(count.name()),
            call.ground || it.function.levels.iter().any(|p| !told.contains(p))
            count,
            end = self.end_at_a_variable(pi, dom);
            false => Default::default(),
            false => Err(Unchecked::NotFound),
            false => Vec::new(),
            fn name(self) -> &'static str {
            for x in crate::lemma::open_of(&args) {
            if !ground && checked.is_none() && looks(self) == Some(true) {
            if is_false {
            it
            it.goal_fails = true;
            it.recs.iter().all(Option::is_none) && !it.dependent.contains(&true)
            left -= 1;
            let (args, _) = self.tc.open_some(it.function.ty, &[], 64);
            let (terms, sealed) =
            let code = match ground {
            let end = self.stated(end);
            let equations = match in_full {
            let is_false = match self.says(it) {
            let it = it
            let it = match ground {
            let looks = |it: &mut Self| {
            let met = self.for_words(Self::sealed_names).unwrap_or_default();
            let more = Part::Number((outside.len() - parts.len()) as i128);
            let mut it = fails.with("at", at).with("unnamed", Part::List(unnamed));
            let mut told = Vec::new();
            let no = s.denial(it);
            let part = self.is_heard().then(|| self.part_closed(goal)).flatten();
            let parts = self.few_shown(&outside);
            let Some((dom, pi)) = self.tc.term_pi(end) else {
            let unnamed = self.variables_shown(&checked.unnamed);
            match self.is_heard() && !sealed.is_empty() {
            matches!(self.head(n), Head::Unread(_)) && self.form(n).is_none_or(|it| it == n)
            no = advised(no, "grind-a-statement-is-deep", Vec::new());
            no = advised(no, code, vec![("entry", Part::Text(entry))]);
            no = advised(no, code, vec![("who", tactic(ground))]);
            no = no.with("@met", Part::List(met));
            None => 0,
            return false;
            return Stop::Open(cut.map(|it| Left(self.count_met(it, Part::Absent)).into()));
            return Stop::Open(None);
            return Stop::Open(None);
            return Stop::Open(Some(Left(self.count_met(count, Part::Absent)).into()));
            return Stop::Outside(Outside::ValueToBeFound);
            return true;
            return true;
            return true;
            return true;
            return;
            s.prove(no)
            s.witnesses.free.0 = true;
            self.back(&mark);
            self.broken.at(Count::Pairs);
            self.count_met(count, at)
            self.cuts.by.set(Some(by));
            self.met.choice_cut = told;
            self.met.passed_a_cut = true;
            self.met.unread = self.met.unread.or(Some(by));
            self.says(end) == Says::Data
            Some(_) => 4,
            Some(Comparisons) => 1,
            Some(Instances) => 3,
            Some(Ways | Reach) => 2,
            Splits { too_deep: false } | Cases | Terms | Matches | Instances
            Steps => Part::Form(
            Stop::Count(count) => self.count_met(count, Part::Absent),
            Stop::Open(None) => return No::in_words(self.tc.at, "no proof was found"),
            Stop::Open(Some(_)) | Stop::Outside(_) if let Some(count) = self.met.choice_cut => {
            Stop::Open(Some(left)) => left.0,
            Stop::Open(Some(ref left)) if left.0.goal_fails => left.0.clone(),
            Stop::Outside(_) if self.has_steps().is_err() => {
            Stop::Outside(met) => No::new(
            to.at(Count::Comparisons);
            true => self.beyond_the_fragment(goal),
            true => self.check_values(goal),
            true => self.values_shown(goal, checked),
            vec![
            View::Data(d, ..) => d != self.kit.le.0 && self.tc.m.data(d).info().plain,
            View::Type(_) => return true,
            }
            }
            }
            }
            }
            }
            }
            })
            };
            };
            };
            };
            };
            };
        !(self.call.for_search || self.tc.stands.tried || self.tc.stands.in_a_try)
        !self.may_wait() && self.chooses()
        #[derive(Clone, Copy, PartialEq, Debug)]
        &mut self,
        ("count", Part::Word(name) | Part::Form(name, _)) => Some(*name),
        (checks && !self.lacks_a_value(goal)).then_some(())?;
        );
        );
        .about(open)
        .map(|(kind, code)| No::new(kind, Class::NothingFound, code, self.tc.at));
        .with("entry", Part::Text(it.whole))
        .with("refusal", Part::Kernel(call.cx, proof, call.goal))
        .with("refusal", Part::Open(Part::Tm(tc.cx, term).into(), what))
        .with("tactic", tactic(call.ground))
        .with("tactic", tactic(ground))
        .with("tactic", tactic(ground))
        // (an order or an equation is not read here, since terms go by the order in which they are met)
        // (the types in `search`'s context may have no terms, so nothing is shown in it)
        // A form and no row, so that antt-elab picks among the values.
        /// the count that has left something undone on the way to the case
        [read, read && !self.call.takes_any_term(self.tc), differ]
        ]
        _ => None,
        by: Now<Option<Count>>,
        checked: Option<&Checked>,
        cut: Option<Count>,
        data && {
        done
        false
        false
        for _ in 0..64 {
        goal: Goal,
        if !self.call.for_search {
        if !self.chooses() || about.iter().any(|&it| self.is_false_here(it)) {
        if !self.may_check() || !(self.how.tells || self.how.checks) {
        if (all.iter()).any(|&n| {
        if checked.is_err() && (!self.how.tells || self.tries > 0) {
        if cut.is_none() || !self.chooses() {
        if done.is_none() {
        if in_full && !(self.call.for_search || self.tc.stands.tried) {
        if let Err(Unchecked::RanOn) = checked {
        if let Some(code) = self.met.advice.filter(|_| !no.goal_fails) {
        if let Some(count) = cut.filter(|_| !has_values) {
        if let Some(entry) = self.for_words(Self::leaves_a_level).flatten() {
        if matches!(by, Depth | Types | Arguments) {
        if refuted {
        if self.is_none() {
        if self.lacks_a_value(goal) {
        if self.may_choose_on(since) {
        if self.met.unread == Some(Count::Depth) && !no.goal_fails {
        if weight(Some(by)) >= weight(*self.cuts.by.get()) && *self.cuts.by.get() != Some(by) {
        impl $name {
        in_full: bool,
        info.plain
        it
        let (began, marks, mark) = (self.steps(), self.tc.marks(), self.mark());
        let (mut todo, mut left) = (vec![it], 64);
        let (Says::Data, View::Data(d, ..)) = (self.says(goal.part), self.view(ty)) else {
        let (values, more) = match in_full {
        let [fails, beyond, facts, unseen] = [
        let [fit_nothing, never_applied] = self.idle_names().map(Part::List);
        let all = self.all_within(&[named, forms].concat());
        let all = told.then(|| self.for_words(Self::not_taken)).flatten();
        let at = &self.tc.stands;
        let at = Part::Form(
        let before = self.is_in_a_pause().then_some(Count::Steps);
        let call = self.call;
        let checked = checked.ok();
        let checked = match self.how.checks && !self.tc.by_its_list_alone {
        let checked = self.check_early(goal)?;
        let checks = self.may_check() && self.how.checks && !self.tc.by_its_list_alone;
        let closed = self.call.cx.depth == 0 && self.tc.term_pi(self.call.goal).is_none();
        let cut = self
        let data = match self.view(head) {
        let differ = !self.call.is_plain(self.tc);
        let done = crate::tc::not_too_deep(self, |it| it.tc, work).flatten();
        let flat = |it: &antt_values::data::ConInfo| {
        let form = match count {
        let forms = Vec::from_iter(named.iter().filter_map(|&n| self.form(n)));
        let ground = self.ground;
        let ground = self.ground;
        let had = std::mem::take(&mut self.broken);
        let has_values =
        let head = self.force(end);
        let head = self.former(goal.part);
        let info = self.tc.m.data(d).info();
        let lowered = scaled && !self.ground && self.how.share < 1_000;
        let mut cut = (self.met.unread.filter(|&it| it != Depth)).or(*self.cuts.by.get());
        let mut end = self.call.goal;
        let mut it = if let Some(checked) = checked {
        let mut no = match stop {
        let mut terms = (call.list.iter()).filter(|it| !(it.bare || it.function.levels.is_empty()));
        let named = Vec::from_iter(about.iter().flat_map(|&it| self.sides_named(it)));
        let others = self.tc.read_by_others() || at.unfoldable || at.named || at.in_a_type;
        let outside = match ground && checked.is_none() && in_full {
        let read = strict && differ;
        let record = crate::fields::declared_record(self.tc.m, head);
        let refute = |s: &mut Self| {
        let refuted = !self.tc.names_a_rigid(self.ty(it)) && self.a_try(A_LOOK, refute).is_ok();
        let refuted = about.iter().any(|&it| self.is_soon_refuted(it));
        let scaled = matches!(
        let shut = record
        let steps = self.tc.for_a_step(FOR_WORDS);
        let strict = EVERYWHERE || others || closed || self.ends_in_data();
        let told = !(self.ground || self.tc.may_be_passed_over());
        let told = self.for_words(|it| it.finding(goal, checked, cut, true));
        let told = self.met.choice_cut;
        let told = told.unwrap_or_else(|| self.finding(goal, checked, cut, false));
        let took = self.steps() - began;
        let ty = self.former(goal.part);
        let untold = |it: &&Listed| {
        let weight = |it| match it {
        let work = |it: &mut Self| crate::tc::within(it, |it| it.tc, steps, work);
        match (self.may_choose_on(since), self.met.choice_cut) {
        no
        no.with("a_general_fact", Part::Flag(self.has_a_general_fact()))
        No::new(Kind::TacticRefused, Class::BoundMet, COUNT_MET, self.tc.at)
        Part::Row(vec![("hypotheses", Part::List(all.unwrap_or_default()))])
        pub enum $name { $($form $({ $field: $ty })?),* }
        refuted
        refuted
        return No::in_words(tc.at, "the proof that `grind` has found is not well typed");
        self
        self.0.update(|it| it + 1);
        self.1.set(Some(count));
        self.broken = had;
        self.broken.0.get()
        self.broken.at(by);
        self.found(goal, checked.as_ref(), cut)
        self.met.choice_cut = cut;
        self.tc.gives_back(took);
        self.tc.put_back(marks);
        self.tries == 0 || self.how.means.proofs && (self.tries, self.stages) == (1, 1)
        Some(self.found(goal, Some(&checked), None))
        Stop::Open(Some(Left(told).into()))
        terms.find(untold)?.text
        use Count::*;
        use Count::*;
        use Count::*;
        while let Some(it) = todo.pop().filter(|_| left > 0) {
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
        } else if !outside.is_empty() {
        } else if !self.a_cut_bars() {
        } else if let Some(count) = cut {
        } else {
        }) {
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
        };
    ($name:ident: $($form:ident $({ $field:ident: $ty:ty })?),*) => {
    (no.fields.iter()).any(|it| matches!(it, ("met", Part::Word("ValueToBeFound"))))
    (term, what, at): (Tm, &'static str, Place),
    ) -> Box<No> {
    /// `in_full`: with the terms and their values.
    /// A count has left something undone, and the search goes on. If the case stays open, the refusal names it.
    /// How the search ends at a case that has no means left.
    /// is a plain no, and so if one is refuted. Else a value that they name, and that was left unread, counts as a cut.
    /// The author will see the refusal: the text has made the call, and nothing around passes over its failure.
    /// The first entry that is a term with a level which no argument tells.
    /// The part is data with no recursive or dependent field, which as a whole is no statement though one of its fields is.
    /// The refusal of a search that has ended so.
    /// The refusal, if a short check shows that the goal fails: a false goal is spared the late means.
    /// The same after a choice that had to meet these statements. If one is false at the values, by numbers or constructors, that
    /// The same where the choice does not come again.
    /// The value is the call's own, and no count may decide it.
    /// To be taken before one of several choices of a value is tried.
    /// value. Last, whether they may differ, wherever the call stands.
    /// Values are checked outside tries, and in the try in which truncations are first opened.
    /// Where other text reads the term, or the goal is closed or ends in data: whether two terms of the goal may differ, and whether it asks for a
    /// Whether the next choice may be tried, after one has failed. If work was broken off, the failure is no "no", and to go on
    /// Work that only serves the wording of a refusal. It is given up if it is long, and costs the search nothing.
    /// would let the value turn on a count.
    flag.for_each(|it| it.1 = Part::Flag(true));
    fn a_side_is_data(&mut self, goal: Goal) -> bool {
    fn count_met(&mut self, count: Count, so_far: Part) -> Box<No> {
    fn ends_in_data(&mut self) -> bool {
    fn finding(
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    fn found(&mut self, goal: Goal, checked: Option<&Checked>, cut: Option<Count>) -> Stop {
    fn is_false_here(&mut self, it: St) -> bool {
    fn is_soon_refuted(&mut self, it: St) -> bool {
    fn leaves_a_level(&mut self) -> Option<TmId> {
    fn may_check(&self) -> bool {
    fn not_taken_row(&mut self) -> Part {
    fn or_broken(self, to: &Broken) -> Self {
    fn or_broken(self, to: &Broken) -> Self;
    fn with_what_was_idle(&mut self, no: Box<No>) -> Box<No> {
    ground: bool,
    if call.for_search {
    let (kind, class) = (Kind::TacticRefused, Class::CallIllFormed);
    let class = Class::KernelRefusedWhatWasBuilt;
    let code = "grind-goal-is-not-determined";
    let code = "grind-mark-on-an-entry";
    let code = "grind-qf-lemma-in-the-list";
    let flag = no.fields.iter_mut().filter(|it| it.0 == "facts_alone");
    let kind = Kind::RewriteMotiveIllTyped;
    no.code == COUNT_MET && count_of(no) == Some("Nesting")
    no.fields.iter().find_map(|it| match it {
    no.with("@more", Part::Form(code, fields))
    No::new(kind, class, "grind-has-no-kit", tc.at).with("tactic", tactic(ground))
    No::new(kind, class, "grind-proof-is-ill-typed", tc.at)
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
    No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", at)
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, at).with("entry", Part::Text(entry))
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, it.at)
    open: Result<BlankId, u32>,
    Part::Word(if ground { "grind_qf" } else { "grind" })
    pub fn a_cut_bars(&mut self) -> bool {
    pub fn at(&self, count: Count) {
    pub fn breaks(&self) -> u64 {
    pub fn chooses_on(&mut self, since: u64) -> Try {
    pub fn cut(&mut self, by: Count) {
    pub fn fails_by_now(&mut self, goal: Goal) -> Option<Stop> {
    pub fn is_heard(&self) -> bool {
    pub fn left_open(&mut self, goal: Goal) -> Stop {
    pub fn may_choose_on(&mut self, since: u64) -> bool {
    pub fn may_pass_over(&mut self, about: &[St], since: u64) -> bool {
    pub fn refusal(&mut self, stop: Stop) -> Box<No> {
    pub fn where_nothing_waits(&mut self) -> [bool; 3] {
    pub struct Cuts {
    tc: &Tc,
    Types, Pairs, Unrolled, Arguments, Records, Size, Check, Nesting);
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
    })
    };
#[derive(Default)]
) -> Box<No> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Refusals and their advice, in the forms that antt-elab declares.
/// For a look that gives nothing if it was broken off.
/// For the goal or an entry: the term, what the refusal calls it, and its place.
/// How often work has been broken off at a count or a share, and at which count last.
/// Mirrors an enum of antt-elab's, whose variants are handed over by name.
/// No value was found for a field of the goal.
/// Notes in the refusal that the call has been made as one of `grind_qf` too.
/// The name of the count that the refusal has met.
/// The refusal for the case that was left open.
/// The steps for what a refusal shows.
/// The steps of one look for advice.
/// Whether a cut bars later choices also at a record with values in a body that no other text reads.
/// Whether this refusal says that the count `Nesting` was met. task.rs asks, to add the field `recurs`.
/// With a line of advice.
const A_LOOK: u64 = 2_000;
const COUNT_MET: &str = "grind-count-met";
const EVERYWHERE: bool = false;
const FOR_WORDS: u64 = 100_000;
const OUTSIDE: &str = "grind-outside-the-fragment";
fn tactic(ground: bool) -> Part {
impl Broken {
impl Search<'_, '_, '_> {
impl<T> OrBroken for Option<T> {
macro_rules! named {
named!(Count: Steps, Splits { too_deep: bool }, Cases, Terms, Instances, Ways, Reach, Matches, Comparisons, Arithmetic, Depth,
named!(Outside: GoalOverTheInterval, ValueToBeFound, DataType, TypeNotTold);
pub fn advised(no: Box<No>, code: &'static str, fields: Fields) -> Box<No> {
pub fn count_of(no: &No) -> Option<&'static str> {
pub fn ill_typed(tc: &Tc, call: &Call, proof: Tm) -> Box<No> {
pub fn lacks_a_value(no: &No) -> bool {
pub fn lemma_in_the_list(entry: TmId, at: Place) -> Box<No> {
pub fn mark_on_an_entry(it: &Entry, ground: bool) -> Box<No> {
pub fn nested_too_deep(no: &No) -> bool {
pub fn no_kit(tc: &Tc, ground: bool) -> Box<No> {
pub fn not_admitted(at: Place) -> Box<No> {
pub fn not_determined(
pub fn was_tried_on_facts_alone(no: &mut No) {
pub struct Broken(Cell<u64>, Cell<Option<Count>>);
pub struct Left(pub Box<No>);
pub trait OrBroken {
undone! {
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, Tm, Val, View};
use crate::list::Entry;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use std::cell::Cell;
use super::check::{Checked, Unchecked};
use super::list::Listed;
use super::says::{Says, St};
use super::search::Goal;
use super::shown::FEW;
use super::terms::Head;
use super::trail::{Now, undone};
use super::{Call, Search, Stop, Try};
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
