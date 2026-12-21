// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals and their advice, in the forms that antt-elab declares.

use super::check::{Checked, Unchecked};
use super::list::Listed;
use super::says::{Says, St};
use super::search::Goal;
use super::shown::FEW;
use super::terms::Head;
use super::trail::{Now, undone};
use super::{Call, Search, Stop, Try};
use crate::list::Entry;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use antt_tree::Place;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, Tm, Val, View};
use std::cell::Cell;

const COUNT_MET: &str = "grind-count-met";
const OUTSIDE: &str = "grind-outside-the-fragment";
/// The steps for what a refusal shows.
const FOR_WORDS: u64 = 100_000;
/// Whether a cut bars later choices also at a record with values in a body that no other text reads.
const EVERYWHERE: bool = false;
/// The steps of one look for advice.
const A_LOOK: u64 = 2_000;

/// Mirrors an enum of antt-elab's, whose variants are handed over by name.
macro_rules! named {
    ($name:ident: $($form:ident $({ $field:ident: $ty:ty })?),*) => {
        #[derive(Clone, Copy, PartialEq, Debug)]
        pub enum $name { $($form $({ $field: $ty })?),* }
        impl $name {
            fn name(self) -> &'static str {
                match self { $($name::$form { .. } => stringify!($form)),* }
            }
        }
    };
}

named!(Count: Steps, Splits { too_deep: bool }, Cases, Terms, Instances, Ways, Reach, Matches, Comparisons, Arithmetic, Depth,
    Types, Pairs, Unrolled, Arguments, Records, Size, Check, Nesting);
named!(Outside: GoalOverTheInterval, ValueToBeFound, DataType, TypeNotTold);

undone! {
    pub struct Cuts {
        /// the count that has left something undone on the way to the case
        by: Now<Option<Count>>,
    }
}

/// The refusal for the case that was left open.
pub struct Left(pub Box<No>);

fn tactic(ground: bool) -> Part {
    Part::Word(if ground { "grind_qf" } else { "grind" })
}

pub fn no_kit(tc: &Tc, ground: bool) -> Box<No> {
    let (kind, class) = (Kind::TacticRefused, Class::CallIllFormed);
    No::new(kind, class, "grind-has-no-kit", tc.at).with("tactic", tactic(ground))
}

/// For the goal or an entry: the term, what the refusal calls it, and its place.
pub fn not_determined(
    tc: &Tc,
    (term, what, at): (Tm, &'static str, Place),
    open: Result<BlankId, u32>,
    ground: bool,
) -> Box<No> {
    let code = "grind-goal-is-not-determined";
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
        .with("tactic", tactic(ground))
        .with("refusal", Part::Open(Part::Tm(tc.cx, term).into(), what))
        .about(open)
}

pub fn mark_on_an_entry(it: &Entry, ground: bool) -> Box<No> {
    let code = "grind-mark-on-an-entry";
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, it.at)
        .with("tactic", tactic(ground))
        .with("entry", Part::Text(it.whole))
}

pub fn lemma_in_the_list(entry: TmId, at: Place) -> Box<No> {
    let code = "grind-qf-lemma-in-the-list";
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, at).with("entry", Part::Text(entry))
}

pub fn not_admitted(at: Place) -> Box<No> {
    No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", at)
}

pub fn ill_typed(tc: &Tc, call: &Call, proof: Tm) -> Box<No> {
    if call.for_search {
        // (the types in `search`'s context may have no terms, so nothing is shown in it)
        return No::in_words(tc.at, "the proof that `grind` has found is not well typed");
    }
    let kind = Kind::RewriteMotiveIllTyped;
    let class = Class::KernelRefusedWhatWasBuilt;
    No::new(kind, class, "grind-proof-is-ill-typed", tc.at)
        .with("tactic", tactic(call.ground))
        .with("refusal", Part::Kernel(call.cx, proof, call.goal))
}

/// Whether this refusal says that the count `Nesting` was met. task.rs asks, to add the field `recurs`.
pub fn nested_too_deep(no: &No) -> bool {
    no.code == COUNT_MET && count_of(no) == Some("Nesting")
}

/// How often work has been broken off at a count or a share, and at which count last.
#[derive(Default)]
pub struct Broken(Cell<u64>, Cell<Option<Count>>);

impl Broken {
    pub fn at(&self, count: Count) {
        self.0.update(|it| it + 1);
        self.1.set(Some(count));
    }
}

/// For a look that gives nothing if it was broken off.
pub trait OrBroken {
    fn or_broken(self, to: &Broken) -> Self;
}

impl<T> OrBroken for Option<T> {
    fn or_broken(self, to: &Broken) -> Self {
        if self.is_none() {
            to.at(Count::Comparisons);
        }
        self
    }
}

impl Search<'_, '_, '_> {
    /// To be taken before one of several choices of a value is tried.
    pub fn breaks(&self) -> u64 {
        self.broken.0.get()
    }

    /// Whether the next choice may be tried, after one has failed. If work was broken off, the failure is no "no", and to go on
    /// would let the value turn on a count.
    pub fn may_choose_on(&mut self, since: u64) -> bool {
        let before = self.is_in_a_pause().then_some(Count::Steps);
        let cut = self
            .broken
            .1
            .get()
            .filter(|_| self.breaks() > since)
            .or(before);
        if cut.is_none() || !self.chooses() {
            return true;
        } else if !self.a_cut_bars() {
            self.met.passed_a_cut = true;
            return true;
        }
        self.met.choice_cut = cut;
        false
    }

    /// The same after a choice that had to meet these statements. If one is false at the values, by numbers or constructors, that
    /// is a plain no, and so if one is refuted. Else a value that they name, and that was left unread, counts as a cut.
    pub fn may_pass_over(&mut self, about: &[St], since: u64) -> bool {
        if !self.chooses() || about.iter().any(|&it| self.is_false_here(it)) {
            return true;
        }
        let named = Vec::from_iter(about.iter().flat_map(|&it| self.sides_named(it)));
        let forms = Vec::from_iter(named.iter().filter_map(|&n| self.form(n)));
        let all = self.all_within(&[named, forms].concat());
        if (all.iter()).any(|&n| {
            matches!(self.head(n), Head::Unread(_)) && self.form(n).is_none_or(|it| it == n)
        }) {
            self.broken.at(Count::Pairs);
        }
        let told = self.met.choice_cut;
        if self.may_choose_on(since) {
            return true;
        }
        let refuted = about.iter().any(|&it| self.is_soon_refuted(it));
        if refuted {
            self.met.choice_cut = told;
        }
        refuted
    }

    fn is_soon_refuted(&mut self, it: St) -> bool {
        let refute = |s: &mut Self| {
            s.witnesses.free.0 = true;
            let no = s.denial(it);
            s.prove(no)
        };
        let had = std::mem::take(&mut self.broken);
        let refuted = !self.tc.names_a_rigid(self.ty(it)) && self.a_try(A_LOOK, refute).is_ok();
        self.broken = had;
        refuted
    }

    /// The value is the call's own, and no count may decide it.
    pub fn a_cut_bars(&mut self) -> bool {
        !self.may_wait() && self.chooses()
    }

    /// Where other text reads the term, or the goal is closed or ends in data: whether two terms of the goal may differ, and whether it asks for a
    /// value. Last, whether they may differ, wherever the call stands.
    pub fn where_nothing_waits(&mut self) -> [bool; 3] {
        let at = &self.tc.stands;
        let others = self.tc.read_by_others() || at.unfoldable || at.named || at.in_a_type;
        let closed = self.call.cx.depth == 0 && self.tc.term_pi(self.call.goal).is_none();
        let strict = EVERYWHERE || others || closed || self.ends_in_data();
        let differ = !self.call.is_plain(self.tc);
        let read = strict && differ;
        [read, read && !self.call.takes_any_term(self.tc), differ]
    }

    fn ends_in_data(&mut self) -> bool {
        let mut end = self.call.goal;
        for _ in 0..64 {
            let Some((dom, pi)) = self.tc.term_pi(end) else {
                break;
            };
            end = self.end_at_a_variable(pi, dom);
        }
        // (an order or an equation is not read here, since terms go by the order in which they are met)
        let head = self.force(end);
        let data = match self.view(head) {
            View::Data(d, ..) => d != self.kit.le.0 && self.tc.m.data(d).info().plain,
            View::Type(_) => return true,
            _ => false,
        };
        data && {
            let end = self.stated(end);
            self.says(end) == Says::Data
        }
    }

    fn is_false_here(&mut self, it: St) -> bool {
        let (mut todo, mut left) = (vec![it], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let is_false = match self.says(it) {
                Says::Le(a, b) | Says::Eq(a, b) if self.node(a).holes || self.node(b).holes => {
                    false
                }
                Says::Le(a, b) => self.value(a) > self.value(b),
                Says::Eq(a, b) if self.is_a_number(a) => self.value(a) != self.value(b),
                Says::Eq(a, b) => match [a, b].map(|n| self.form(n).map(|it| self.head(it))) {
                    [Some(Head::Con(c)), Some(Head::Con(d))] => c != d,
                    _ => self.is_denied(a, b),
                },
                Says::Each => {
                    todo.extend(self.parts(it).iter());
                    false
                }
                says => says == Says::Empty,
            };
            if is_false {
                return true;
            }
        }
        false
    }

    /// The same where the choice does not come again.
    pub fn chooses_on(&mut self, since: u64) -> Try {
        match (self.may_choose_on(since), self.met.choice_cut) {
            (false, Some(count)) => Err(Stop::Count(count)),
            _ => Ok(()),
        }
    }

    /// A count has left something undone, and the search goes on. If the case stays open, the refusal names it.
    pub fn cut(&mut self, by: Count) {
        use Count::*;
        self.broken.at(by);
        if matches!(by, Depth | Types | Arguments) {
            // What is read lasts for the search, so such a cut holds in all cases.
            self.met.unread = self.met.unread.or(Some(by));
            return;
        }
        let weight = |it| match it {
            None => 0,
            Some(Comparisons) => 1,
            Some(Ways | Reach) => 2,
            Some(Instances) => 3,
            Some(_) => 4,
        };
        if weight(Some(by)) >= weight(*self.cuts.by.get()) && *self.cuts.by.get() != Some(by) {
            self.cuts.by.set(Some(by));
        }
    }

    /// Work that only serves the wording of a refusal. It is given up if it is long, and costs the search nothing.
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
