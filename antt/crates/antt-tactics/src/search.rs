














                    .filter(|it| it.back)
                    .map(|it| (it.whole, it.text)),
                all.iter()
                Class::NotDeterminedYet,
                code,
                Kind::RewriteUndetermined,
                tc.at,
            (arith, items) = (Vec::new(), Vec::from_iter(all));
            ),
            );
            arith,
            arith.extend(piece);
            at_levels: Map::default(),
            beside: Vec::new(),
            by_normal_forms: false,
            equations: Rc::default(),
            Err(no.with("refusal", refusal).about(open))
            facts: read.facts.into(),
            facts: self.facts.clone(),
            givens: read.givens,
            givens: self.givens.clone(),
            handed: Default::default(),
            items.extend(piece.is_none().then_some(it));
            keeps_the_listed: false,
            kept,
            known: Map::default(),
            laid_out: Map::default(),
            left_out: None,
            let no = No::new(
            let piece = sought.then(|| kit::piece(tc, it, likely)).flatten();
            let refusal = Part::Open(Part::Val(cx, goal).into(), "the goal");
            let sought = all.len() >= kit::KIT && !it.back;
            likely = piece.map_or(0, |it| it.0 as usize + 1);
            listed: read.listed.into(),
            listed: usize::MAX,
            looks_up: true,
            makings: Vec::new(),
            marked: Vec::from_iter(
            may: Means::default(),
            met: Met::default(),
            met_a_numeral: Rc::default(),
            Ok(())
            own: false,
            peels: true,
            rewriting: rewrite::State::default(),
            searches: false,
            served: notes::Served::default(),
            table: table::Table::default(),
            tc.goal = goal;
            told: Map::default(),
            too_long: Vec::new(),
        (it.searches, it.peels, it.keeps_the_listed) = (true, false, true);
        Err(open) => {
        for it in all {
        if !kit::is_whole(&arith) {
        let (mut arith, mut items, mut likely) = (Vec::new(), Vec::new(), 0);
        let all = given.list.as_deref().unwrap_or_default();
        let has = Lists {
        let it = &mut rules.search;
        let marked = self.marked.iter().find(|it| it.0 == whole);
        let mut kept = Vec::new();
        let mut rules = Rules::of(has, Rc::default(), self.listed.clone());
        let read = tc.entries(&items, given.list_at, at_need, Some(&mut kept))?;
        let whole = self.listed[entry].whole;
        marked.map_or(whole, |it| it.1)
        Ok(goal) => {
        Ok(List {
        rules
        State {
        }
        }
        }
        }
        }
        })
        };
    /// a goal that is a record type
    /// a hypothesis that is listed bare and fitted as an entry
    /// a hypothesis that is listed bare is a rule twice, as a hypothesis and as an entry
    /// a numeral is read as a successor at a goal
    /// a path that was left unproved
    /// a premise with an unknown that the constant path could settle
    /// a record is built from proofs of its fields
    /// a rule that fitted a function type whole and inside
    /// a rule that has fitted a function type whole is not fitted inside it
    /// a rule was dropped since a numeral left an argument untold
    /// a rule with an unknown, where none is allowed
    /// arguments after the premise that settled an unknown
    /// arguments in `⦃ ⦄` are looked up
    /// as the last search of `search` left it
    /// by a lemma's type, levels and a depth: each such lemma, with its term and type there
    /// by premise and type held against it, what that tells of the unknowns
    /// by the type of a rule
    /// each premise that names an unknown may settle it, in turn
    /// for `hlevel`: rules are matched by normal forms
    /// for `Tc::held_in_turn`
    /// how many of the givens are listed terms (all, but in `search`); `beside` tells of the others, in their order
    /// of a constructor at both ends of a path
    /// of each entry that has the mark `←`, its text with the mark and without
    /// the call is `search` itself
    /// the constant path settles an unknown
    /// the count of steps is looked at before each comparison
    /// the entries as lemmas, for rewriting and for `grind`
    /// the entry of the first lemma that made a fact which was left out
    /// the goal is no side condition, so `simp`'s rounds close no path
    /// the heads of goals that took too long to write
    /// The set `arith` is taken out first. `at_need` is handed on to `Tc::entries`.
    /// the set `arith`, if the list holds it whole
    /// The text of the entry, without its mark.
    /// those of them that `Call::hands` has kept
    any_premise: bool,
    arith: Vec<Piece>,
    at_levels: Map<(Val, Levels, u32), Vec<(crate::lemma::Lemma, Option<(Tm, Val)>)>>,
    beside: Vec<proof::Beside>,
    congruence: bool,
    fits_once: bool,
    fn default() -> Self {
    fn unmarked(&self, entry: usize) -> TmId {
    handed: antt_values::Set<usize>,
    kept: Vec<Unopened>,
    known: Map<Val, Val>,
    laid_out: Map<Val, Rc<seeker::Laid>>,
    later_premises: bool,
    left_out: Option<usize>,
    let (cx, goal) = (tc.cx, tc.goal);
    listed: usize,
    listed_twice: bool,
    makings: Vec<proof::Making>,
    marked: Vec<(TmId, TmId)>,
    match tc.determined(cx, goal) {
    may: Means,
    met: Met,
    own: bool,
    passed_over: bool,
    path: bool,
    pub by_normal_forms: bool,
    pub facts: Rc<[Fact]>,
    pub fn read(tc: &mut Tc, given: &Given, at_need: bool) -> Res<List> {
    pub fn rules(&self) -> Rules {
    pub givens: Vec<Term>,
    pub keeps_the_listed: bool,
    pub listed: Rc<[Listed]>,
    pub looks_up: bool,
    pub met_a_numeral: Rc<Cell<bool>>,
    pub peels: bool,
    pub searches: bool,
    record: bool,
    records: bool,
    refl: bool,
    refl_settles: bool,
    rewriting: rewrite::State,
    second_fit: bool,
    served: notes::Served,
    strict: bool,
    table: table::Table,
    told: Map<(Val, Val, Held, Rc<[Key]>), Option<Binds>>,
    too_long: Vec<u64>,
    unknowns: bool,
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `course` has their order, `table` finds the proof that one set of means gives, and `fit` applies a rule to a goal.
//! `search`, and the search for side conditions (s4 §4.13): a goal is proved by applying lemmas backward.
//! A *rule* proves a goal from premises. A *given* is a term at hand: a listed one, a field, or a *made fact*, which a lemma has yielded forward.
//! A `Fact` of [`Rules`] is a listed lemma.
//! A call searches again and again, each time with dearer *means*: unknowns, fields, records built, rewriting, other tactics.
/// Refuses by `code` while a blank or a level is open in the goal.
/// The entries of a call that applies lemmas backward.
/// The search's part of [`Rules`]: who searches, with which means, and what lasts from one search to the next. A side condition has the default.
/// What `depth`, `fits`, `parts` and `steps` are where the call does not say.
/// What a search may use beside hypotheses and the list.
/// What searches have met that a later means could use.
impl Default for State {
impl List {
mod course;
mod forward;
mod later;
mod notes;
mod others;
mod parts;
mod rewrite;
mod shapes;
mod sides;
mod table;
mod words;
pub const OPTIONS: [u64; 4] = [5, 1_000, 1_000, 10_000_000];
pub fn determined(tc: &mut Tc, code: &'static str) -> Res {
pub mod fit;
pub mod proof;
pub mod seeker;
pub struct List {
pub struct State {
pub use course::search;
pub use rewrite::premise_of_a_rewriting;
pub use sides::{Lent, condition, its_one_element};
struct Means {
struct Met {
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Held, Levels, Map, Tm, Val};
use crate::added::*;
use crate::matcher::{Binds, Key};
use crate::no::{Class, Part};
use crate::omega::kit::{self, Piece};
use crate::rules::{Fact, Given as Term, Listed, Lists, Rules, Unopened};
use crate::{Given, No, Res, Tc};
use std::cell::Cell;
use std::rc::Rc;
}
}
}
}
}
}
}
