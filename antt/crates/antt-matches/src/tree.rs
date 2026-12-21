// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Left-hand sides, splits, first match, coverage (section 4); a tuple pattern's opening (8.1); a leaf (9.7).
//!
//! The tree's shape comes from the clauses' text. Two judgments are asked: the head form of the type
//! of the variable that the text has named (4.5, 5.1, 8.1), and the head form of a slot's value (4.7).
//!
//! **Who owns what.** A [`State`] goes by value down the recursion, and so does the list of clauses
//! alive; a node hands each of its cases its own. Every function that makes a part of the tree gives
//! back the part's emitted term, as [`Made`]: the variables that it bound are alive only while it
//! runs (19.4, `scope`), so there is no finished tree to emit from afterward.
//!
//! **The order at a node** (11.3): 4.7 is applied to every constraint at an indirect slot; 4.4, 4.5
//! and 4.8 say what the node is; [`crate::rec::place`] says which recursion node stands above it, or
//! that it is one; then the node is made. There is one pass, and no answer starts another (4.10).
//!
//! **The order of the clauses counts only where they overlap** (4.4, 4.5): there the first match wins. 4.7 and 4.5 go
//! slot by slot, in the order of columns, and treat at each slot all the clauses alive at once.
//!
//! The files under `tree/`: `grammar` (4.1), `indirect` (4.7), `column` (4.4, 4.5, 4.8's absurd clause),
//! `cases` (4.6, 18.7, 4.8's missing case, 4.9), `open` (8.1), `leaf` (9.7).

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

use crate::deriv::NodeAt;
use crate::elim;
use crate::faces;
use crate::judge;
use crate::rec::{self, Placed};
use crate::sem::{Asked, Covers, LeafName, Premise, Rule, Sem, Tm, TypeHead, Types};
use crate::split;
use crate::state::{CubeOrigin, Entry, Label, Parts, Slot, State, served_among};
use crate::statement;
use crate::stop::{Asking, finish};
use crate::text::{
    CallId, Clause, ClauseId, Form, Function, Pat, PatPlace, PatStep, PatVar, Plicity, Unserved,
};
use crate::why::{ClauseAt, Ended, FailedOf, Made, Why};

mod cases;
mod column;
mod grammar;
mod indirect;
mod leaf;
mod open;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod texts;

pub(crate) use cases::held_to_the_declaration;
pub use cases::{beneath, calls_beneath, sort, spread};
use column::Next;
pub use grammar::held_to_the_grammar;
pub(crate) use indirect::indirect;
pub(crate) use open::held_to_the_fields;

/// For each case that has come to its leaf, the places of its constructor and tuple patterns in the order in which the tree
/// took them ([`Alive::under_a_motive`]).
pub type Orders<T> = Rc<RefCell<Vec<(ClauseId, Vec<PatPlace<T>>)>>>;

/// A clause alive at a node, with its constraints (4.2).
pub struct Alive<T: Types> {
    /// Which clause.
    pub clause: ClauseId,
    /// The unsolved constraints `s /? p`: a slot against a constructor or tuple pattern, with the place of
    /// p in the clause's own text (11.1). The slot does not tell that place: 4.7's rows 5 and 6 send a
    /// constraint on to another variable's slot.
    pub open: Vec<(Slot, Pat<T>, PatPlace<T>)>,
    /// The solved ones that bind a name: each pattern variable with its slot (9.7 reads it there).
    pub names: Vec<(PatVar, Slot)>,
    /// The solved ones whose pattern is a blank: each blank's place with its slot. For [`crate::sem::Leaf::blanks`] alone.
    pub blanks: Vec<(T::At, Slot)>,
    /// The hypotheses that a case of a local `elim` names, `(r → h)`: each h with the slot of its
    /// field r (12.4). A function's clause has none (4.1).
    pub hypotheses: Vec<(PatVar, Slot)>,
    /// Every place of the clause's patterns that has been given a slot so far, a name's and a blank's
    /// too, with that slot (13.2): where the label has the place's present value. Section 13 reads it.
    pub places: Vec<(PatPlace<T>, Slot)>,
    /// The places of the clause's constructor and tuple patterns, in the order in which the tree has taken
    /// them: at a split (4.6), at an opening (8.1), at 4.7's rows 1 and 3. It is the one thing that the
    /// statement of a clause takes from the tree (13.3, 2).
    pub met: Vec<PatPlace<T>>,
    /// Where the clause is a case under a written motive (12.1), whose columns are its constructor's fields: the list, one
    /// for all the cases of that constructor, in which a case notes [`Alive::met`] when it comes to its leaf. What is
    /// stated of such a case is the constructor's method, once that is made (13.11).
    pub under_a_motive: Option<Orders<T>>,
    /// The slots above at whose split the clause had no pattern, and went to every case (4.6).
    pub copied: Vec<Slot>,
    /// Under a written motive: the constructor whose fields are the columns, and whether the case writes it.
    pub case_of: Option<(T::Con, bool)>,
    /// One for the clause on all paths. See [`every_clause_has_its_leaf`].
    tally: Rc<Tally>,
}
clone_struct!(Alive {
    clause,
    open,
    names,
    blanks,
    hypotheses,
    places,
    met,
    under_a_motive,
    copied,
    case_of,
    tally
});

/// What has become of a clause so far.
#[derive(Default)]
pub struct Tally {
    /// How many leaves or absurd splits it has come to.
    ends: Cell<u32>,
    /// Whether it has gone to every case of some split.
    was_copied: Cell<bool>,
}

impl<T: Types> Alive<T> {
    /// About how many bytes a copy of it holds ([`Sem::holds`]). The patterns and the places' paths are shared.
    pub(crate) fn weight(&self) -> usize {
        size_of::<Alive<T>>()
            + size_of::<(Slot, Pat<T>, PatPlace<T>)>() * self.open.len()
            + size_of::<(PatVar, Slot)>() * (self.names.len() + self.hypotheses.len())
            + size_of::<(T::At, Slot)>() * self.blanks.len()
            + size_of::<(PatPlace<T>, Slot)>() * self.places.len()
            + size_of::<PatPlace<T>>() * self.met.len()
            + size_of::<Slot>() * self.copied.len()
    }

    /// The clause with no constraint yet.
    pub fn new(clause: ClauseId) -> Alive<T> {
        Alive {
            clause,
            open: Vec::new(),
            names: Vec::new(),
            blanks: Vec::new(),
            hypotheses: Vec::new(),
            places: Vec::new(),
            met: Vec::new(),
            under_a_motive: None,
            copied: Vec::new(),
            case_of: None,
            tally: Rc::default(),
        }
    }

    /// Notes that the clause goes to every case of the split at `slot` (4.6).
    pub(crate) fn is_copied_at(&mut self, slot: Slot) {
        self.copied.push(slot);
        self.tally.was_copied.set(true);
    }

    /// Whether the clause may be alive on another path too. Then to be dropped here does not refuse it (4.9).
    pub(crate) fn is_a_copy(&self) -> bool {
        !self.copied.is_empty()
    }

    /// From now on it counts with `other`, the same clause in another tree.
    pub(crate) fn counts_with(&mut self, other: &Alive<T>) {
        self.tally = other.tally.clone();
    }

    /// The place at which a call of the clause is read for `place` (11.2): beneath a name at which the clause was copied, that name's.
    pub(crate) fn reads_at<'a>(&'a self, place: &'a PatPlace<T>) -> &'a PatPlace<T> {
        let above = (self.places.iter())
            .find(|(above, slot)| self.copied.contains(slot) && rec::at_or_beneath(place, above));
        above.map_or(place, |(above, _)| above)
    }

    /// [`crate::sem::LeafName::catches`], of the name at `slot`.
    pub(crate) fn catches(&self, label: &Label<T>, slot: Slot) -> Option<T::Con> {
        match label.row(slot).parts {
            _ if !self.copied.contains(&slot) => None,
            Parts::Con(c, _) => Some(c),
            _ => self.case_of.map(|(c, _)| c),
        }
    }

    /// [`crate::sem::Leaf::covers`].
    fn covers(&self, label: &Label<T>) -> Covers<T> {
        if !self.is_a_copy() {
            return Vec::new();
        }
        let placed: HashSet<Slot> = self.places.iter().map(|(_, slot)| *slot).collect();
        let solved: HashSet<Slot> = (self.names.iter().map(|(_, slot)| *slot))
            .chain(self.blanks.iter().map(|(_, slot)| *slot))
            .collect();
        let unwritten = (label.columns.iter().enumerate())
            .filter(|(_, slot)| !placed.contains(slot))
            .map(|(k, slot)| (PatPlace::column(k), *slot));
        let written = (self.places.iter().filter(|(_, slot)| solved.contains(slot))).cloned();
        // each slot beneath those, with the position of the one above it
        let mut met: Vec<(PatPlace<T>, Slot, Option<usize>)> = (written.chain(unwritten))
            .map(|(place, slot)| (place, slot, None))
            .collect();
        let (mut wanted, mut next) = (HashSet::new(), 0);
        while let Some((place, slot, _)) = met.get(next).cloned() {
            if self.copied.contains(&slot) {
                let mut up = Some(next);
                while let Some(k) = up.filter(|k| wanted.insert(*k)) {
                    up = met[k].2;
                }
            }
            let parts = label.row(slot).parts.steps();
            for (step, part) in parts.filter(|p| !placed.contains(&p.1)) {
                met.push((place.then(step), part, Some(next)));
            }
            next += 1;
        }
        let mut covers: Vec<_> = (met.into_iter().enumerate())
            .filter(|(k, _)| wanted.contains(k))
            .map(|(_, (place, slot, _))| match label.row(slot).parts {
                Parts::Con(c, _) => (place, Some(c)),
                _ => (place, None),
            })
            .collect();
        if let Some((c, written)) = self.case_of {
            for (place, _) in &mut covers {
                let field = PatStep::Con(c, place.column);
                place.path = [field]
                    .into_iter()
                    .chain(place.path.iter().copied())
                    .collect();
                place.column = 0;
            }
            covers.extend((!written).then(|| (PatPlace::column(0), Some(c))));
        }
        covers
    }

    /// The clause has come to its leaf, or to the absurd split that it asks for, at the state `st`. What its left side owes is asked
    /// here, whatever its body is. Returns the names that are calls (12.4), and what the clause covers.
    fn ends<S: Sem<T = T>>(
        &self,
        s: &mut S,
        (f, st): (&Function<T>, &State<T>),
        unserved: &Unserved,
        rule: Rule,
    ) -> Made<S, (Vec<LeafName<T>>, Covers<T>)> {
        // 11.3, 6: a call still in S is refused. Only `unserved.own` is tested: the calls
        // of a pool (11.3) stand in other clauses too, and are refused at their own leaves.
        if !unserved.own.is_empty() {
            return Err(rec::left_at_a_leaf(s, f, st, unserved).into());
        }
        self.tally.ends.set(self.tally.ends.get() + 1);
        let calls = elim::names_that_are_calls(s, f, st, self)?;
        let covers = self.covers(&st.label);
        let takes = s.takes_the_case(self.clause, &covers);
        let at = clause(f, self.clause).at;
        st.asked(takes, s, Asked::new(rule, Premise::Body), &[], at)?;
        Ok((calls, covers))
    }

    /// A new constraint `slot /? pat` (4.2). One whose pattern is a variable or a blank is solved at
    /// once: the variable's slot is `slot`. A `(r → h)` is taken off first: its h, if it names one, goes
    /// to `hypotheses` with `slot`, and r is the pattern constrained (12.4). `place` is where the clause's
    /// text has the pattern.
    pub fn constrain(&mut self, slot: Slot, mut pat: Pat<T>, place: PatPlace<T>) {
        while let Pat::WithHypothesis {
            field, hypothesis, ..
        } = &pat
        {
            self.hypotheses.extend(hypothesis.map(|h| (h, slot)));
            pat = (**field).clone();
        }
        self.places.push((place.clone(), slot));
        match &pat {
            Pat::Variable { name, .. }
            | Pat::Dimension {
                name: Some(name), ..
            } => self.names.push((*name, slot)),
            Pat::Blank { at, .. } => self.blanks.push((*at, slot)),
            Pat::Dimension { name: None, .. } => {}
            Pat::Con { .. } | Pat::Tuple { .. } => self.open.push((slot, pat, place)),
            Pat::WithHypothesis { .. } => unreachable!("the loop has taken them off"),
        }
    }

    /// The patterns of the unsolved constraints at `slot`. Most often there is at most one; 4.7's rows
    /// 5 and 6 can send a second there (4.6).
    pub fn open_at(&self, slot: Slot) -> impl Iterator<Item = &Pat<T>> {
        self.open
            .iter()
            .filter(move |(at, ..)| *at == slot)
            .map(|(_, pat, _)| pat)
    }

    /// Takes out the unsolved constraints at `slot` whose pattern `which` picks, and gives their
    /// patterns, each with its place in the text. The tree has now met those places ([`Alive::met`]).
    pub(crate) fn take(
        &mut self,
        slot: Slot,
        which: impl Fn(&Pat<T>) -> bool,
    ) -> Vec<(Pat<T>, PatPlace<T>)> {
        let (taken, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.open)
            .into_iter()
            .partition(|(at, pat, _)| *at == slot && which(pat));
        self.open = kept;
        self.met
            .extend(taken.iter().map(|(.., place)| place.clone()));
        taken
            .into_iter()
            .map(|(_, pat, place)| (pat, place))
            .collect()
    }

    /// 8.1; 4.7, row 1: its tuples and record's patterns at `slot` hand their parts to the slots of the components.
    pub(crate) fn hand_on_the_parts(&mut self, label: &Label<T>, slot: Slot) {
        for (pat, place) in self.take(slot, is_tuple) {
            if let Pat::Tuple { parts, labels, at } = &pat {
                for (step, component) in label.row(slot).parts.steps() {
                    let part = (labels.part_or_rest(parts, step)).expect("it fits the type (8.1)");
                    let part = part.cloned().unwrap_or(Pat::blank(*at));
                    self.constrain(component, part, place.then(step));
                }
            }
        }
    }

    /// 4.7, row 5: the constructor patterns at `slot` go on to `own`, the own slot of the variable that
    /// `slot`'s value IS. They are not taken yet: the split of that variable takes them.
    pub(crate) fn send_on(&mut self, slot: Slot, own: Slot) {
        let (sent, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.open)
            .into_iter()
            .partition(|(at, pat, _)| *at == slot && is_con(pat));
        self.open = kept;
        self.open
            .extend(sent.into_iter().map(|(_, pat, place)| (own, pat, place)));
    }
}

pub(crate) fn is_con<T: Types>(pat: &Pat<T>) -> bool {
    matches!(pat, Pat::Con { .. })
}

pub(crate) fn is_tuple<T: Types>(pat: &Pat<T>) -> bool {
    matches!(pat, Pat::Tuple { .. })
}

/// The tuple of no part (8.1).
pub(crate) fn has_no_part<T: Types>(pat: &Pat<T>) -> bool {
    matches!(pat, Pat::Tuple { parts, .. } if parts.is_empty() && !is_labeled(pat))
}

/// A record's pattern (8.1).
pub(crate) fn is_labeled<T: Types>(pat: &Pat<T>) -> bool {
    matches!(pat, Pat::Tuple { labels, .. } if labels.written().is_some())
}

/// The span of the first pattern that `which` picks among the clauses' unsolved constraints at
/// `slot`: the text by which a node or a refusal at that slot is named.
fn first_at<T: Types>(
    alive: &[Alive<T>],
    slot: Slot,
    which: impl Fn(&Pat<T>) -> bool,
) -> Option<T::At> {
    alive
        .iter()
        .flat_map(|a| a.open_at(slot))
        .find(|pat| which(pat))
        .map(Pat::at)
}

/// The clause of that number.
pub(crate) fn clause<T: Types>(f: &Function<T>, id: ClauseId) -> &Clause<T> {
    f.clauses
        .iter()
        .find(|c| c.id == id)
        .expect("a clause alive is one of the function's clauses")
}

/// A clause as a refusal names it.
fn clause_at<T: Types>(f: &Function<T>, id: ClauseId) -> ClauseAt<T> {
    ClauseAt {
        id,
        at: clause(f, id).at,
    }
}

/// That the match has lost no clause. It is asked of `root`, the clauses as they stood at the root, once the tree is made.
