// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What counts as a lemma, and when it comes into use. chosen.rs chooses its keys, matching.rs fits them to terms, levels.rs makes
//! the instances, and instances.rs says where and how often.

use super::facts::{Fact, From};
use super::proof::{P, Pf};
use super::says::{Says, St};
use super::terms::{Head, N};
use super::told::Count;
use super::trail::kept;
use super::trail::{Flag, Number, Once, Row, Stack, Table, undone};
use super::{Search, Try};
use crate::matcher::{Key as Named, Var};
use antt_values::{BitSet, Level, Levels, Map, Val, View};
use std::rc::Rc;

/// A function of more arguments is no lemma.
const ARGUMENTS: usize = 256;
/// For each so many functions at hand that have come into use, one more implication shares a turn.
const ONE_BY_ONE: u64 = 8;

undone! {
    pub struct InUse {
        /// in the order in which they came into use
        pub all: Stack<Rc<Lemma>>,
        listed: Flag,
        /// How many functions at hand have been met. Those that wait for their turn form a stack: `top` and, for each, the one `below`,
        /// as places plus one.
        met: Number,
        top: Number,
        /// how many have come into use
        turns: Number,
        below: Row<u32>,
        /// the types of the functions in use, each with its lemma's number
        stated: Table<(N, usize), u32>,
        /// the implications that came in for a stuck type
        came_in: Once<P>,
        pub(super) asked: super::asked::Asked,
        pub(super) anew: super::anew::InUse,
    }
}

/// A function, read at pattern levels, with a hole for each argument.
pub struct Lemma {
    /// its place among those that the search has read
    pub number: u32,
    /// that of the lemma of which it is another reading, or its own
    pub origin: u32,
    pub of: Source,
    pub ty: Val,
    /// the level parameters that an instance has to choose
    pub levels: Vec<u32>,
    /// the levels that this reading has chosen
    pub(super) fixed: Vec<(u32, Level)>,
    pub args: Vec<Arg>,
    /// the level of the first argument's hole; the others follow in a row
    pub first: u32,
    pub end: St,
    pub keys: Vec<Key>,
    /// it is named in the list, bare
    pub listed: bool,
    /// it is a law of a large record
    pub large: bool,
    /// its keys stand in the fields of the dependent record in which it ends, or in what a truncation holds
    pub(super) inside: bool,
    /// the arguments that are no premises, for the matcher of types
    pub(super) vars: Vec<Var>,
    /// the powers and shifts whose exponents name a variable
    pub(super) powers: Vec<N>,
    /// the arguments in `⦃ ⦄` of which it takes fields, with the types and arguments in `⦃ ⦄` that their types name (anew.rs)
    pub(super) bundles: BitSet,
}

#[derive(Clone, Copy)]
pub enum Source {
    /// by its place in `Call::list`
    List(u32),
    AtHand(P),
}

pub struct Arg {
    pub hole: N,
    pub ty: Val,
    /// set if nothing later depends on it
    pub premise: Option<St>,
    pub in_brackets: bool,
    pub(super) put: Put,
    /// the variables that its type names
    pub(super) names: BitSet,
    /// it is a type, or a family of types
    pub(super) a_type: bool,
}

/// What stands for an argument in another reading of a lemma.
#[derive(Clone, Copy, PartialEq)]
pub enum Put {
    Hole,
    Given(Val),
    /// the successor of the hole
    Successor,
}

/// Another reading of this lemma: at these levels, with this in place of its arguments.
pub type Anew<'l> = (&'l Lemma, Vec<(u32, Level)>, Vec<Put>);

/// The lemma is taken where each call has a term in sight that fits it.
#[derive(Clone, Default)]
pub struct Key {
    /// 1 is in use from the start; 2 to 6 come in with the late means, in order (`keys_up_to`, `has_its_turn`)
    pub stage: u8,
    pub with: With,
    pub calls: Vec<N>,
    /// variables that a premise tells, by their places, each with its value over the others
    pub settled: Vec<(u32, N)>,
    /// a variable that a premise bounds is put at the greatest value of its bound
    pub at_the_greatest: bool,
    /// two numbers that are equal at the values fit a repeated variable, or a number with no variable
    pub by_values: bool,
    /// terms of the lemma, each with the constructor's value that it must be known to be
    pub is: Vec<(N, N)>,
    /// premises that apply a variable which the calls show, and are fitted after them
    pub then: Vec<N>,
    /// it is taken only where the first call's term is known equal to this variable's term
    pub known_equal: Option<N>,
}

/// The means with which a key comes into use.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum With {
    #[default]
    Any,
    WiderFits,
    Proofs,
}

/// How a key has met terms.
pub struct Fit {
    /// for each argument of the lemma, the term that stands for its hole, if the key shows it
    pub terms: Vec<Option<N>>,
    /// for each call of the key, the term that it fits
    pub at: Vec<N>,
}

impl Fit {
    pub fn new(terms: Vec<Option<N>>, at: &[N]) -> Fit {
        let at = at.to_vec();
        Fit { terms, at }
    }
}

/// A function at terms for its variables.
pub struct Instance {
    /// [`Lemma::origin`]
    pub lemma: u32,
    pub head: P,
    pub ty: Val,
    /// none for a premise
    pub terms: Vec<Option<Val>>,
    /// the same as terms of the graph, where they are read
    pub values: Vec<Option<N>>,
    /// a second instance at a fit, which only chooses other levels
    pub for_levels: bool,
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// all that were read, by number
    pub read: Vec<Rc<Lemma>>,
    /// by place in the list, and by proof
    listed: Map<u32, Option<Rc<Lemma>>>,
    at_hand: Map<P, Option<Rc<Lemma>>>,
    /// for a function that states what another does: that one
    repeats: Map<u32, u32>,
    /// other readings, by the lemma and the types or the place of the successor
    pub(super) anew: Map<(u32, Vec<N>), Option<Rc<Lemma>>>,
    /// whether the first types have instances
    pub(super) found: Map<(u32, Vec<N>), bool>,
    /// applications by the top of their argument's type, and all that have been looked at for it
    pub(super) by_argument: Map<Option<super::matching::Top>, Vec<N>>,
    pub(super) filed: antt_values::Set<N>,
    /// the end of a law at a new variable
    pub(super) ends: Map<St, St>,
    pub(super) spent_anew: u64,
    pub(super) at_levels: Map<(u32, Levels), Option<(P, Val)>>,
}

impl Arg {
    pub fn is_a_variable(&self) -> bool {
        self.premise.is_none() && !matches!(self.put, Put::Given(_))
    }
}

impl Lemma {
    pub fn variables(&self) -> impl Iterator<Item = usize> {
        (0..self.args.len()).filter(|&k| self.args[k].is_a_variable())
    }

    pub fn premises(&self) -> impl Iterator<Item = St> {
        self.args.iter().filter_map(|it| it.premise)
    }
}

impl Search<'_, '_, '_> {
    /// The listed lemmas come into use at the first call; later calls look for keys inside their ends. Whether that brings anything.
    pub fn read_the_list(&mut self) -> Try<bool> {
        if std::mem::replace(&mut self.lemmas.listed.0, true) {
            return self.for_their_insides();
        }
        let (call, mut some) = (self.call, false);
        for k in (0..call.list.len() as u32).filter(|&k| call.list[k as usize].bare && !call.ground)
        {
            self.has_steps()?;
            if let Some(it) = self.listed(k)? {
                some |= self.comes_into_use(it, From::List(k))?;
            }
        }
        Ok(some)
    }

    /// The entry as a lemma.
    pub fn listed(&mut self, k: u32) -> Try<Option<Rc<Lemma>>> {
        Ok(kept!(self.of_lemmas.listed, k, {
            let entry = &self.call.list[k as usize];
            let f = &entry.function;
            self.lemma(
                Source::List(k),
                f.ty,
                (&f.in_brackets, &f.levels),
                [entry.bare, false, false],
                None,
            )?
        }))
    }

    /// The function at hand as a lemma.
    pub fn as_a_lemma(&mut self, it: Fact) -> Try<Option<Rc<Lemma>>> {
        if let (From::List(k), &Pf::Tm(term)) = (it.from, &self.proofs.row(it.by).is)
            && self.call.list[k as usize]
                .filled
                .is_none_or(|it| it.0 != term)
        {
            return self.listed(k);
        }
        let ty = self.ty(it.says);
        let known = self.of_lemmas.at_hand.get(&it.by);
        if let Some(known) = known.filter(|it| it.as_ref().is_none_or(|it| it.ty == ty)) {
            return Ok(known.clone());
        }
        let large = matches!(it.from, From::Large(_));
        let read = self.lemma(
            Source::AtHand(it.by),
            ty,
            (&[], &[]),
            [false, large, false],
            None,
        )?;
        self.of_lemmas.at_hand.insert(it.by, read.clone());
        Ok(read)
    }

    /// Whether the search has the means with which the key comes into use. They are noted as wanted.
    pub fn is_in_use(&mut self, with: With) -> bool {
        let (on, wanted) = match with {
            With::Any => return true,
            With::WiderFits => (self.how.means.wide, &mut self.met.wants.wide),
            With::Proofs => (self.how.means.proofs, &mut self.met.wants.proofs),
