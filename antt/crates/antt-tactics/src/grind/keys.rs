

































                            && !super::list::is_named_after(self.tc, self.call.cx, ty, k)
                            && matches!(of, Source::List(_))
                            && named
                        !listed
                        self.an_implication(it)?;
                    (!named || drops && self.tc.nothing_depends_on_it(self.cx, pi)).then_some(says);
                    // (an argument that a listed term leaves blank, and that only a redex names)
                    _ => false,
                    end = rest;
                    if self.lemmas.came_in.insert(it.by) {
                    Says::Data => {
                    Says::Le(..) | Says::Eq(..) | Says::Opaque => true,
                    self.note_a_key(r);
                    some = true;
                    }
                    }
                (&f.in_brackets, &f.levels),
                .filled
                .is_none_or(|it| it.0 != term)
                [entry.bare, false, false],
                a_type,
                break;
                brings = true;
                end = rest;
                f.ty,
                hole,
                if let Head::Record(r, _) = self.head(call) {
                if self.top(its) == top {
                in_brackets,
                let drops = match self.says(says) {
                let its = self.type_term(end);
                let says = self.stated(dom);
                matches!(self.tc.m.node(end), antt_values::Node::Type(_))
                names,
                None,
                premise =
                premise,
                put,
                Put::Given(v) => v,
                Put::Hole => x,
                Put::Successor => self.tc.m.con_value(self.kit.suc, &[x]),
                return Ok(false);
                return Ok(None);
                self.an_implication(it)?;
                self.cut(Count::Arguments);
                self.lemmas.turns.0 += 1;
                self.of_lemmas.repeats.insert(lemma.number, first);
                self.waits((one.head, one.ty), &one.terms, from, Some(it.origin))?;
                some = true;
                some |= self.comes_into_use(it, From::List(k))?;
                Source::List(k),
                taken = if plain { taken + 1 } else { most };
                ty: dom,
                while let antt_values::Node::Pi(_, rest) = self.tc.m.node(end) {
                }
                }
                }
                };
            && self.call.list[k as usize]
            (&[], &[]),
            (self.lemmas.top.0, self.lemmas.met.0) = (k + 1, k + 1);
            )?
            .collect();
            .filter(|it| it.1.is_a_variable())
            .map(var)
            .zip(&args)
            [false, large, false],
            _ => false,
            args,
            args.push(Arg {
            bundles: BitSet::default(),
            end = self.tc.m.pi_cod(pi, at);
            end,
            first,
            fixed,
            for &call in it.keys.iter().flat_map(|key| &key.calls) {
            for one in self.instances_at(&it, &Key::default(), &fit)? {
            if !(named && a_type) && put == Put::Hole {
            if !is_in && self.takes_its_turn(it)? {
            if end != it.says && self.says(end) == Says::Opaque {
            if let Some(&first) = self.lemmas.stated.get(&stated) {
            if let Some(it) = self.listed(k)? {
            if open.len() == ARGUMENTS {
            if self.is_an_implication(it) {
            if taken == most || taken > 0 && !plain {
            inside,
            it = end;
            it.bundles = self.bundles_of(&it, before);
            it.keys = self.keys_of(&it);
            it.powers = self.powers_in(before);
            key: Named::Rigid(first + k),
            keys,
            large,
            let (hole, in_brackets) = (self.read(x, dom), marks.get(k) == Some(&true));
            let (named, mut premise) = (self.tc.mentions_its_variable(pi), None);
            let (x, put) = (self.tc.rigid(dom).1, *put.unwrap_or(&Put::Hole));
            let a_type = self.is_a_family(dom);
            let at = match put {
            let entry = &self.call.list[k as usize];
            let f = &entry.function;
            let fit = Fit::new(vec![None; it.args.len()], &[]);
            let is_in = k < self.witnesses.implications.0 && plain;
            let it = self.facts.functions[k as usize];
            let mut end = it.says;
            let names = self.holes_of(dom, first);
            let plain = self.is_an_implication(it);
            let put = anew.as_ref().and_then(|it| it.2.get(open.len()));
            let stated = (self.type_term(it.says), lemma.variables().count());
            levels,
            listed,
            None,
            number,
            of,
            open.push((dom, pi, x, put));
            origin,
            own: 0,
            powers: Vec::new(),
            return Ok(false);
            return Ok(false);
            return Ok(known.clone());
            return Ok(None);
            return Ok(None);
            return Ok(true);
            return self.for_their_insides();
            return self.listed(k);
            self.an_implication(it)?;
            self.has_steps()?;
            self.has_steps()?;
            self.has_steps()?;
            self.lemma(
            self.lemmas.all.push(it);
            self.lemmas.below.set(k as u32, self.lemmas.top.0 as u32);
            self.lemmas.stated.insert(stated, lemma.number);
            self.lemmas.top.0 = self.lemmas.below.get(k as u32).into();
            self.terms.brought = brought;
            self.toil(1);
            self.toil(2);
            self.witnesses.implications.0 += 1;
            Source::AtHand(it.by),
            Source::AtHand(p) => self.of_lemmas.at_hand.get(&p),
            Source::List(k) => self.of_lemmas.listed.get(&k),
            ty,
            ty,
            ty: it.ty,
            vars,
            View::Pi(_, mut end) => {
            View::Type(_) => true,
            while let Says::Implies(_, rest) = self.says(end) {
            With::Any => return true,
            With::Proofs => (self.how.means.proofs, &mut self.met.wants.proofs),
            With::WiderFits => (self.how.means.wide, &mut self.met.wants.wide),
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
            });
            };
        !matches!(self.says(it), Says::ForAll | Says::Cube)
        &mut self,
        &self.of_lemmas.read
        (0..self.args.len()).filter(|&k| self.args[k].is_a_variable())
        (marks, levels): (&[bool], &[u32]),
        )?;
        *wanted = true;
        // (after many turns, implications share one, so that idle ones do not cost the square of their number)
        // (where others read the term, that could change a value)
        /// as places plus one.
        /// How many functions at hand have been met. Those that wait for their turn form a stack: `top` and, for each, the one `below`,
        /// how many have come into use
        /// in the order in which they came into use
        /// the implications that came in for a stuck type
        /// the types of the functions in use, each with its lemma's number
        [listed, large, inside]: [bool; 3],
        all as u32 + (self.facts.functions.len() as u64 - self.lemmas.met.0) as u32
        anew: Option<Anew>,
        below: Row<u32>,
        came_in: Once<P>,
        Fit { terms, at }
        for (k, &(dom, pi, x, put)) in open.iter().enumerate() {
        for it in self.facts.functions.so_far() {
        for k in (0..call.list.len() as u32).filter(|&k| call.list[k as usize].bare && !call.ground)
        for k in self.lemmas.met.0..self.facts.functions.len() as u64 {
        if !self.ground && (self.tc.read_by_others() || self.tc.stands.unfoldable) {
        if !self.ground {
        if !self.ground {
        if !self.is_a_statement(end)? {
        if it.variables().next().is_none() && !it.args.is_empty() {
        if lemma.variables().next().is_some() {
        if let (From::List(k), &Pf::Tm(term)) = (it.from, &self.proofs.row(it.by).is)
        if let Some(known) = known.filter(|it| it.as_ref().is_none_or(|it| it.ty == ty)) {
        if open.is_empty() && levels.is_empty() {
        if self.ground || self.is_an_implication(it) {
        if std::mem::replace(&mut self.lemmas.listed.0, true) {
        let (call, mut some) = (self.call, false);
        let (mut args, before) = (Vec::new(), self.terms.len());
        let (mut open, mut end, first) = (Vec::new(), ty, self.tc.next_rigid());
        let (mut taken, most) = (0, 1 + self.lemmas.turns.0 / ONE_BY_ONE);
        let (on, wanted) = match with {
        let (origin, fixed) = anew.map_or((number, Vec::new()), |it| (it.0.origin, it.1));
        let (top, mut some) = (self.top(ty), false);
        let all = std::iter::successors(Some(self.lemmas.top.0 as u32), below).count() - 1;
        let at = at.to_vec();
        let below = |&k: &u32| Some(self.lemmas.below.get(k.checked_sub(1)?));
        let brought = std::mem::take(&mut self.terms.brought);
        let end = self.stated(end);
        let head = self.force(ty);
        let it = Rc::new(it);
        let keys = Vec::new();
        let known = self.of_lemmas.at_hand.get(&it.by);
        let large = matches!(it.from, From::Large(_));
        let levels = levels.to_vec();
        let mut brings = it.keys.iter().any(|key| key.stage < 3) || self.may_be_asked_for(&it);
        let mut it = Lemma {
        let mut some = false;
        let number = read?.as_ref()?.number;
        let number = self.of_lemmas.read.len() as u32;
        let read = match of {
        let read = self.lemma(
        let Some(lemma) = self.as_a_lemma(it)? else {
        let ty = self.ty(it.says);
        let var = |(k, it): (u32, &Arg)| Var {
        let vars = (0..)
        listed: Flag,
        match self.view(head) {
        matches!(self.says(it.says), Says::Implies(..)) && self.binds_nothing(it.says)
        met: Number,
        of: Source,
        Ok(brings)
        Ok(kept!(self.of_lemmas.listed, k, {
        Ok(read)
        Ok(Some(it))
        Ok(some)
        Ok(some)
        Ok(some)
        Ok(taken > 0)
        on
        pub all: Stack<Rc<Lemma>>,
        pub(super) anew: super::anew::InUse,
        pub(super) asked: super::asked::Asked,
        self.args.iter().filter_map(|it| it.premise)
        self.comes_into_use(lemma, it.from)
        self.of_lemmas.at_hand.insert(it.by, read.clone());
        self.of_lemmas.read.push(it.clone());
        self.owes(all as u64 / 8);
        self.premise.is_none() && !matches!(self.put, Put::Given(_))
        self.terms.brought = brought;
        Some(*self.of_lemmas.repeats.get(&number).unwrap_or(&number))
        stated: Table<(N, usize), u32>,
        top: Number,
        turns: Number,
        ty: Val,
        while let Says::Implies(_, end) = self.says(it) {
        while let Some(&it) = (self.facts.functions).get(self.witnesses.implications.at()) {
        while let Some((dom, pi)) = self.tc.term_pi(end) {
        while let Some(k) = self.lemmas.top.0.checked_sub(1) {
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
        }
        }
        }
        }
        }))
        };
        };
        };
        };
        };
    #[default]
    ) -> Try<Option<Rc<Lemma>>> {
    /// 1 is in use from the start; 2 to 6 come in with the late means, in order (`keys_up_to`, `has_its_turn`)
    /// [`Lemma::origin`]
    /// a second instance at a fit, which only chooses other levels
    /// A universe, or a function type that ends in one, as it is written.
    /// a variable that a premise bounds is put at the greatest value of its bound
    /// After its premises comes no binder.
    /// all that were read, by number
    /// applications by the top of their argument's type, and all that have been looked at for it
    /// Brings the next function at hand into use, the one met last first, or a few implications. Whether there was one.
    /// by its place in `Call::list`
    /// by place in the list, and by proof
    /// for a function that states what another does: that one
    /// for each argument of the lemma, the term that stands for its hole, if the key shows it
    /// for each call of the key, the term that it fits
    /// it is a law of a large record
    /// it is a type, or a family of types
    /// it is named in the list, bare
    /// it is taken only where the first call's term is known equal to this variable's term
    /// its keys stand in the fields of the dependent record in which it ends, or in what a truncation holds
    /// its place among those that the search has read
    /// none for a premise
    /// other readings, by the lemma and the types or the place of the successor
    /// premises that apply a variable which the calls show, and are fitted after them
    /// Reads a function type as a lemma. None if it has no argument or level, too many arguments, or an end that is no statement.
    /// set if nothing later depends on it
    /// terms of the lemma, each with the constructor's value that it must be known to be
    /// that of the lemma of which it is another reading, or its own
    /// the arguments in `⦃ ⦄` of which it takes fields, with the types and arguments in `⦃ ⦄` that their types name (anew.rs)
    /// the arguments that are no premises, for the matcher of types
    /// the end of a law at a new variable
    /// The entry as a lemma.
    /// The function at hand as a lemma.
    /// The implications at hand that end in a stuck type like this one come in. Whether there is one.
    /// the level of the first argument's hole; the others follow in a row
    /// the level parameters that an instance has to choose
    /// the levels that this reading has chosen
    /// The listed lemmas come into use at the first call; later calls look for keys inside their ends. Whether that brings anything.
    /// The number of the lemma that was read from it, or of the one that it repeats.
    /// the powers and shifts whose exponents name a variable
    /// the same as terms of the graph, where they are read
    /// the successor of the hole
    /// the variables that its type names
    /// two numbers that are equal at the values fit a repeated variable, or a number with no variable
    /// variables that a premise tells, by their places, each with its value over the others
    /// Where a record is sought by its name, all implications come in together.
    /// Whether it brings anything before the keys of stage 3.
    /// whether the first types have instances
    /// Whether the search has the means with which the key comes into use. They are noted as wanted.
    Any,
    at_hand: Map<P, Option<Rc<Lemma>>>,
    AtHand(P),
    fn binds_nothing(&mut self, mut it: St) -> bool {
    fn is_an_implication(&mut self, it: Fact) -> bool {
    fn takes_its_turn(&mut self, it: Fact) -> Try<bool> {
    Given(Val),
    Hole,
    List(u32),
    listed: Map<u32, Option<Rc<Lemma>>>,
    Proofs,
    pub args: Vec<Arg>,
    pub at: Vec<N>,
    pub at_the_greatest: bool,
    pub by_values: bool,
    pub calls: Vec<N>,
    pub end: St,
    pub first: u32,
    pub fn all_implications(&mut self) -> Try<bool> {
    pub fn all_lemmas(&self) -> &[Rc<Lemma>] {
    pub fn as_a_lemma(&mut self, it: Fact) -> Try<Option<Rc<Lemma>>> {
    pub fn functions_to_come(&self) -> u32 {
    pub fn implications_into(&mut self, ty: N) -> Try<bool> {
    pub fn is_a_variable(&self) -> bool {
    pub fn is_in_use(&mut self, with: With) -> bool {
    pub fn lemma_of(&self, of: Source) -> Option<u32> {
    pub fn listed(&mut self, k: u32) -> Try<Option<Rc<Lemma>>> {
    pub fn new(terms: Vec<Option<N>>, at: &[N]) -> Fit {
    pub fn one_more_function(&mut self) -> Try<bool> {
    pub fn premises(&self) -> impl Iterator<Item = St> {
    pub fn read_the_list(&mut self) -> Try<bool> {
    pub fn variables(&self) -> impl Iterator<Item = usize> {
    pub for_levels: bool,
    pub head: P,
    pub hole: N,
    pub in_brackets: bool,
    pub is: Vec<(N, N)>,
    pub keys: Vec<Key>,
    pub known_equal: Option<N>,
    pub large: bool,
    pub lemma: u32,
    pub levels: Vec<u32>,
    pub listed: bool,
    pub number: u32,
    pub of: Source,
    pub origin: u32,
    pub premise: Option<St>,
    pub read: Vec<Rc<Lemma>>,
    pub settled: Vec<(u32, N)>,
    pub stage: u8,
    pub struct InUse {
    pub terms: Vec<Option<N>>,
    pub terms: Vec<Option<Val>>,
    pub then: Vec<N>,
    pub ty: Val,
    pub ty: Val,
    pub ty: Val,
    pub values: Vec<Option<N>>,
    pub with: With,
    pub(super) a_type: bool,
    pub(super) anew: Map<(u32, Vec<N>), Option<Rc<Lemma>>>,
    pub(super) at_levels: Map<(u32, Levels), Option<(P, Val)>>,
    pub(super) bundles: BitSet,
    pub(super) by_argument: Map<Option<super::matching::Top>, Vec<N>>,
    pub(super) ends: Map<St, St>,
    pub(super) filed: antt_values::Set<N>,
    pub(super) fixed: Vec<(u32, Level)>,
    pub(super) fn comes_into_use(&mut self, it: Rc<Lemma>, from: From) -> Try<bool> {
    pub(super) fn is_a_family(&mut self, ty: Val) -> bool {
    pub(super) fn lemma(
    pub(super) found: Map<(u32, Vec<N>), bool>,
    pub(super) inside: bool,
    pub(super) names: BitSet,
    pub(super) powers: Vec<N>,
    pub(super) put: Put,
    pub(super) spent_anew: u64,
    pub(super) vars: Vec<Var>,
    repeats: Map<u32, u32>,
    Successor,
    WiderFits,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! the instances, and instances.rs says where and how often.
//! What counts as a lemma, and when it comes into use. chosen.rs chooses its keys, matching.rs fits them to terms, levels.rs makes
/// A function at terms for its variables.
/// A function of more arguments is no lemma.
/// A function, read at pattern levels, with a hole for each argument.
/// Another reading of this lemma: at these levels, with this in place of its arguments.
/// For each so many functions at hand that have come into use, one more implication shares a turn.
/// How a key has met terms.
/// The lemma is taken where each call has a term in sight that fits it.
/// The means with which a key comes into use.
/// What lasts for the search.
/// What stands for an argument in another reading of a lemma.
const ARGUMENTS: usize = 256;
const ONE_BY_ONE: u64 = 8;
impl Arg {
impl Fit {
impl Lemma {
impl Search<'_, '_, '_> {
pub enum Put {
pub enum Source {
pub enum With {
pub struct Arg {
pub struct Fit {
pub struct Instance {
pub struct Kept {
pub struct Key {
pub struct Lemma {
pub type Anew<'l> = (&'l Lemma, Vec<(u32, Level)>, Vec<Put>);
undone! {
use antt_values::{BitSet, Level, Levels, Map, Val, View};
use crate::matcher::{Key as Named, Var};
use std::rc::Rc;
use super::facts::{Fact, From};
use super::proof::{P, Pf};
use super::says::{Says, St};
use super::terms::{Head, N};
use super::told::Count;
use super::trail::kept;
use super::trail::{Flag, Number, Once, Row, Stack, Table, undone};
use super::{Search, Try};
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
