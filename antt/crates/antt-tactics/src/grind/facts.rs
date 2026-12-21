// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The facts of a case: what each brings, when records are opened, and how a proof at hand is found.

use super::list::Listed;
use super::proof::{Of, P, Pf, Under, V};
use super::says::{Says, St, Statement};
use super::search::Goal;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::trail::{Lists, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use crate::omega::kit::K;
use antt_values::cube::FIELDS;
use antt_values::{Entry, Map, Name, RecId, Set, Sort, Tag, Val, View};

/// The most records at hand in one case.
const RECORDS: u64 = 25_000;
/// The most records of data that a case opens.
const DATA: usize = 64;
/// The steps in which to tell whether a record is large or two types convert; more for types of one text, or a part of the goal.
const A_LOOK: u64 = 2_000;
const CONVERTS: u64 = 20_000;
/// So many facts of the goal's shape are held against it by their parts.
const ALIKE: usize = 8;
/// A *chain* is a record that opens a field which is a record again. So many links of it are near.
const NEAR: u32 = 4;
/// Opening a record counts as so much work for each new term, and as so much at most.
const A_TERM: u64 = 300;
const A_RECORD: u64 = 1_000;
/// The work at which the goal is first attempted on part of a chain; the steps and splits of an attempt; the steps of all that fail.
const FIRST_ATTEMPT: u64 = 100_000;
const AN_ATTEMPT: u64 = 40_000;
const FEW_SPLITS: u64 = 6;
const ALL_ATTEMPTS: u64 = 240_000;

/// How chains of records are read.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Chains {
    #[default]
    ByLayers,
    /// an opened field is read with its record
    Whole,
    /// the same, and far down the chain the other fields wait
    Near,
}

/// The attempts on part of a chain.
#[derive(Default)]
pub struct Chain {
    toll: u64,
    attempts: u32,
    lost: u64,
    /// the text's records at any depth, how many have been gone through, and their fields by the shapes of their types
    records: Vec<Fact>,
    walked: usize,
    fields: Map<(u8, u32), Vec<Fact>>,
    /// the answers of `is_large`
    large: Map<Val, bool>,
}

/// The steps within which a hypothesis is read at once.
const QUICK: u64 = 30_000;
/// How often functions are taken at the goal's variables ahead of the splits.
const EARLY: u64 = 32;
/// With how many types that are written otherwise a type is compared.
const WRITINGS: usize = 12;

undone! {
    pub struct Facts {
        /// hypotheses that were not read within `QUICK`, and how many of them have come in since
        slow: Stack<Fact>,
        waited: Number,
        /// how often a function was taken at a variable of the goal
        at_variables: Number,
        /// all that the case knows, in order
        pub all: Stack<Fact>,
        /// the sums among them
        pub sums: Stack<(St, P)>,
        /// the functions among them, which premises.rs and keys.rs take up
        pub functions: Stack<Fact>,
        /// those that are terms of the text and bind a variable
        of_the_text: Once<P>,
        /// the records among them, and how many have been opened
        records: Stack<Fact>,
        pub opened: Number,
        /// how far they have been gone through for those that the goal binds
        goals_opened: Number,
        /// for a field that its record opens: how many such fields lead to it; the records that were opened ahead of their layer
        links: Table<P, u32>,
        in_place: Once<P>,
        /// the declared records that are keys, and the types at hand of those that are not
        keyed: Once<RecId>,
        named: Lists<RecId, St>,
        /// those of the latter that package laws or have a private field, and how many of these are in sight
        predicates: Stack<St>,
        predicates_seen: Number,
        /// records that state nothing, which are opened once data is asked for
        data: Stack<Fact>,
        data_opened: Number,
        /// the records that wait until nothing else helps
        large: Stack<Fact>,
        pub large_opened: Number,
        /// the first proof of each statement, and of each type as a term
        by_statement: Table<St, P>,
        by_type: Table<N, Fact>,
        /// how many facts are sorted by shape; for each shape, how many have their types in the graph
        typed: Number,
        by_shape: Lists<(u8, u32), Fact>,
        shapes_typed: Table<(u8, u32), usize>,
        /// how many joins have been looked at, and the stuck types whose proofs were read at what they compute to
        joins: Number,
        read_anew: Once<N>,
        /// how many terms in sight have been looked at; the calls in constructors' fields and those that are projected, and how many
        /// of each are facts
        looked_at: Number,
        calls: [Once<N>; 2],
        calls_known: [Number; 2],
        /// which function was taken at which of the goal's variables
        taken: Once<(P, V)>,
        /// the functions that were asked whether their ends drop the argument
        dropped: Once<P>,
        /// for what a function gave at such a variable, the first variable at which it is taken in turn
        taken_from: Table<P, usize>,
    }
}

#[derive(Clone, Copy)]
pub struct Fact {
    pub says: St,
    pub by: P,
    pub from: From,
}

/// Where a fact comes from.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum From {
    /// by its place in `Call::list`
    List(u32),
    /// a variable in reach, by its level, or a field of one
    Reach(u32),
    /// a field of a large record, by the level of that variable
    Large(u32),
    Goal,
    Case,
    Instance,
}

impl Search<'_, '_, '_> {
    /// Takes in the entries that are facts, then the variables in reach, the last bound first.
    pub fn know_the_text(&mut self) -> Try {
        let (call, cx) = (self.call, self.call.cx);
        for (k, it) in (0..).zip(&call.list) {
            let f = &it.function;
            let whole = !(it.is_a_lemma || it.bare && it.filled.is_some());
            let whole = whole.then(|| self.tc.at_level_0(cx, (f.term, f.ty), &f.levels));
            for (term, ty) in whole.into_iter().chain(it.filled) {
                let (says, by) = (self.stated(ty), self.pf(Pf::Tm(term), Of::Type(ty)));
                // (a lemma ends in a statement, also one whose variables are all looked up)
                if !(it.bare && it.filled.is_some() && self.says(says) == Says::Data) {
                    self.know(says, by, From::List(k))?;
                }
            }
        }
        let listed = |it: &Listed| {
            self.tc
                .m
                .terms
                .var(it.function.term)
                .map(|x| cx.depth - 1 - x)
        };
        let listed = Set::from_iter(call.list.iter().filter_map(listed));
        for l in (self.tc.reach.clone().into_iter().rev()).filter(|&l| l < cx.depth) {
            let a_term = matches!(self.tc.m.entry_at(cx, l), Entry::Var | Entry::Let);
            if !a_term || !self.tc.in_sight(l) || listed.contains(&l) {
                continue;
            }
            let (ty, x) = (self.tc.m.type_at(cx, l), self.tc.var(cx, l));
            let (says, by) = (self.stated(ty), self.pf(Pf::Tm(x), Of::Type(ty)));
            let an_instance = (self.tc.entries.get(l as usize)).is_some_and(|it| it.instance);
            let (mark, from) = (self.mark(), From::Reach(l));
            let steps = if !self.reads_at_length() {
                QUICK
            } else {
                self.tc.room()
            };
            let read = self.at_a_look(steps, |s| {
                let laws = an_instance && s.says(says) == Says::Record && s.has_operations(ty);
                if !(laws || s.is_large(ty)) {
                    return s.know(says, by, from);
                }
                let from = From::Large(l);
                if !laws && s.tells_of_the_goal(says, l) {
                    return s.know(says, by, from);
                }
                s.facts.large.push(Fact { says, by, from });
                Ok(())
            });
            if read.transpose()?.is_none() {
                self.back(&mark);
                // (no count may decide which value is chosen)
                match !self.reads_at_length() {
                    true => self.facts.slow.push(Fact { says, by, from }),
                    false => self.know(says, by, from)?,
                }
            } else if self.clashes_at_sight() {
                break;
            }
        }
        Ok(())
    }

    /// Takes in the next hypothesis that is slow to read, once the rest has nothing to add and before lemmas are taken at terms.
    pub fn know_what_is_slow(&mut self) -> Try<bool> {
        let Some(&it) = self.facts.slow.get(self.facts.waited.at()) else {
            return Ok(false);
        };
        self.facts.waited.0 += 1;
        let brought = Brought {
            by_the_text: true,
            ..Default::default()
        };
        let outer = std::mem::replace(&mut self.terms.brought, brought);
        self.know(it.says, it.by, it.from)?;
        self.terms.brought = outer;
        Ok(true)
    }

    pub fn in_type_0(&mut self, ty: Val) -> bool {
        let zero = self.tc.m.level_nat(0);
        self.tc.m.sort_of(self.cx.depth, ty) == Sort::Kan(zero)
    }

    /// It lies in `Type 0` where all level parameters are 0, so it holds no type.
    fn is_low(&mut self, ty: Val) -> bool {
        let (sort, terms) = (self.tc.m.sort_of(self.cx.depth, ty), self.tc.m.terms);
        matches!(sort, Sort::Kan(l) if terms.level_constant(l) == 0 && terms.level_pairs(l).all(|it| it.1 == 0))
    }

    /// A record above `Type 0` with a field that is a function or another such record.
    fn has_operations(&mut self, ty: Val) -> bool {
        let head = self.force(ty);
        !self.in_type_0(head)
            && (self.each_entry(head, FIELDS).into_iter()).any(|field| {
                let field = self.force(field);
                field.tag() == antt_values::Tag::Pi
                    || self.is_a_record(field) && !self.in_type_0(field)
            })
    }

    /// The goal names the variable, which is a link of a chain of records that open the one before, or any record for `grind_qf`, which
    /// takes no laws. It does not wait, though its laws do.
    fn tells_of_the_goal(&mut self, it: St, level: u32) -> bool {
        let (head, cx) = (self.former(it), self.call.cx);
        let View::Record(r, ..) = self.view(head) else {
            return false;
        };
        let fields = self.tc.m.tele(head, FIELDS).len() as u32;
        (self.ground || (0..fields).any(|k| self.tc.looks_through(r, k))) && {
            let (goal, x) = (self.tc.m.quote(cx, self.call.goal), cx.depth - 1 - level);
            self.tc.m.terms.mentions(goal, x, x + 1)
        }
    }

    /// For a goal in `Type 0`: a record above it, unless it is low, only lifts one field, or its fields up there end in stuck types
    /// or in records that are lifted. In doubt it is large.
    fn is_large(&mut self, ty: Val) -> bool {
        let is_a_record = |s: &Self, head| s.is_a_record(head);
        let head = self.force(ty);
        if !is_a_record(self, head) || self.in_type_0(head) || !self.in_type_0(self.call.goal) {
            return false;
        } else if self.how.means.lifted_wait {
            return true;
        } else if let Some(&known) = self.chain.large.get(&head) {
            return known;
        }
        let look = |s: &mut Self| {
            let mut todo = Vec::from_iter((!s.is_low(head)).then_some(head));
            while let Some(record) = todo.pop() {
                let mut fields = s.each_entry(record, FIELDS);
                let several = fields.len() > 1;
                fields.retain(|&it| !s.is_low(it));
                if several && fields.is_empty() && record == head {
                    return true;
                }
                for field in fields {
                    let mut end = s.force(field);
                    while let Some((dom, pi)) = s.tc.term_pi(end).filter(|it| s.is_low(it.0)) {
                        end = s.end_at_a_variable(pi, dom);
                        end = s.force(end);
                    }
                    if is_a_record(s, end) {
                        todo.push(end);
                    } else if !end.neutral() {
                        return true;
                    }
                }
            }
            false
        };
        let began = self.steps();
        let is = self.at_a_look(A_LOOK, look);
        let took = self.steps() - began;
        self.tc.gives_back(took);
        self.until += took;
        self.met.lifted |= is == Some(false);
        self.chain.large.insert(head, is != Some(false));
        is != Some(false)
    }

    /// Takes in a fact, by what it says.
    pub fn know(&mut self, says: St, by: P, from: From) -> Try {
        self.probe();
        self.has_steps()?;
        if self.how.means.determined && self.is_open(says) {
            if let Says::Each | Says::Record = self.says(says) {
                self.facts.records.push(Fact { says, by, from });
            }
            return Ok(());
        }
        let (it, first) = (Fact { says, by, from }, self.first_to_say(says));
        let said = self.says(says);
        // (two hypotheses of one type may give two values)
        let another = said == Says::ForAll
            && matches!(self.proofs.row(by).is, Pf::Tm(_))
            && self.facts.of_the_text.insert(by);
        if self.facts.by_statement.get(&first).is_none() {
            self.facts.by_statement.insert(first, by);
        } else if !(another
            || matches!(
                said,
                Says::Record | Says::Sum | Says::Data | Says::Opaque | Says::Implies(..)
            )
            || said == Says::Each && self.holds_a_value_with_facts(says))
        {
            return Ok(());
        }
        self.toil(4);
        self.facts.all.push(it);
        match said {
            Says::Le(a, b) => {
                self.see_statement(says);
                self.know_an_order(a, b, by);
            }
            Says::Eq(a, b) => {
                self.see_statement(says);
                let path = self.as_path(by, a, b);
                self.join(path);
            }
            Says::Empty => {
                let empty = self.former(says);
                self.clashes(by, empty);
            }
            Says::Implies(premise, end) if self.is_bottom(end) => match self.says(premise) {
                Says::Le(a, b) => {
                    let (above, sides) = (self.suc(b), [self.term(a), self.term(b), by]);
                    let less = self.order(above, a);
                    let by = self.by(K::NotLe, &sides, Of::Type(self.ty(less)));
                    self.know(less, by, from)?;
                }
                Says::Eq(a, b) => {
                    self.see_statement(premise);
                    self.apart(a, b, by, self.kit.absurd);
                }
                _ => self.facts.functions.push(it),
            },
            Says::Implies(..) | Says::ForAll => self.facts.functions.push(it),
            Says::Each | Says::Record => {
                if self.is_a_statement(says)? {
                    self.note_its_name(says);
                    self.facts.records.push(it);
                } else {
                    self.facts.data.push(it);
                }
            }
            Says::Sum => self.facts.sums.push((says, by)),
            Says::Opaque => {
                self.see_statement(says);
                self.file_by_type(it);
                let ty = self.type_term(says);
                self.as_it_has_computed(ty)?;
                if self.truncates(says).is_some() && !self.call.for_search {
                    self.met.wants.proofs = true;
                    self.propositions.truncated.push(it);
                }
            }
            Says::Data | Says::Cube => {}
        }
        Ok(())
    }

    /// Among its fields, or theirs, stands a dependent record, so two elements of this type say different things.
    fn holds_a_value_with_facts(&mut self, whole: St) -> bool {
        let (mut todo, mut left) = (vec![whole], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let head = self.force(self.ty(it));
            match self.is_a_record(head).then(|| self.says(it)) {
                Some(Says::Each) => todo.extend(self.parts(it).iter()),
                Some(Says::Record) => return true,
                _ => {}
            }
        }
        false
    }

    /// A new variable of this type, which is a fact.
    pub fn assume(&mut self, place: Under, name: Name, ty: Val, from: From) -> Try<(V, Val)> {
        let (x, value) = self.bind(place, name, ty);
        let (says, by) = (self.stated(ty), self.variable(x));
        self.know(says, by, from).map(|()| (x, value))
    }

    /// The type of a declared record at hand comes into sight once a key asks for it; that of a predicate also at a dead end.
    fn note_its_name(&mut self, it: St) {
        let head = self.former(it);
        let View::Record(r, ..) = self.view(head) else {
            return;
        };
        if self.facts.keyed.contains(&r) {
            return self.see_the_name(it);
        }
        self.facts.named.push(r, it);
        if self.predicate(it).is_some() || self.has_a_private_field(head) {
            self.facts.predicates.push(it);
        }
    }

    /// A key is a type of this record, so the types at hand come into sight.
    pub fn note_a_key(&mut self, r: RecId) {
        if self.facts.keyed.insert(r) {
            for it in self.facts.named.get(&r).to_vec() {
                self.see_the_name(it);
            }
        }
    }

    /// Files the fact under its type as a term, by which `at_hand` finds it.
    fn file_by_type(&mut self, it: Fact) {
        let n = self.type_term(it.says);
        self.add(n);
        if self.facts.by_type.get(&n).is_none() {
            self.facts.by_type.insert(n, it);
        }
    }

    pub fn is_a_former(&self, n: N) -> bool {
        use Head::*;
        matches!(
            self.head(n),
            Data(..) | Record(..) | Path | Type(_) | Code(self::Code::Pi | self::Code::RecTy, _)
        )
    }

    /// Takes in what new terms in sight and joined classes mean for the facts. Whether a fact was added.
    pub fn take_in_what_is_new(&mut self) -> Try<bool> {
        let before = self.facts.all.len();
        while let Some(&n) = self.equal.seen.get(self.facts.looked_at.at()) {
            self.facts.looked_at.0 += 1;
            if let head @ (Head::Proj(_) | Head::Con(_)) = self.head(n) {
                for k in 0..self.fields(n).len() {
                    let (call, projected) = (self.kid(n, k), matches!(head, Head::Proj(_)));
                    if matches!(self.head(call), Head::App | Head::Const(..)) {
                        self.facts.calls[usize::from(projected)].insert(call);
                    }
                }
            }
        }
        while let Some(&(_, root)) = self.equal.joined.get(self.facts.joins.at()) {
            self.facts.joins.0 += 1;
            if self.form(root).is_some_and(|it| self.is_a_former(it)) {
                for n in self.class(root) {
                    self.toil(1);
                    self.as_it_has_computed(n)?;
                }
            }
        }
        Ok(self.facts.all.len() > before)
    }

    /// Reads the fact at this stuck type anew, at the type former that is known equal to it.
    fn as_it_has_computed(&mut self, n: N) -> Try {
        if let Some(&it) = self.facts.by_type.get(&n)
            && !self.is_a_former(n)
            && let Some(form) = self.form(n).filter(|&it| self.is_a_former(it))
            && self.facts.read_anew.insert(n)
        {
            let (path, ty) = (self.explain(n, form), self.shown(form));
            let (says, by) = (self.stated(ty), self.moved(path, it.by, ty));
            self.know(says, by, it.from)?;
        }
        Ok(())
    }

    /// A fact that says just this.
    pub fn known(&mut self, it: St) -> Option<P> {
        let first = self.first_to_say(it);
        self.facts.by_statement.get(&first).copied()
    }

