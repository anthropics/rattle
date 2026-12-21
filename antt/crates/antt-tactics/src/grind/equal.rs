// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which terms are equal in the case at hand, and why.
//!
//! Two terms are the *same* if a path joins them at their one type. They are *alike* if they are the same, or have one head over
//! parts that are alike, whatever their types: keys fit by that, and lines.rs looks for a path where it holds.
//!
//! Each join of two classes adds one edge to a forest. The way between two terms never changes once they are joined, and an edge's
//! reason names only terms that were joined before it, so no proof is circular.

use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::Count;
use super::trail::{Lists, Marks, Now, Number, Row, Stack, Table, Undo, undone};
use super::{Search, Stop, Try};
use crate::int::Int;
use antt_values::{ConId, Val};
use std::cell::Cell;
use std::hash::{Hash, Hasher};

/// The count of terms. A case may have twice as many in sight.
pub const TERMS: u64 = 30_000;
/// A search may read so many times that count, with what is not in sight and what closed cases and failed tries have left.
pub const READ: u64 = 8;

/// How many terms computing brings before its first pause.
const PAUSE: u64 = 400;

/// The flags of a term in `Equal::state`.
const ADDED: u8 = 1;
const SEEN: u8 = 2;
const DENIED: u8 = 4;
pub(super) const COMPUTED: u8 = 8;

undone! {
    /// Terms in classes. A row holds a term as its number plus one, and 0 stands for the row's own term.
    pub struct Classes {
        root: Row<u32>,
        /// a ring through the class
        next: Row<u32>,
        /// for a root: how many other terms its class has
        others: Row<u32>,
    }
}

fn or_itself(it: u32, n: N) -> N {
    it.checked_sub(1).map_or(n, N)
}

impl Classes {
    fn root(&self, n: N) -> N {
        or_itself(self.root.get(n.0), n)
    }

    fn all(&self, n: N) -> impl Iterator<Item = N> {
        let next = move |&it: &N| Some(or_itself(self.next.get(it.0), it)).filter(|&it| it != n);
        std::iter::successors(Some(n), next)
    }

    /// The two terms, that of the smaller class first.
    fn smaller_first(&self, a: N, b: N) -> (N, N) {
        let size = |n| self.others.get(self.root(n).0);
        if size(a) > size(b) { (b, a) } else { (a, b) }
    }

    /// The class of the root `gone` enters that of the root `stays`. Gives the terms that have moved.
    fn unite(&mut self, gone: N, stays: N) -> Vec<N> {
        let all = Vec::from_iter(self.all(gone));
        all.iter().for_each(|it| self.root.set(it.0, stays.0 + 1));
        let [x, y] = [gone, stays].map(|it| or_itself(self.next.get(it.0), it).0 + 1);
        self.next.set(gone.0, y);
        self.next.set(stays.0, x);
        let others = self.others.get(stays.0) + all.len() as u32;
        self.others.set(stays.0, others);
        all
    }
}

/// Why two terms are to be joined.
#[derive(Clone, Copy)]
enum Why {
    Given(P),
    /// one head over parts that are the same
    Parts,
    /// The first computes to the second once these terms stand in place of its parts at these positions.
    Computes([Option<(u32, N)>; 2]),
    /// They are the fields at this position of these two values.
    Field(N, N, u32),
    /// They are only alike.
    Alike,
}

pub struct Edge {
    ends: (N, N),
    why: Why,
    proof: Cell<Option<P>>,
}

/// How one term is led to another that is the same.
enum Led {
    /// the edges, each with the term at which it begins
    Way(Vec<(u32, N)>),
    /// by these pairs of parts, each with its position
    Parts(Vec<(u32, N, N, Led)>),
}

impl Led {
    fn edges(&self, into: &mut Vec<u32>) {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Led::Way(way) => into.extend(way.iter().map(|it| it.0)),
                Led::Parts(all) => todo.extend(all.iter().map(|it| &it.3)),
            }
        }
    }
}

/// Marks for a walk up the forest, and the number of the walk.
#[derive(Default)]
pub struct Walked(Vec<u32>, u32);

impl Undo for Walked {
    fn mark(&self, _: &mut Marks) {}
    fn back(&mut self, _: &mut &[u64]) {}
}

undone! {
    pub struct Equal {
        /// the terms in sight, in the order in which they came
        pub seen: Stack<N>,
        /// for each join of two classes: the root that went, and the root that stayed
        pub joined: Stack<(N, N)>,
        /// the same for the classes of terms that are alike
        pub joined_alike: Stack<(N, N)>,
        /// the terms of those classes that went
        pub moved: Stack<N>,
        /// a proof of an empty type, and that type
        pub clash: Now<Option<(P, Val)>>,
        /// pairs that are alike, and were not the same when that was found
        pub unsure: Stack<(N, N)>,
        state: Row<u8>,
        same: Classes,
        alike: Classes,
        /// for a root: the term that shows the form of the class, plus one
        form: Row<u32>,
        /// what is to be joined, and how far that has been done
        edges: Stack<Edge>,
        followed: Number,
        /// for a term: the next toward the root of its tree, plus one, and the edge to it
        up: Row<(u32, u32)>,
        walked: Walked,
        /// the users of a term as a linked list: `used` has its last cell, counted from 1; a cell has a user and the cell before
        used: Row<u32>,
        uses: Stack<(N, u32)>,
        /// likewise, the terms filed under a fingerprint
        filed: Table<u64, u32>,
        files: Stack<(N, u32)>,
        denied: Stack<(N, N, P, Val)>,
        denials: Lists<N, u32>,
        /// terms that may compute by now, and how far these have been looked at
        pub(super) may_compute: Stack<N>,
        pub(super) looked_at: Number,
        /// how many terms computing has brought, and at how many it pauses, so that the goal is tested
        pub(super) computed: Number,
        pause_at: Number,
        /// how many joins and unsure pairs there were when these were last looked at
        rechecked: Number,
    }
}

impl Equal {
    pub fn bytes(&self) -> usize {
        self.edges.len() * 64 + (self.uses.len() + self.files.len() + self.unsure.len()) * 32
    }
}

impl Search<'_, '_, '_> {
    pub(super) fn is(&self, n: N, flag: u8) -> bool {
        self.looks();
        self.equal.state.get(n.0) & flag != 0
    }

    pub(super) fn becomes(&mut self, n: N, flag: u8) {
        let state = self.equal.state.get(n.0);
        self.equal.state.set(n.0, state | flag);
    }

    /// Puts the term and its parts into the graph, where congruence reaches them.
    pub fn add(&mut self, n: N) {
        if self.is(n, ADDED) {
            return;
        }
        let mut todo = vec![(n, false)];
        while let Some((n, ready)) = todo.pop() {
            if self.is(n, ADDED) {
                continue;
            } else if !ready {
                todo.push((n, true));
                let new = self.kids(n).iter().filter(|&&it| !self.is(it, ADDED));
                todo.extend(new.rev().map(|&it| (it, false)));
                continue;
            }
            self.becomes(n, ADDED);
            self.toil(2 + self.kids(n).len() as u64);
            if self.rank(n) > 0 {
                self.equal.form.set(n.0, n.0 + 1);
            }
            for k in 0..self.kids(n).len() {
                let (kid, all) = (self.kid(n, k), &mut self.equal);
                all.uses.push((n, all.used.get(kid.0)));
                all.used.set(kid.0, all.uses.len() as u32);
            }
            self.file(n);
            if let Some(twin) = self.twin(n).filter(|&it| self.is(it, ADDED)) {
                let path = self.converts(n, twin);
                self.queue_join(n, twin, Why::Given(path));
            }
        }
    }

    pub fn is_added(&self, n: N) -> bool {
        self.is(n, ADDED)
    }

    /// Brings the term into sight, with the parts that [`Search::counts`].
    pub fn see(&mut self, n: N) {
        self.add(n);
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if self.is(n, SEEN) {
                continue;
            }
            self.becomes(n, SEEN);
            self.toil(2);
            self.equal.seen.push(n);
            self.look_again(n);
            if let Head::Code(Code::Lam, _) = self.head(n) {
                for it in self.named_in_calls(n) {
                    self.add(it);
                    todo.push(it);
                }
            }
            for k in (0..self.kids(n).len()).rev() {
                if !self.is(self.kid(n, k), SEEN) && self.counts(n, k) {
                    todo.push(self.kid(n, k));
                }
            }
        }
    }

    pub fn is_seen(&self, n: N) -> bool {
        self.is(n, SEEN)
    }

    pub fn root(&self, n: N) -> N {
        self.looks();
        self.equal.same.root(n)
    }

    pub fn same(&self, a: N, b: N) -> bool {
        self.root(a) == self.root(b)
    }

    /// The root among the terms that are alike.
    pub fn root_alike(&self, n: N) -> N {
        self.looks();
        self.equal.alike.root(n)
    }

    pub fn alike(&self, a: N, b: N) -> bool {
        self.root_alike(a) == self.root_alike(b)
    }

    fn paid(&self, all: impl Iterator<Item = N>) -> Vec<N> {
        let all = Vec::from_iter(all);
        self.owes(1 + all.len() as u64 / 2);
        all
    }

    /// The terms that are the same as it, itself first.
    pub fn class(&self, n: N) -> Vec<N> {
        self.paid(self.equal.same.all(n))
    }

    /// No other term is alike.
    pub fn is_alone(&self, n: N) -> bool {
        self.equal.alike.all(n).nth(1).is_none()
    }

    /// No other term is the same as it.
    pub fn has_no_equal(&self, n: N) -> bool {
        self.equal.same.others.get(self.root(n).0) == 0
    }

    pub fn class_alike(&self, n: N) -> Vec<N> {
        self.paid(self.equal.alike.all(n))
    }

    /// The terms in the graph of which this term is a part, once for each place; the last added first.
    pub fn users_of(&self, n: N) -> impl Iterator<Item = N> {
        let cell = |k: u32| Some(self.equal.uses[k.checked_sub(1)? as usize]);
        std::iter::successors(cell(self.equal.used.get(n.0)), move |it| cell(it.1)).map(|it| it.0)
    }

    /// The terms in the graph of which a term of this class is a part.
    pub fn users(&self, n: N) -> Vec<N> {
        let all = self.class(n).into_iter();
        self.paid(all.flat_map(|it| self.users_of(it)))
    }

    /// How well it shows the form of its class; 0 if not at all.
    fn rank(&self, n: N) -> u8 {
        match self.head(n) {
            Head::Num(_) => 2,
            Head::Suc | Head::Lit(_) | Head::Con(_) | Head::Rec(_) => 1,
            Head::Data(..) | Head::Record(..) | Head::Path | Head::Type(_) => 1,
            Head::Code(..) => 1,
            _ => u8::from(self.node(n).val.tag() == antt_values::Tag::Lam),
        }
    }

    /// The term of the class that shows its form: a numeral if any; else `suc`, a constructor, literal, record, code or type former.
    pub fn form(&self, n: N) -> Option<N> {
        let it = self.equal.form.get(self.root(n).0).checked_sub(1).map(N);
        it.or_else(|| (self.rank(n) > 0).then_some(n))
    }

    fn queue_join(&mut self, a: N, b: N, why: Why) {
        let (ends, proof) = ((a, b), Cell::new(None));
        self.equal.edges.push(Edge { ends, why, proof });
    }

    /// Has [`Search::follow`] join the ends of the path.
    pub fn join(&mut self, path: P) {
        let (a, b) = self.ends_of(path);
        self.add(a);
        self.add(b);
        self.queue_join(a, b, Why::Given(path));
    }

    /// An equation waits to be followed.
    pub fn has_to_follow(&self) -> bool {
        self.equal.followed.at() < self.equal.edges.len()
    }

    /// `n` computes to `to` once these terms, each the same as the part at that position, stand in place of the parts.
    pub(super) fn computes(&mut self, n: N, by: [Option<(u32, N)>; 2], to: N) {
        self.queue_join(n, to, Why::Computes(by));
    }

    /// Joins them as alike only: no path is known between them, and their types may differ.
    pub(super) fn join_alike(&mut self, a: N, b: N) {
        self.queue_join(a, b, Why::Alike);
    }

    /// `no` is a function from `a ≡ b` to the empty type `empty`, so the case is closed once the two are the same.
    pub fn apart(&mut self, a: N, b: N, no: P, empty: Val) {
        let k = self.equal.denied.len() as u32;
        self.equal.denied.push((a, b, no, empty));
        for n in [a, b] {
            self.add(n);
            self.becomes(n, DENIED);
            self.equal.denials.push(n, k);
        }
        self.does_it_clash(k);
    }

    fn does_it_clash(&mut self, k: u32) {
        let (a, b, no, empty) = self.equal.denied[k as usize];
        if self.same(a, b) && self.clash().is_none() {
            let path = self.explain(a, b);
            let it = self.app(no, &[path], Of::Type(empty));
            self.clashes(it, empty);
        }
    }

    /// The denied equations of the case.
    pub fn denied(&self) -> &[(N, N, P, Val)] {
        &self.equal.denied
    }

    pub fn clashes(&mut self, p: P, empty: Val) {
        if self.equal.clash.get().is_none() {
            self.equal.clash.set(Some((p, empty)));
        }
    }

    pub fn clash(&self) -> Option<(P, Val)> {
        *self.equal.clash.get()
    }

    /// Follows equations, constructors and computation, to their end, a clash or a pause (`has_paused`).
    pub fn follow(&mut self) -> Try {
        self.follow_until(None)
    }

    /// The same, but no further than until these two are the same.
    pub fn follow_until(&mut self, wanted: Option<(N, N)>) -> Try {
        self.computed.began = self.equal.computed;
        while self.clash().is_none() && !wanted.is_some_and(|(a, b)| self.same(a, b)) {
            let read = self.terms.counted / READ;
            if read.max(self.equal.seen.len() as u64 / 2) > self.most(TERMS) {
                self.broken.at(Count::Terms);
                return Err(Stop::Count(Count::Terms));
            }
            let all = &mut self.equal;
            if all.followed.at() < all.edges.len() {
                all.followed.0 += 1;
                let edge = all.followed.0 as u32 - 1;
                self.go_along(edge);
            } else if let Some(&n) = all.may_compute.get(all.looked_at.at()) {
                if all.computed.0 > all.pause_at.0.max(PAUSE) {
                    break;
                }
                self.equal.looked_at.0 += 1;
                self.has_steps()?;
                self.compute(n)?;
            } else if !self.recheck()? {
                break;
            }
        }
        Ok(())
    }

    /// Whether computing has paused; it then goes on until it has brought twice as many terms.
