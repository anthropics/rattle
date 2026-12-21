// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The classes of equal terms, closed under congruence, and for each union the reason.

use super::graph::{Graph, Id, Shape};
use antt_values::{Map, Set};
use std::collections::VecDeque;

/// Why two terms were joined.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// the equation of this number, whose sides they are
    By(u32),
    /// they convert
    Computes,
    /// they are built alike of equal parts
    Parts,
}

/// In a signature: the type is left out.
const ANY: u32 = u32::MAX;

#[derive(Clone, Default)]
pub struct Classes {
    /// of each term, the term that names its class
    root: Vec<Id>,
    /// the members of a class, in a ring
    next: Vec<Id>,
    size: Vec<u32>,
    /// of a class, the terms that have a part or their type in it
    uses: Vec<Vec<Id>>,
    /// A term by its shape and the classes of its parts. An entry that names a class which is no more is never asked for.
    signed: Map<Box<[u32]>, Id>,
    /// A forest with an edge for each union, so that two members of a class have one way between them.
    edge: Vec<Option<(Id, Why)>>,
    queue: VecDeque<(Id, Id, Why)>,
    /// the terms of which a part has changed its class, and for each term whether it is among them
    stale: (Vec<Id>, Vec<bool>),
    /// of a class, its constructors' applications, literals and record values
    built: Vec<Vec<Id>>,
    /// pairs that are built alike and do not tell their types, of which a type has not been read, or not to its end
    pub untyped: Vec<[Id; 2]>,
    /// those of them that the laws have related to no other, and how many of these they have held against each other
    apart: Vec<(Vec<Id>, usize)>,
    /// members of the classes in which such terms have met, for the laws
    pub met: VecDeque<Id>,
    /// how many unions were made
    pub unions: u32,
    /// work that has not been charged
    pub work: u64,
}

/// The terms that are one by computing alone: a forest, in which the smaller tree hangs on the root of the larger.
/// A root has the size of its tree, and the shortest term in it.
#[derive(Clone, Default)]
pub struct Forms(Map<Id, Result<Id, (u32, Id)>>);

impl Forms {
    pub fn root(&self, mut n: Id) -> Id {
        while let Some(&Ok(up)) = self.0.get(&n) {
            n = up;
        }
        n
    }

    fn tree(&self, root: Id) -> (u32, Id) {
        let known = self.0.get(&root).and_then(|it| it.err());
        known.unwrap_or((1, root))
    }

    pub fn shortest(&self, n: Id) -> Id {
        self.tree(self.root(n)).1
    }

    pub fn join(&mut self, both: [Id; 2], length: impl Fn(Id) -> u8) {
        let mut both = both.map(|n| self.root(n)).map(|n| (self.tree(n), n));
        both.sort();
        let [((few, a), low), ((more, b), high)] = both;
        let shortest = std::cmp::min_by_key(a, b, |&n| (length(n), n));
        if low != high {
            (self.0).extend([(low, Ok(high)), (high, Err((few + more, shortest)))]);
        }
    }
}

impl Classes {
    /// Every term in a class of its own, but for those that are built alike.
    pub fn of(graph: &Graph) -> Classes {
        let mut it = Classes::default();
        graph.ids().for_each(|n| it.add(graph, n));
        graph.ids().for_each(|n| it.sign(graph, n));
        it
    }

    pub fn add(&mut self, graph: &Graph, n: Id) {
        self.root.push(n);
        self.next.push(n);
        self.size.push(1);
        self.uses.push(Vec::new());
        self.edge.push(None);
        self.stale.1.push(false);
        self.built
            .push(Vec::from_iter(graph.is_built(n).then_some(n)));
        self.apart
            .push((Vec::from_iter(graph.is_built(n).then_some(n)), 0));
    }

    pub fn root(&self, n: Id) -> Id {
        self.root[n.ix()]
    }

    pub fn same(&self, a: Id, b: Id) -> bool {
        self.root(a) == self.root(b)
    }

    /// How many members its class has.
    pub fn size(&self, n: Id) -> u32 {
        self.size[self.root(n).ix()]
    }

    pub fn members(&self, n: Id) -> impl Iterator<Item = Id> {
        std::iter::successors(Some(n), move |it| {
            Some(self.next[it.ix()]).filter(|&it| it != n)
        })
    }

    /// The constructors' applications, literals and record values of its class, the first to come first.
    pub fn built(&self, n: Id) -> &[Id] {
        &self.built[self.root(n).ix()]
    }

    /// Those of them that the laws have related to no other, and how many of these they have held against each other.
    pub fn apart(&mut self, n: Id) -> &mut (Vec<Id>, usize) {
        &mut self.apart[self.root[n.ix()].ix()]
    }

    fn signature(&self, graph: &Graph, n: Id, ty: u32) -> Box<[u32]> {
        let parts = graph.parts(n).iter().map(|&it| self.root(it).0);
        let [form, which] = graph[n].shape.words(graph[n].term);
        [form, which, ty].into_iter().chain(parts).collect()
    }

    /// What two terms share that are built alike of equal parts, at equal types; none if it has no parts, or its type is wanted and not read.
    pub fn likeness(&self, graph: &Graph, n: Id) -> Option<Box<[u32]>> {
