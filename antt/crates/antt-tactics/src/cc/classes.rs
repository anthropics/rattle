




























                    .filter(|n| !std::mem::replace(&mut is[n.ix()], true)),
                    break;
                .entry(self.signature(graph, n, ty.0))
                .or_insert(n);
                .signed
                continue;
                if member == old {
                it => it.0.extend(apart.0),
                it if it.0.is_empty() => *it = apart,
                member = self.next[member.ix()];
                self.met.push_back(new);
                self.root[member.ix()] = new;
                self.sign_anew(graph, n);
                self.stale.1[n.ix()] = false;
                self.uses[class].push(n);
                uses.iter()
                }
            (at, on) = (up, Some((at, why)));
            (self.0).extend([(low, Ok(high)), (high, Err((few + more, shortest)))]);
            );
            .chain(back)
            .chain(forth)
            .collect()
            .entry(self.signature(graph, n, ANY))
            .into_iter()
            .last()
            .map_or(b, |it| self.edge[it.ix()].expect("one class").0);
            .or_insert(n);
            .push((Vec::from_iter(graph.is_built(n).then_some(n)), 0));
            .push(Vec::from_iter(graph.is_built(n).then_some(n)));
            .signed
            all.extend(
            false => self.root(graph[n].of?).0,
            for n in std::mem::take(&mut self.stale.0) {
            if !(self.built[new.ix()].is_empty() || built.is_empty()) {
            if self.same(a, b) {
            if self.uses[class].last() != Some(&n) {
            let (a, b) = if smaller { (a, b) } else { (b, a) };
            let (all, is) = &mut self.stale;
            let (old, new) = (self.root(a), self.root(b));
            let apart = std::mem::take(&mut self.apart[old.ix()]);
            let built = std::mem::take(&mut self.built[old.ix()]);
            let class = self.root(part).ix();
            let like = *self
            let mut member = old;
            let smaller = self.size[self.root(a).ix()] <= self.size[self.root(b).ix()];
            let uses = std::mem::take(&mut self.uses[old.ix()]);
            loop {
            match &mut self.apart[new.ix()] {
            n = up;
            return self.join(n, like, Why::Parts);
            return;
            self.built[new.ix()].extend(built);
            self.hang(a, b, why);
            self.join(n, like, Why::Parts);
            self.next.swap(old.ix(), new.ix());
            self.queue.push_back((a, b, why));
            self.size[new.ix()] += self.size[old.ix()];
            self.unions += 1;
            self.unite();
            self.untyped.push([like, n]);
            self.uses[new.ix()].extend(uses);
            self.work += 1 + u64::from(self.size[old.ix()]) / 4;
            self.work += 1;
            self.work += uses.len() as u64 / 4;
            Some(self.next[it.ix()]).filter(|&it| it != n)
            true => ANY,
            true if graph[n].shape == Shape::Whole => return None,
            }
            }
            }
            }
            }
            }
        &mut self.apart[self.root[n.ix()].ix()]
        &self.built[self.root(n).ix()]
        [(a, Why::Computes)]
        [form, which, ty].into_iter().chain(parts).collect()
        both.sort();
        for &part in graph.parts(n).iter().chain(&graph[n].of) {
        graph.ids().for_each(|n| it.add(graph, n));
        graph.ids().for_each(|n| it.sign(graph, n));
        if !self.same(a, b) {
        if it.tells && it.shape == Shape::Whole || graph.parts(n).contains(&Id::NONE) {
        if it.tells {
        if let Some(ty) = types[0] {
        if like != n && (types[0].is_none() || types[0] != types[1]) {
        if low != high {
        it
        known.unwrap_or((1, root))
        let (mut at, mut on) = (a, Some((b, why)));
        let [((few, a), low), ((more, b), high)] = both;
        let [form, which] = graph[n].shape.words(graph[n].term);
        let above = Set::from_iter(up(a));
        let back = back.into_iter().rev().map(|it| (it, why(it)));
        let back = Vec::from_iter(up(b).take_while(|it| !above.contains(it)));
        let class = self.root(graph[n].of.expect("a type")).ix();
        let forth = forth.map(|it| self.edge[it.ix()].expect("an edge"));
        let forth = up(a).take_while(|&it| it != meet);
        let it = &graph[n];
        let known = self.0.get(&root).and_then(|it| it.err());
        let like = *self
        let meet = back
        let mut both = both.map(|n| self.root(n)).map(|n| (self.tree(n), n));
        let mut it = Classes::default();
        let parts = graph.parts(n).iter().map(|&it| self.root(it).0);
        let shortest = std::cmp::min_by_key(a, b, |&n| (length(n), n));
        let ty = match graph[n].tells {
        let types = [n, like].map(|it| graph[it].of.map(|ty| self.root(ty)));
        let up = |n: Id| std::iter::successors(Some(n), |it| Some(self.edge[it.ix()]?.0));
        let why = |n: Id| self.edge[n.ix()].expect("an edge").1;
        n
        self.apart
        self.built
        self.edge.push(None);
        self.next.push(n);
        self.queue.len()
        self.root(a) == self.root(b)
        self.root.push(n);
        self.root[n.ix()]
        self.sign_anew(graph, n);
        self.sign_anew(graph, n);
        self.size.push(1);
        self.size[self.root(n).ix()]
        self.stale.1.push(false);
        self.tree(self.root(n)).1
        self.uses.push(Vec::new());
        self.uses[class].push(n);
        self.work += 1 + graph.parts(n).len() as u64 / 8;
        Some(self.signature(graph, n, ty))
        std::iter::successors(Some(n), move |it| {
        while !self.queue.is_empty() {
        while let Some(&Ok(up)) = self.0.get(&n) {
        while let Some((a, b, why)) = self.queue.pop_front() {
        while let Some((up, why)) = std::mem::replace(&mut self.edge[at.ix()], on) {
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
    /// A forest with an edge for each union, so that two members of a class have one way between them.
    /// A term by its shape and the classes of its parts. An entry that names a class which is no more is never asked for.
    /// Every term in a class of its own, but for those that are built alike.
    /// How many members its class has.
    /// How many unions wait.
    /// how many unions were made
    /// Makes the unions that wait, and those that follow.
    /// members of the classes in which such terms have met, for the laws
    /// of a class, its constructors' applications, literals and record values
    /// of a class, the terms that have a part or their type in it
    /// of each term, the term that names its class
    /// pairs that are built alike and do not tell their types, of which a type has not been read, or not to its end
    /// The constructors' applications, literals and record values of its class, the first to come first.
    /// the equation of this number, whose sides they are
    /// the members of a class, in a ring
    /// the terms of which a part has changed its class, and for each term whether it is among them
    /// The way between two members of a class: the terms on it, each but the first with the reason for the step to it.
    /// they are built alike of equal parts
    /// they convert
    /// those of them that the laws have related to no other, and how many of these they have held against each other
    /// Those of them that the laws have related to no other, and how many of these they have held against each other.
    /// To be called when all parts of the term are there.
    /// To be called when its type has been read.
    /// To be made by [`Classes::close`].
    /// Turns the tree of `a` so that `a` is its root, and hangs it on `b`.
    /// What two terms share that are built alike of equal parts, at equal types; none if it has no parts, or its type is wanted and not read.
    /// work that has not been charged
    apart: Vec<(Vec<Id>, usize)>,
    built: Vec<Vec<Id>>,
    By(u32),
    Computes,
    edge: Vec<Option<(Id, Why)>>,
    fn hang(&mut self, a: Id, b: Id, why: Why) {
    fn sign_anew(&mut self, graph: &Graph, n: Id) {
    fn signature(&self, graph: &Graph, n: Id, ty: u32) -> Box<[u32]> {
    fn tree(&self, root: Id) -> (u32, Id) {
    fn unite(&mut self) {
    next: Vec<Id>,
    Parts,
    pub fn add(&mut self, graph: &Graph, n: Id) {
    pub fn apart(&mut self, n: Id) -> &mut (Vec<Id>, usize) {
    pub fn built(&self, n: Id) -> &[Id] {
    pub fn close(&mut self, graph: &Graph) {
    pub fn join(&mut self, a: Id, b: Id, why: Why) {
    pub fn join(&mut self, both: [Id; 2], length: impl Fn(Id) -> u8) {
    pub fn likeness(&self, graph: &Graph, n: Id) -> Option<Box<[u32]>> {
    pub fn members(&self, n: Id) -> impl Iterator<Item = Id> {
    pub fn of(graph: &Graph) -> Classes {
    pub fn root(&self, mut n: Id) -> Id {
    pub fn root(&self, n: Id) -> Id {
    pub fn same(&self, a: Id, b: Id) -> bool {
    pub fn shortest(&self, n: Id) -> Id {
    pub fn sign(&mut self, graph: &Graph, n: Id) {
    pub fn size(&self, n: Id) -> u32 {
    pub fn typed(&mut self, graph: &Graph, n: Id) {
    pub fn waiting(&self) -> usize {
    pub fn way(&self, a: Id, b: Id) -> Vec<(Id, Why)> {
    pub met: VecDeque<Id>,
    pub unions: u32,
    pub untyped: Vec<[Id; 2]>,
    pub work: u64,
    queue: VecDeque<(Id, Id, Why)>,
    root: Vec<Id>,
    signed: Map<Box<[u32]>, Id>,
    size: Vec<u32>,
    stale: (Vec<Id>, Vec<bool>),
    uses: Vec<Vec<Id>>,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The classes of equal terms, closed under congruence, and for each union the reason.
/// A root has the size of its tree, and the shortest term in it.
/// In a signature: the type is left out.
/// The terms that are one by computing alone: a forest, in which the smaller tree hangs on the root of the larger.
/// Why two terms were joined.
const ANY: u32 = u32::MAX;
impl Classes {
impl Forms {
pub enum Why {
pub struct Classes {
pub struct Forms(Map<Id, Result<Id, (u32, Id)>>);
use antt_values::{Map, Set};
use std::collections::VecDeque;
use super::graph::{Graph, Id, Shape};
}
}
}
}
