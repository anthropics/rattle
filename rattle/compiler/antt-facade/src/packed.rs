









































                    ..snippet.clone()
                    column,
                    level,
                    location_id,
                    location_id: _,
                    text,
                *node = Arc::new(Term::Snippet(snippet));
                let location_id = relocate(snippet.location_id);
                let snippet = Snippet {
                moved.push(snippet.clone());
                other => other.hash(state),
                Term::Snippet(Snippet {
                }) => (mem::discriminant(&**node), text, column, level).hash(state),
                };
            0..=0xff => Order::Narrow(indices.iter().map(|&it| it as u8).collect()),
            0x100..=0xffff => Order::Middle(indices.iter().map(|&it| it as u16).collect()),
            _ => None,
            _ => Order::Wide(indices.into()),
            binders.push(binder.as_str());
            chooser: RandomState::new(),
            ends[start] = (0..node.child_count()).fold(start + 1, |child, _| after(child));
            if let Term::Snippet(snippet) = &**node {
            let after = |child: usize| ends.get(child).copied().unwrap_or(count);
            match &**node {
            Order::Middle(all) => all.get(position).map(|&it| it.into()),
            Order::Middle(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Middle(all) => all.len(),
            Order::Narrow(all) => all.get(position).map(|&it| it.into()),
            Order::Narrow(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Narrow(all) => all.len(),
            Order::Wide(all) => all.get(position).copied(),
            Order::Wide(all) => all.len(),
            Order::Wide(all) => all.to_vec(),
            return known.clone();
            self = self.first_child();
            self = self.first_child();
            self = self.second_child();
            sets: std::array::from_fn(|_| Mutex::default()),
            start: if is_whole { 0 } else { count },
            term.push(node.clone());
            Term::Snippet(it) => Some(it.location_id),
            tree: self,
            }
            }
        &mut self,
        (0..self.order.len()).map(|position| self.node_at(position))
        (binders, self)
        (self.names, self.next) = (later, term.next_sibling());
        for (start, node) in self.preorder().enumerate().rev() {
        for node in &mut self.nodes {
        for node in &self.nodes {
        for node in self.preorder() {
        if let Some(known) = set.get(&value) {
        index.map_or(&MISSING, |index| &self.nodes[index as usize])
        let ((name, _), later) = self.names.split_first()?;
        let (nodes, order) = (nodes.into(), Order::new(order));
        let count = self.ends.len();
        let count = self.order.len();
        let index = self.order.get(position);
        let is_whole = self.ends.first() == Some(&count);
        let mut binders = Vec::new();
        let mut ends = vec![count; count];
        let mut moved = Vec::new();
        let mut set = set.unwrap_or_else(PoisonError::into_inner);
        let mut term = Preorder::default();
        let new = Arc::new(value);
        let next = self.first_child();
        let set = self.0.sets[shard].lock();
        let shard = self.0.chooser.hash_one(&value) as usize % SHARDS;
        let start = self.start + 1;
        let start = self.tree.ends.get(self.start).copied();
        let start = start.unwrap_or(self.start);
        let term = self.next;
        match indices.iter().max().copied().unwrap_or_default() {
        match self {
        match self {
        match self {
        moved
        mut relocate: impl FnMut(u32) -> u32,
        Named { names, next }
        new
        Order::Narrow(Box::default())
        Packed { nodes, order }
        self
        self
        self.first_child().next_sibling()
        self.nodes.iter().filter_map(|node| match &**node {
        self.nodes.iter().map(|it| &**it)
        self.nodes.len().hash(state);
        self.order.to_vec().hash(state);
        self.preorder().find(|it| !matches!(it, Term::Lambda(..)))
        self.tree.packed.node_at(self.start)
        set.insert(new.clone());
        Shared(Arc::new(Shards {
        Shared(self.0.clone())
        Some((name, term))
        static MISSING: Term = Term::Missing;
        Subterm {
        Subterm { start, ..self }
        Subterm { start, ..self }
        term.finish()
        Tree { packed: self, ends }
        while let Term::Apply(..) = self.node() {
        while let Term::Lambda(binder, _) = self.node() {
        while let Term::Pi(..) | Term::InstancePi(..) = self.node() {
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
        }))
    ) -> Vec<Snippet> {
    /// An index into those for each node, in preorder.
    /// For each node in preorder, the position after its last descendant.
    /// Gives each snippet another location id, and returns them.
    /// Hashes all but its snippets' location ids.
    /// In the order of its nodes.
    /// It is `Term::Missing` if some nodes are left over.
    /// It is `Term::Missing` past the last node.
    /// Its children, under the names of its node's fields.
    /// Splits `λ a b. body` into its binders and its body.
    /// The first node after its λs, without its children.
    /// The term's nodes, each without its children, and as a rule once.
    /// What is left after a type's Πs.
    /// What it applies, or else itself.
    /// Without its children. It is `Term::Missing` past the last node.
    /// Without their repeats in the term.
    chooser: RandomState,
    ends: Vec<usize>,
    fn clone(&self) -> Self {
    fn default() -> Order {
    fn default() -> Self {
    fn get(&self, position: usize) -> Option<u32> {
    fn hash<H: Hasher>(&self, _: &mut H) {}
    fn len(&self) -> usize {
    fn new(indices: &[u32]) -> Order {
    fn next(&mut self) -> Option<Self::Item> {
    fn next_sibling(self) -> Subterm<'a> {
    fn node_at(&self, position: usize) -> &Term {
    fn to_vec(&self) -> Vec<u32> {
    Middle(Box<[u16]>),
    names: &'a [(String, Term)],
    Narrow(Box<[u8]>),
    next: Subterm<'a>,
    nodes: Box<[Arc<Term>]>,
    order: Order,
    packed: &'a Packed,
    pub(crate) fn after_lambdas(&self) -> Option<&Term> {
    pub(crate) fn codomain(mut self) -> Subterm<'a> {
    pub(crate) fn fields(self, Fields(names): &'a Fields) -> Named<'a> {
    pub(crate) fn first_child(self) -> Subterm<'a> {
    pub(crate) fn hash_unplaced(&self, state: &mut impl Hasher) {
    pub(crate) fn head(mut self) -> Subterm<'a> {
    pub(crate) fn new(nodes: Vec<Arc<Term>>, order: &[u32]) -> Packed {
    pub(crate) fn node(self) -> &'a Term {
    pub(crate) fn nodes(&self) -> impl Iterator<Item = &Term> {
    pub(crate) fn preorder(&self) -> impl DoubleEndedIterator<Item = &Term> + ExactSizeIterator {
    pub(crate) fn relocate_snippets(
    pub(crate) fn root(&self) -> Subterm<'_> {
    pub(crate) fn second_child(self) -> Subterm<'a> {
    pub(crate) fn share(&self, value: T) -> Arc<T> {
    pub(crate) fn snippet_ids(&self) -> impl Iterator<Item = u32> {
    pub(crate) fn tree(&self) -> Tree<'_> {
    pub(crate) fn unpack(&self) -> Term {
    pub(crate) fn without_lambdas(mut self) -> (Vec<&'a str>, Subterm<'a>) {
    sets: [Mutex<HashSet<Arc<T>>>; SHARDS],
    start: usize,
    tree: &'a Tree<'a>,
    type Item = (&'a str, Subterm<'a>);
    Wide(Box<[u32]>),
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
    }
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Keeps a module's terms small until antt asks for them. As trees, a crate's proofs take gigabytes.
/// A packed term that can be walked in place.
/// In the narrowest type that fits.
/// One copy of each value. A clone has the same copies, and another thread may add to them.
/// The definitions that hold its values hash them.
/// The fields that a walk has yet to visit.
/// With this many locks, threads seldom wait for each other.
const SHARDS: usize = 64;
enum Order {
impl Default for Order {
impl Order {
impl Packed {
impl Tree<'_> {
impl<'a> Iterator for Named<'a> {
impl<'a> Subterm<'a> {
impl<T: Eq + Hash> Shared<T> {
impl<T> Clone for Shared<T> {
impl<T> Default for Shared<T> {
impl<T> Hash for Shared<T> {
pub(crate) struct Named<'a> {
pub(crate) struct Packed {
pub(crate) struct Shared<T>(Arc<Shards<T>>);
pub(crate) struct Subterm<'a> {
pub(crate) struct Tree<'a> {
struct Shards<T> {
use crate::term::Fields;
use crate::term::Preorder;
use crate::term::Snippet;
use crate::term::Term;
use std::collections::HashSet;
use std::hash::BuildHasher;
use std::hash::Hash;
use std::hash::Hasher;
use std::hash::RandomState;
use std::mem;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;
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
