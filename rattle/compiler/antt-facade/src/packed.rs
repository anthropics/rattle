// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a module's terms small until antt asks for them. As trees, a crate's proofs take gigabytes.

use std::collections::HashSet;
use std::hash::BuildHasher;
use std::hash::Hash;
use std::hash::Hasher;
use std::hash::RandomState;
use std::mem;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;

use crate::term::Fields;
use crate::term::Preorder;
use crate::term::Snippet;
use crate::term::Term;

#[derive(Default)]
pub(crate) struct Packed {
    /// The term's nodes, each without its children, and as a rule once.
    nodes: Box<[Arc<Term>]>,
    /// An index into those for each node, in preorder.
    order: Order,
}

/// In the narrowest type that fits.
enum Order {
    Narrow(Box<[u8]>),
    Middle(Box<[u16]>),
    Wide(Box<[u32]>),
}

impl Order {
    fn new(indices: &[u32]) -> Order {
        match indices.iter().max().copied().unwrap_or_default() {
            0..=0xff => Order::Narrow(indices.iter().map(|&it| it as u8).collect()),
            0x100..=0xffff => Order::Middle(indices.iter().map(|&it| it as u16).collect()),
            _ => Order::Wide(indices.into()),
        }
    }

    fn len(&self) -> usize {
        match self {
            Order::Narrow(all) => all.len(),
            Order::Middle(all) => all.len(),
            Order::Wide(all) => all.len(),
        }
    }

    fn get(&self, position: usize) -> Option<u32> {
        match self {
            Order::Narrow(all) => all.get(position).map(|&it| it.into()),
            Order::Middle(all) => all.get(position).map(|&it| it.into()),
            Order::Wide(all) => all.get(position).copied(),
        }
    }

    fn to_vec(&self) -> Vec<u32> {
        match self {
            Order::Narrow(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Middle(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Wide(all) => all.to_vec(),
        }
    }
}

impl Default for Order {
    fn default() -> Order {
        Order::Narrow(Box::default())
    }
}

impl Packed {
    pub(crate) fn new(nodes: Vec<Arc<Term>>, order: &[u32]) -> Packed {
        let (nodes, order) = (nodes.into(), Order::new(order));
        Packed { nodes, order }
    }

    /// Without their repeats in the term.
    pub(crate) fn nodes(&self) -> impl Iterator<Item = &Term> {
        self.nodes.iter().map(|it| &**it)
    }

    pub(crate) fn unpack(&self) -> Term {
        let mut term = Preorder::default();
        for node in self.preorder() {
            term.push(node.clone());
        }
        term.finish()
    }

    pub(crate) fn tree(&self) -> Tree<'_> {
        let count = self.order.len();
        let mut ends = vec![count; count];
        for (start, node) in self.preorder().enumerate().rev() {
            let after = |child: usize| ends.get(child).copied().unwrap_or(count);
            ends[start] = (0..node.child_count()).fold(start + 1, |child, _| after(child));
        }
        Tree { packed: self, ends }
    }

    /// Gives each snippet another location id, and returns them.
    pub(crate) fn relocate_snippets(
        &mut self,
        mut relocate: impl FnMut(u32) -> u32,
    ) -> Vec<Snippet> {
        let mut moved = Vec::new();
        for node in &mut self.nodes {
            if let Term::Snippet(snippet) = &**node {
                let location_id = relocate(snippet.location_id);
                let snippet = Snippet {
                    location_id,
                    ..snippet.clone()
                };
                moved.push(snippet.clone());
                *node = Arc::new(Term::Snippet(snippet));
            }
        }
        moved
    }

    /// Hashes all but its snippets' location ids.
    pub(crate) fn hash_unplaced(&self, state: &mut impl Hasher) {
        self.nodes.len().hash(state);
        for node in &self.nodes {
            match &**node {
                Term::Snippet(Snippet {
                    text,
                    column,
                    location_id: _,
                    level,
                }) => (mem::discriminant(&**node), text, column, level).hash(state),
                other => other.hash(state),
            }
        }
        self.order.to_vec().hash(state);
    }

    /// In the order of its nodes.
    pub(crate) fn snippet_ids(&self) -> impl Iterator<Item = u32> {
        self.nodes.iter().filter_map(|node| match &**node {
            Term::Snippet(it) => Some(it.location_id),
            _ => None,
        })
    }

    /// The first node after its λs, without its children.
    pub(crate) fn after_lambdas(&self) -> Option<&Term> {
        self.preorder().find(|it| !matches!(it, Term::Lambda(..)))
    }

