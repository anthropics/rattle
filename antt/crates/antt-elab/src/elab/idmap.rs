// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A persistent map from a binder's id to what the context knows of it. A context is cloned at
//! every binder, so an insert copies one short path and shares the rest. It is a hash trie (32 ways
//! a level, a key stored at the first level where its path is its own) and not a vector: ids are
//! mostly byte offsets, sparse, and are not bound in rising order along a context: not for another
//! front end, and not for antt's own clauses. A key is
//! 64 bits wide, since a written binder's id and a generated one's are 32 each
//! (`BinderId::key`). It also holds a declaration's `where` functions, by the tokens of their names
//! (`lift::WhereFns`).

use std::rc::Rc;

const BITS: u32 = 5;
const MASK: u64 = (1 << BITS) - 1;

enum Node<T> {
    Leaf(u64, T),
    /// a bitmap of the ways taken, and their children in order of way
    Inner(u32, Box<[Rc<Node<T>>]>),
}

pub(super) struct IdMap<T> {
    root: Option<Rc<Root<T>>>,
}

/// The trie and how many inserts made it, in one allocation: the map stays one pointer wide.
struct Root<T> {
    inserts: u32,
    node: Node<T>,
}

impl<T> Clone for IdMap<T> {
    fn clone(&self) -> Self {
        IdMap {
            root: self.root.clone(),
        }
    }
}

impl<T> Default for IdMap<T> {
    fn default() -> Self {
        IdMap { root: None }
    }
}

/// Ids are byte offsets, which cluster; the trie wants its keys spread.
#[inline]
fn scatter(id: u64) -> u64 {
    let h = id.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^ (h >> 32)
}

impl<T: Clone> IdMap<T> {
    pub(super) fn get(&self, id: u64) -> Option<T> {
        let key = scatter(id);
        let mut at = &self.root.as_ref()?.node;
        let mut shift = 0;
        loop {
            match at {
                Node::Leaf(k, t) => return (*k == key).then(|| t.clone()),
                Node::Inner(bitmap, kids) => {
                    let bit = 1u32 << ((key >> shift) & MASK);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    at = &kids[(bitmap & (bit - 1)).count_ones() as usize];
                    shift += BITS;
                }
            }
        }
    }

    /// How many inserts made the map, overwrites counted.
    pub(super) fn inserts(&self) -> u32 {
        self.root.as_ref().map_or(0, |r| r.inserts)
    }

    /// Every value of the map, in no order.
    pub(super) fn values(&self) -> Vec<T> {
        fn go<T: Clone>(at: &Node<T>, out: &mut Vec<T>) {
            match at {
                Node::Leaf(_, t) => out.push(t.clone()),
                Node::Inner(_, kids) => kids.iter().for_each(|k| go(k, out)),
            }
        }
        let mut out = Vec::new();
        if let Some(r) = &self.root {
            go(&r.node, &mut out);
        }
        out
    }

