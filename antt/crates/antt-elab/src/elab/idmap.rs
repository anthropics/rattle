














                        next.extend_from_slice(&kids[..pos]);
                        next.extend_from_slice(&kids[pos..]);
                        next.extend_from_slice(kids);
                        next.push(Rc::new(Node::Leaf(key, value)));
                        next[pos] = Rc::new(go(&kids[pos], key, shift + BITS, value));
                        Node::Inner(*bitmap, next.into_boxed_slice())
                        Node::Inner(bitmap | bit, next.into_boxed_slice())
                        return None;
                    at = &kids[(bitmap & (bit - 1)).count_ones() as usize];
                    if bitmap & bit == 0 {
                    if bitmap & bit == 0 {
                    let bit = 1u32 << ((key >> shift) & MASK);
                    let bit = 1u32 << ((key >> shift) & MASK);
                    let mut next: Vec<Rc<Node<T>>> = Vec::with_capacity(kids.len() + 1);
                    let old = Node::Leaf(*k, t.clone());
                    let pos = (bitmap & (bit - 1)).count_ones() as usize;
                    shift += BITS;
                    two(old, *k, Node::Leaf(key, value), key, shift)
                    }
                    }
                    } else {
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                // (the scatter is a bijection, so two ids' keys differ and part within 64 bits)
                assert_eq!(map.get(*id), Some(*value));
                kept.push((map.clone(), model.clone()));
                let below = Rc::new(two(a, ka, b, kb, shift + BITS));
                Node::Inner(_, kids) => kids.iter().for_each(|k| go(k, out)),
                Node::Inner(bitmap, kids) => {
                Node::Inner(bitmap, kids) => {
                Node::Leaf(_, t) => out.push(t.clone()),
                Node::Leaf(k, _) if *k == key => Node::Leaf(key, value),
                Node::Leaf(k, t) => return (*k == key).then(|| t.clone()),
                Node::Leaf(k, t) => {
                return Node::Inner(1 << wa, vec![below].into_boxed_slice());
                u64::from(rnd(600) * 3)
                u64::from(rnd(u32::MAX)) << 1 | u64::from(rnd(2))
                }
                }
                }
            ((seed >> 33) as u32) % n
            // (clustered keys, as byte offsets are, and now and then one far away, past 32 bits too)
            assert_eq!(map.get(probe), model.get(&probe).copied());
            assert_eq!(map.inserts(), step + 1);
            for (id, value) in model.sorted() {
            go(&r.node, &mut out);
            if step % 500 == 0 {
            if wa == wb {
            let (a, b) = (Rc::new(a), Rc::new(b));
            let (wa, wb) = ((ka >> shift) & MASK, (kb >> shift) & MASK);
            let id = if rnd(10) == 0 {
            let kids = if wa < wb { vec![a, b] } else { vec![b, a] };
            let probe = u64::from(rnd(2000));
            let value = rnd(1_000_000);
            map = map.insert(id, value);
            match at {
            match at {
            match at {
            model.insert(id, value);
            Node::Inner((1 << wa) | (1 << wb), kids.into_boxed_slice())
            None => Node::Leaf(key, value),
            root: self.root.clone(),
            root: Some(Rc::new(Root { inserts, node })),
            seed = seed
            Some(r) => go(&r.node, key, 0, value),
            }
            }
            }
            }
            }
            }
            } else {
            };
        // (no overflow: an insert is a binder of a text or one lift of a function, and no run comes near 2^32 of them)
        fn go<T: Clone>(at: &Node<T>, key: u64, shift: u32, value: T) -> Node<T> {
        fn go<T: Clone>(at: &Node<T>, out: &mut Vec<T>) {
        fn two<T>(a: Node<T>, ka: u64, b: Node<T>, kb: u64, shift: u32) -> Node<T> {
        for (map, model) in kept {
        for step in 0..4000 {
        IdMap {
        IdMap {
        IdMap { root: None }
        if let Some(r) = &self.root {
        kept.push((map, model));
        let inserts = self.inserts() + 1;
        let key = scatter(id);
        let key = scatter(id);
        let mut at = &self.root.as_ref()?.node;
        let mut kept = Vec::new();
        let mut map: IdMap<u32> = IdMap::default();
        let mut model = crate::hash::Map::new();
        let mut out = Vec::new();
        let mut rnd = move |n: u32| {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut shift = 0;
        let node = match &self.root {
        loop {
        out
        self.root.as_ref().map_or(0, |r| r.inserts)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
    #[test]
    /// a bitmap of the ways taken, and their children in order of way
    /// Every value of the map, in no order.
    /// How many inserts made the map, overwrites counted.
    /// older version of it still answers what it answered (it is persistent).
    /// The map answers what a hash map answers under random inserts, overwrites included, and an
    /// This map with `id` bound to `value` (over an earlier binding of `id`, if any).
    fn agrees_with_a_hash_map_and_keeps_its_older_versions() {
    fn clone(&self) -> Self {
    fn default() -> Self {
    h ^ (h >> 32)
    Inner(u32, Box<[Rc<Node<T>>]>),
    inserts: u32,
    Leaf(u64, T),
    let h = id.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    node: Node<T>,
    pub(super) fn get(&self, id: u64) -> Option<T> {
    pub(super) fn insert(&self, id: u64, value: T) -> Self {
    pub(super) fn inserts(&self) -> u32 {
    pub(super) fn values(&self) -> Vec<T> {
    root: Option<Rc<Root<T>>>,
    use super::IdMap;
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`BinderId::key`). It also holds a declaration's `where` functions, by the tokens of their names
//! (`lift::WhereFns`).
//! 64 bits wide, since a written binder's id and a generated one's are 32 each
//! a level, a key stored at the first level where its path is its own) and not a vector: ids are
//! A persistent map from a binder's id to what the context knows of it. A context is cloned at
//! every binder, so an insert copies one short path and shares the rest. It is a hash trie (32 ways
//! front end, and not for antt's own clauses. A key is
//! mostly byte offsets, sparse, and are not bound in rising order along a context: not for another
/// Ids are byte offsets, which cluster; the trie wants its keys spread.
/// The trie and how many inserts made it, in one allocation: the map stays one pointer wide.
const BITS: u32 = 5;
const MASK: u64 = (1 << BITS) - 1;
enum Node<T> {
fn scatter(id: u64) -> u64 {
impl<T: Clone> IdMap<T> {
impl<T> Clone for IdMap<T> {
impl<T> Default for IdMap<T> {
mod tests {
pub(super) struct IdMap<T> {
struct Root<T> {
use std::rc::Rc;
}
}
}
}
}
}
}
}
