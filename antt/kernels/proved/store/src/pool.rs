










                0
                at + 1
            (*slot, *recent) = (Slot(hash, new), Slot(hash, new));
            *recent = *slot;
            .filter(|it| raw::tag(it.1) != NONE)
            .for_each(|it| *self.slot(it.0, |_| false) = *it);
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
            at = if at + 1 == self.slots.len() {
            recent: free(RECENT),
            return new;
            shard.count += 1;
            shard.grow();
            shards: (0..SHARDS).map(|_| Mutex::default()).collect(),
            } else {
            };
        &mut self.slots[at]
        .unwrap_or_else(|_| hint::no_room());
        if 5 * shard.count >= 4 * shard.slots.len() {
        if raw::tag(slot.1) != NONE {
        let mut at = (usize::from(hash) * self.slots.len()) >> 16;
        let old = std::mem::replace(&mut self.slots, free(self.count * 7 / 4 + 8).into());
        let shard = &mut *p.shards[at % SHARDS]
        let slot = shard.slot(hash, wanted);
        old.iter()
        Pool {
        while raw::tag(self.slots[at].1) != NONE && !wanted(self.slots[at]) {
        }
        }
        }
        }
        } else if raw::tag(new) != NONE {
        } else {
    #[cold]
    #[inline(always)]
    /// The first slot that is free or wanted.
    /// this heap's last answers, which take no lock
    all
    all.resize(count, Slot(0, raw::leaf(NONE, 0, 0)));
    all.try_reserve_exact(count)
    count: usize,
    fn grow(&mut self) {
    fn slot(&mut self, hash: u16, wanted: impl Fn(Slot) -> bool) -> &mut Slot {
    if !wanted(*recent) {
    let (hash, at) = ((key >> 48) as u16, (key >> 32) as usize);
    let key = hint::node_key(0, tag, aux, kids);
    let mut all = Vec::new();
    let recent = &mut p.recent[at % RECENT];
    let wanted = |it: Slot| it.0 == hash && super::is(it.1, tag, aux, kids);
    pub fn open() -> Pool {
    recent.1
    recent: Vec<Slot>,
    shards: Arc<[Mutex<Shard>]>,
    slots: Box<[Slot]>,
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Default)]
#[derive(Default)]
#[repr(C, packed)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The proof assumes that an answer is no tree or one that was added. That it is the right one is tested.
//! TRUSTED, and safe: the lasting nodes of a session, in which all its threads look before they make one.
/// 16 bits of a node's hash, and the node.
/// A clone has the same nodes. The default is that of a heap which looks in none.
/// A node is in the first free slot from the place that its 16 bits give.
/// The pool's node with these parts. If it has none, `new` is added and is the answer. Pass `none()` as `new` to look without adding.
const RECENT: usize = SHARDS;
const SHARDS: usize = if cfg!(miri) { 4 } else { 1 << 12 };
fn free(count: usize) -> Vec<Slot> {
impl Pool {
impl Shard {
pub fn share(p: &mut Pool, new: T, tag: u8, aux: u64, kids: &[T]) -> T {
pub struct Pool {
struct Shard {
struct Slot(u16, T);
use std::sync::{Arc, Mutex, PoisonError};
use super::{NONE, T, hint, raw};
}
}
}
}
}
}
