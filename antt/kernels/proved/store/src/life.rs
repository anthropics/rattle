










            &h.index,
            &h.nodes,
            arena,
            aux,
            cells,
            draft: false,
            hint::node_key(age, tag, aux, kids),
            index: Default::default(),
            kids,
            live: false,
            near: super::blank(),
            nodes: Vec::new(),
            pool: Pool::default(),
            pooled: false,
            spare,
            spilt: rows(),
            table: rows(),
            tag,
        && (raw::tag(indexed()) != NONE || super::is(first, tag, aux, kids))
        )
        Heap {
        index: Default::default(),
        Memo {
        rows: Vec::new(),
        super::find_node(
        },
        },
    (
    (age == 0 || raw::tag(first) != NONE)
    (h.pool, h.draft, h.pooled) = (pool.clone(), draft, !draft);
    )
    // SAFETY: this function's contract is that of `reserve`.
    assert!(raw::sign(&h.arena) != 0 || h.draft);
    assert!(raw::sign(&h.arena) == 0 && used(h) == 0);
    h.nodes.clear();
    h.nodes.shrink_to(1 << 20);
    hint::clear(&mut h.index);
    let (age, first) = (raw::age(&h.arena, young), raw::link(&h.arena, young));
    let (arena, cells) = unsafe { raw::reserve(lasting, bytes) };
    let indexed = || {
    let rows = || Rows {
    let spare = hint::Spare::new(if lasting { 0 } else { celled });
    let young = hint::youngest(&h.arena, kids);
    n + 1
    raw::make_room(&mut h.arena, bytes)
    raw::owns(&h.arena, t)
    raw::reset(&mut h.arena, &mut t.cells, bytes);
    raw::used(&h.arena)
    super::forget(t);
    };
    };
#[cfg(test)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`heapOk_empty`, `memoOk_empty`). `join` adds the pool's nodes, which only `mk` has built.
//! Making and emptying a heap. Not translated: both leave it with no node, link, cell or row, which meets the invariants
///
///
/// # Safety
/// # Safety
/// A heap and its memo. A lasting heap is never reset, and any thread may read its trees.
/// A heap that is no draft has to outlast all use of the pool. Nothing here keeps it from making a node over a draft's.
/// A new lasting heap comes to share the pool's nodes. A draft heap adds none, and may be reset: it is for the texts of one part.
/// Bit t of `celled`: closed nodes of tag t get cells of their own, at 24 bytes; for the others `cell` uses a table.
/// Bytes of nodes.
/// Ends all trees of a task's heap or a draft heap. Past so many bytes of new ones, `mk` unwinds with `Full`.
/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
/// For advice: whether `mk` would find the node.
/// It holds at most `bytes`, and unwinds with `NoRoom` when the process has no address space for it.
/// No tree that the heap made may be used after `reset` or the heap's drop.
/// The tree is a node of this heap.
/// Unwinds now, unless so many more bytes of nodes will fit.
mod tests;
pub fn is_made(h: &Heap, tag: u8, aux: u64, kids: &[T]) -> bool {
pub fn make_room(h: &mut Heap, bytes: usize) {
pub fn owns(h: &Heap, t: T) -> bool {
pub fn reset(h: &mut Heap, t: &mut Memo, bytes: usize) {
pub fn successor(n: u8) -> u8 {
pub fn used(h: &Heap) -> usize {
pub unsafe fn join(h: &mut Heap, pool: &Pool, draft: bool) {
pub unsafe fn new(lasting: bool, celled: u128, bytes: usize) -> (Heap, Memo) {
use super::{Heap, Memo, NONE, Pool, Rows, T, hint, raw};
}
}
}
}
}
}
}
}
