// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making and emptying a heap. Not translated: both leave it with no node, link, cell or row, which meets the invariants
//! (`heapOk_empty`, `memoOk_empty`). `join` adds the pool's nodes, which only `mk` has built.

use super::{Heap, Memo, NONE, Pool, Rows, T, hint, raw};

/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
#[inline(never)]
pub fn successor(n: u8) -> u8 {
    n + 1
}

/// A heap and its memo. A lasting heap is never reset, and any thread may read its trees.
/// Bit t of `celled`: closed nodes of tag t get cells of their own, at 24 bytes; for the others `cell` uses a table.
/// It holds at most `bytes`, and unwinds with `NoRoom` when the process has no address space for it.
///
/// # Safety
/// No tree that the heap made may be used after `reset` or the heap's drop.
pub unsafe fn new(lasting: bool, celled: u128, bytes: usize) -> (Heap, Memo) {
    // SAFETY: this function's contract is that of `reserve`.
    let (arena, cells) = unsafe { raw::reserve(lasting, bytes) };
    let rows = || Rows {
        index: Default::default(),
        rows: Vec::new(),
    };
    let spare = hint::Spare::new(if lasting { 0 } else { celled });
    (
        Heap {
            arena,
            index: Default::default(),
            nodes: Vec::new(),
            spare,
            pool: Pool::default(),
            draft: false,
            pooled: false,
        },
        Memo {
            cells,
            spilt: rows(),
            table: rows(),
            near: super::blank(),
            live: false,
        },
    )
}

/// A new lasting heap comes to share the pool's nodes. A draft heap adds none, and may be reset: it is for the texts of one part.
///
/// # Safety
/// A heap that is no draft has to outlast all use of the pool. Nothing here keeps it from making a node over a draft's.
pub unsafe fn join(h: &mut Heap, pool: &Pool, draft: bool) {
