// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! TRUSTED, and safe: the lasting nodes of a session, in which all its threads look before they make one.
//! The proof assumes that an answer is no tree or one that was added. That it is the right one is tested.

use super::{NONE, T, hint, raw};
use std::sync::{Arc, Mutex, PoisonError};

const SHARDS: usize = if cfg!(miri) { 4 } else { 1 << 12 };
const RECENT: usize = SHARDS;

/// A clone has the same nodes. The default is that of a heap which looks in none.
#[derive(Clone, Default)]
pub struct Pool {
    shards: Arc<[Mutex<Shard>]>,
    /// this heap's last answers, which take no lock
    recent: Vec<Slot>,
}

/// 16 bits of a node's hash, and the node.
#[derive(Clone, Copy)]
#[repr(C, packed)]
struct Slot(u16, T);

/// A node is in the first free slot from the place that its 16 bits give.
#[derive(Default)]
struct Shard {
    slots: Box<[Slot]>,
    count: usize,
}

fn free(count: usize) -> Vec<Slot> {
    let mut all = Vec::new();
    all.try_reserve_exact(count)
        .unwrap_or_else(|_| hint::no_room());
    all.resize(count, Slot(0, raw::leaf(NONE, 0, 0)));
    all
}

impl Pool {
    pub fn open() -> Pool {
        Pool {
            shards: (0..SHARDS).map(|_| Mutex::default()).collect(),
            recent: free(RECENT),
        }
    }
}

