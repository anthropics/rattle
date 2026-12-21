// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an answer rests on, and the ranks of definitions.
use super::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

pub const INTERFACE: u8 = 0;
pub const BODY: u8 = 1;
pub const NATIVE: u8 = 2;
pub const RANK: u8 = 3;

/// A table by the wire's ids, which have gaps.
pub struct ById<X>(Vec<Vec<X>>);

impl<X> Default for ById<X> {
    fn default() -> Self {
        ById(Vec::new())
    }
}

impl<X: Default> ById<X> {
    #[inline(always)]
    pub fn get(&self, id: u64) -> Option<&X> {
        self.0.get(id as usize >> 12)?.get(id as usize & 4095)
    }

    #[inline(always)]
    pub fn at(&mut self, id: u64) -> &mut X {
        if self.get(id).is_none() {
            self.grow(id as usize >> 12, id as usize & 4095);
        }
        &mut self.0[id as usize >> 12][id as usize & 4095]
    }

    #[cold]
    fn grow(&mut self, page: usize, at: usize) {
        self.0.resize_with(self.0.len().max(page + 1), Vec::new);
        self.0[page].resize_with((at | 63) + 1, X::default);
    }
}

/// The same for ids below 2³¹, of which all hands share one. It takes no lock.
pub struct Board<X>(Box<[Page<Page<X, 512>, 2048>; 2048]>);
type Page<X, const N: usize> = OnceLock<Box<[X; N]>>;

fn page<X: Default, const N: usize>() -> Box<[X; N]> {
    Vec::from_iter((0..N).map(|_| X::default()))
        .try_into()
        .ok()
        .expect("a page")
}

impl<X> Default for Board<X> {
    fn default() -> Self {
        Board(page())
    }
}

impl<X: Default> Board<X> {
    #[inline(always)]
    pub fn get(&self, id: u64) -> Option<&X> {
        Some(
            &self.0.get(id as usize >> 20)?.get()?[id as usize >> 9 & 2047].get()?
                [id as usize & 511],
        )
    }

    pub fn at(&self, id: u64) -> &X {
        &self.0[id as usize >> 20].get_or_init(page)[id as usize >> 9 & 2047].get_or_init(page)
            [id as usize & 511]
    }
}

#[derive(Default)]
pub struct State {
    /// under `4 * id + table`, a bit for each kind of read in this frame; and where there are any
    pub seen: ById<u8>,
    pub reads: Vec<u64>,
    /// the high half first
    pub ranks: Arc<Board<[AtomicU64; 2]>>,
    /// the definitions that a judgment asks to have unfolded first, in order
    pub first: Vec<u64>,
    /// the declarations to which nat, char and string are bound
    pub sorts: [Option<u64>; 3],
    /// the definition on the shelf at which the task stopped
    pub wanted: Option<u64>,
    /// the machine only loads, so its reads are not noted
    pub loads: bool,
}

impl State {
    pub fn begin_task(&mut self) {}

    #[inline(always)]
    pub fn note(&mut self, table: u64, id: u64, kind: u8) {
        let seen = self.seen.at(id << 2 | table);
        if *seen == 0 {
            self.reads.push(id << 2 | table);
