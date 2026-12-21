// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a check ends short of yes: a refusal is a value, a limit unwinds to the item's door.

use std::borrow::Borrow;

/// A refusal, with its kind for people.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct No(pub &'static str);

pub type Res<T = ()> = Result<T, No>;

/// Yes if `ok`, else the refusal `kind`.
#[inline]
pub fn want(ok: bool, kind: &'static str) -> Res {
    if ok { Ok(()) } else { Err(No(kind)) }
}

/// What unwinds when a limit is met; in the order of the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Bytes = 0,
    Stack = 1,
    Steps = 2,
    Body = 4,
    Rows = 5,
    Ids = 6,
    Memory = 7,
    /// an array of the machine is full, and no room has a larger one: `Rows` on the wire
    Full,
}

#[cold]
#[inline(never)]
pub fn limit(kind: Limit) -> ! {
    std::panic::resume_unwind(Box::new(kind))
}

/// A list that grows with a task: where the allocator has no more, that is a limit. Its places fit into 32 bits.
#[derive(Clone)]
pub struct Grown<T>(pub Vec<T>);

impl<T> Default for Grown<T> {
    fn default() -> Self {
        Grown(Vec::new())
    }
}

impl<T> std::ops::Deref for Grown<T> {
    type Target = Vec<T>;
    #[inline(always)]
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Grown<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0
    }
}

impl<'a, T> IntoIterator for &'a Grown<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<T> Grown<T> {
    #[cold]
    fn widen(&mut self, more: usize) {
        // (it doubles at most)
        if self.0.len() + more > 1 << 31 {
            limit(Limit::Full)
        }
        (self.0.try_reserve(more)).unwrap_or_else(|_| limit(Limit::Memory));
    }

    #[inline(always)]
    pub fn push(&mut self, it: T) {
        if self.0.len() == self.0.capacity() {
            self.widen(1);
        }
        self.0.push(it);
    }

    #[inline]
    pub fn extend<I: IntoIterator<Item: Borrow<T>>>(&mut self, all: I)
    where
        T: Copy,
    {
        all.into_iter().for_each(|it| self.push(*it.borrow()));
    }

    pub fn resize(&mut self, len: usize, it: T)
    where
        T: Clone,
    {
        if len > self.0.capacity() {
            self.widen(len - self.0.len());
        }
        self.0.resize(len, it);
    }
}

/// So many of it.
pub fn filled<T: Clone>(len: usize, it: T) -> Vec<T> {
    let mut all = Grown::default();
    all.resize(len, it);
    all.0
}

/// The stack that is left unused above the floor, for what runs between two probes.
const MARGIN: usize = 1 << 18;
/// So many units of work are one step of the wire.
const A_STEP: u64 = 7;

/// Counts an item's work and watches the thread's stack.
#[derive(Default)]
pub struct Meter {
    work: u64,
    left: u64,
    /// work that is not to be spent until the cap is lifted
    withheld: u64,
    /// the same, until a trial ends
    aside: u64,
    /// how many are under way; near the limit one may have nothing set aside
    trials: u32,
    /// what the innermost may spend past the limit
    short: u64,
    /// the limit has been met
    ended: bool,
    owed: u64,
    /// what the room has cost that is held past a mark: it counts against the limit, and is no work
    rent: u64,
    floor: usize,
}

/// What was set aside for a trial, what the one around it was short of, and whether its allowance is the nearest end.
pub struct Trial {
    aside: u64,
    short: u64,
    own: bool,
}

#[inline]
pub fn stack_address() -> usize {
    let x = 0u8;
    // (address: of the stack, for its floor)
    std::ptr::from_ref(&x).addr()
}

impl Meter {
    /// `floor`: the lowest address of the stack that may be used; 0 if there is none.
    pub fn begin(&mut self, steps: u64, floor: usize) {
        self.work = steps.saturating_mul(A_STEP);
        self.floor = if floor == 0 {
            0
        } else {
            floor.saturating_add(MARGIN)
        };
        self.reset();
    }

