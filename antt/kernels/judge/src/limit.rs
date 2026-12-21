












































            ..Meter::default()
            0
            floor.saturating_add(MARGIN)
            floor: self.floor,
            left: work,
            let all = std::mem::take(&mut self.owed);
            let met = catch_unwind(AssertUnwindSafe(work));
            limit(Limit::Full)
            limit(Limit::Stack)
            limit(Limit::Steps)
            met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Full))
            None => self.run_out(n),
            self.left -= self.withheld;
            self.run_out(u64::MAX)
            self.tick(all);
            self.widen(1);
            self.widen(len - self.0.len());
            self.withheld = self.left.saturating_sub(work);
            Some(left) => self.left = left,
            work,
        &mut self.0
        &self.0
        (self.0.try_reserve(more)).unwrap_or_else(|_| limit(Limit::Memory));
        (self.left, self.aside) = (self.left + trial.aside, self.aside - trial.aside);
        (self.left, self.aside) = (self.left - aside, self.aside + aside);
        (self.left, self.ended) = (left.unwrap_or(0), left.is_none());
        (self.left, self.withheld, self.aside, self.owed) = (self.work, 0, 0, 0);
        (self.rent, self.trials, self.short, self.ended) = (0, 0, 0, false);
        (self.short, self.trials) = (trial.short, self.trials - 1);
        (self.short, self.trials) = (work.saturating_sub(self.left), self.trials + 1);
        (self.work, self.left) = (self.work + rest, self.left + rest);
        (self.work, self.left) = (self.work - rest, 0);
        // (it doubles at most)
        // (zeros that are not touched take no memory)
        all.into_iter().for_each(|it| self.push(*it.borrow()));
        assert!(full(&mut || list.push(1)) && full(&mut || list.extend([1])));
        assert!(full(&mut || list.resize((1 << 31) + 1, 1)) && list.len() == 1 << 31);
        assert!(list.capacity() >> 32 == 0);
        Grown(Vec::new())
        if len > self.0.capacity() {
        if self.0.len() + more > 1 << 31 {
        if self.0.len() == self.0.capacity() {
        if self.overdrawn() {
        if self.trials == 0 {
        if self.trials > 0 {
        if self.withheld == 0 {
        if stack_address() < self.floor {
        let (own, short) = (outer.is_none_or(|it| work < it), self.short);
        let allowed = self.left.saturating_add(self.short);
        let aside = self.left.saturating_sub(work);
        let cut = (self.trials > 0 && wanted > allowed).then_some(allowed.min(1 << 12));
        let full = |work: &mut dyn FnMut()| {
        let left = cut.and_then(|price| self.left.checked_sub(price));
        let mut list = Grown(vec![0u8; (1 << 31) - 1]);
        let outer = (self.trials > 0).then_some(self.left.saturating_add(self.short));
        let rest = self.work - self.work / 8;
        let work = outer.map_or(work, |it| work.min(it));
        limit(Limit::Bytes)
        limit(Limit::Steps)
        list = Grown(vec![0; 1 << 31]);
        list.push(1);
        match self.left.checked_sub(n) {
        Meter {
        rest
        self.0.iter()
        self.0.push(it);
        self.0.resize(len, it);
        self.floor = if floor == 0 {
        self.left
        self.left += std::mem::take(&mut self.withheld);
        self.owe(0);
        self.owed += work;
        self.rent += words as u64 / 4 * 3;
        self.rent > self.work - self.spent()
        self.reset();
        self.spent().saturating_add(self.rent).div_ceil(A_STEP)
        self.tick(n as u64 / 64);
        self.tick(n.saturating_mul(A_STEP));
        self.tick(n.saturating_sub(16) as u64);
        self.work - self.left - self.withheld - self.aside
        self.work = steps.saturating_mul(A_STEP);
        T: Clone,
        T: Copy,
        Trial { aside, short, own }
        trial.own && !self.ended && !self.overdrawn()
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
        } else {
        };
        };
    #[cold]
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline]
    #[test]
    // (address: of the stack, for its floor)
    /// `floor`: the lowest address of the stack that may be used; 0 if there is none.
    /// A numeral or a text would be too wide to be held. A trial has failed.
    /// an array of the machine is full, and no room has a larger one: `Rows` on the wire
    /// Asked by every function that recurses.
    /// Begins a trial of so much work. It ends where it would under no limit.
    /// For so many things that are each made or looked up, of which a few come with the step that asks.
    /// For so many words that are read or moved.
    /// how many are under way; near the limit one may have nothing set aside
    /// No more than this much from now on, unless a cap is set already.
    /// One that watches the same stack, counts for no task, and ends after so much work.
    /// So many in the wire's unit.
    /// So many more words are held.
    /// that what is refused at sight does not count as work.
    /// the limit has been met
    /// The next task gets an eighth; what is held back.
    /// The same with the rent, in the wire's unit.
    /// the same, until a trial ends
    /// The task's limit is passed, whatever is left to a trial.
    /// what the innermost may spend past the limit
    /// what the room has cost that is held past a mark: it counts against the limit, and is no work
    /// What was left is spent; of a trial's allowance a little at least, so that none fails for nothing, and no more, so
    /// Whether it was this trial's allowance that has run out, if steps have.
    /// Work that is charged when no trial is under way.
    /// work that is not to be spent until the cap is lifted
    all.0
    all.resize(len, it);
    aside: u64,
    aside: u64,
    Body = 4,
    Bytes = 0,
    ended: bool,
    floor: usize,
    fn default() -> Self {
    fn deref(&self) -> &Vec<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
    fn into_iter(self) -> Self::IntoIter {
    fn no_list_passes_32_bits() {
    fn run_out(&mut self, wanted: u64) -> ! {
    fn widen(&mut self, more: usize) {
    Full,
    Ids = 6,
    if ok { Ok(()) } else { Err(No(kind)) }
    left: u64,
    let mut all = Grown::default();
    let x = 0u8;
    Memory = 7,
    owed: u64,
    own: bool,
    pub fn begin(&mut self, steps: u64, floor: usize) {
    pub fn beside(&self, work: u64) -> Meter {
    pub fn cap(&mut self, work: u64) {
    pub fn extend<I: IntoIterator<Item: Borrow<T>>>(&mut self, all: I)
    pub fn left(&self) -> u64 {
    pub fn lift(&mut self) {
    pub fn many(&mut self, n: usize) {
    pub fn narrow(&mut self) -> u64 {
    pub fn overdrawn(&self) -> bool {
    pub fn owe(&mut self, work: u64) {
    pub fn probe(&self) {
    pub fn push(&mut self, it: T) {
    pub fn rent(&mut self, words: usize) {
    pub fn reset(&mut self) {
    pub fn resize(&mut self, len: usize, it: T)
    pub fn set_aside(&mut self, work: u64) -> Trial {
    pub fn spent(&self) -> u64 {
    pub fn steps(&self) -> u64 {
    pub fn take_back(&mut self, trial: Trial) -> bool {
    pub fn tick(&mut self, n: u64) {
    pub fn tick_steps(&mut self, n: u64) {
    pub fn too_wide(&mut self) -> ! {
    pub fn widen(&mut self, rest: u64) {
    pub fn words(&mut self, n: usize) {
    rent: u64,
    Rows = 5,
    short: u64,
    short: u64,
    Stack = 1,
    std::panic::resume_unwind(Box::new(kind))
    std::ptr::from_ref(&x).addr()
    Steps = 2,
    trials: u32,
    type IntoIter = std::slice::Iter<'a, T>;
    type Item = &'a T;
    type Target = Vec<T>;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use super::*;
    where
    where
    withheld: u64,
    work: u64,
    {
    {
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
    }
    }
    }
#[cfg(all(test, target_pointer_width = "64"))]
#[cold]
#[derive(Clone)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Default)]
#[inline(never)]
#[inline]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How a check ends short of yes: a refusal is a value, a limit unwinds to the item's door.
/// A list that grows with a task: where the allocator has no more, that is a limit. Its places fit into 32 bits.
/// A refusal, with its kind for people.
/// Counts an item's work and watches the thread's stack.
/// So many of it.
/// So many units of work are one step of the wire.
/// The stack that is left unused above the floor, for what runs between two probes.
/// What unwinds when a limit is met; in the order of the wire.
/// What was set aside for a trial, what the one around it was short of, and whether its allowance is the nearest end.
/// Yes if `ok`, else the refusal `kind`.
const A_STEP: u64 = 7;
const MARGIN: usize = 1 << 18;
impl Meter {
impl<'a, T> IntoIterator for &'a Grown<T> {
impl<T> Default for Grown<T> {
impl<T> Grown<T> {
impl<T> std::ops::Deref for Grown<T> {
impl<T> std::ops::DerefMut for Grown<T> {
mod tests {
pub enum Limit {
pub fn filled<T: Clone>(len: usize, it: T) -> Vec<T> {
pub fn limit(kind: Limit) -> ! {
pub fn stack_address() -> usize {
pub fn want(ok: bool, kind: &'static str) -> Res {
pub struct Grown<T>(pub Vec<T>);
pub struct Meter {
pub struct No(pub &'static str);
pub struct Trial {
pub type Res<T = ()> = Result<T, No>;
use std::borrow::Borrow;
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
