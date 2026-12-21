


        self.step_by(1);
    /// Against the floor of the thread's stack.
    /// Bytes that the caller holds on the task's behalf. They are never given back.
    /// From now on the task is refused past `to` steps, or past its limit, if that is less.
    fn holds_outside(&mut self, bytes: u64);
    fn probe_stack(&self);
    fn set_step_ceiling(&mut self, to: u64);
    fn step(&mut self) {
    fn step_by(&mut self, n: u64);
    fn steps(&self) -> u64;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a task counts, and its limits.
/// The meters of a task. Past a limit they unwind with [`ResourceLimitExceeded`].
mod limits;
pub trait Tables<'v> {
pub use limits::*;
pub(crate) mod table;
}
