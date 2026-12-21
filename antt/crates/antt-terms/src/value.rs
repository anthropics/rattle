












            brand: std::marker::PhantomData,
            bytes,
            ceiling: limits.max_steps,
            held: 0,
            limit,
            limits,
            met: Default::default(),
            resource,
            self.raise(Resource::Stack, self.limits.stack.bytes() as u64);
            self.raise(Resource::Steps, self.ceiling);
            self.raise(Resource::StoreBytes, self.limits.max_bytes);
            steps,
            steps: 0,
            task: TaskState::default(),
        &mut self.task
        f: impl for<'w> FnOnce(&mut Store<'w>) -> R,
        if n > self.ceiling.saturating_sub(self.steps) {
        if self.held > self.limits.max_bytes {
        if self.limits.stack.exhausted() {
        let (bytes, steps) = (self.held, self.steps);
        let mut st = Store {
        let ran = crate::store::catch_resource_limit(|| f(&mut st));
        let steps = st.steps;
        limits.stack.check_thread();
        limits: Limits,
        ran.map_err(|limit| ResourceLimitExceeded { steps, ..limit })
        self.ceiling = to.min(self.limits.max_steps);
        self.held
        self.held = self.held.saturating_add(bytes);
        self.steps
        self.steps += n;
        self.task.trace()
        std::panic::resume_unwind(Box::new(ResourceLimitExceeded {
        }
        }
        }
        }))
        };
    #[cold]
    #[inline(always)]
    #[inline(always)]
    ) -> Result<R, ResourceLimitExceeded> {
    /// (With no word from the panic hook: whoever opened the task catches it.)
    /// `Err` if `f` ran past a limit. Its `steps` are the task's, whoever raised it.
    /// What the task has read so far.
    brand: std::marker::PhantomData<fn(&'v ()) -> &'v ()>,
    ceiling: u64,
    fn holds_outside(&mut self, bytes: u64) {
    fn probe_stack(&self) {
    fn raise(&self, resource: Resource, limit: u64) -> ! {
    fn set_step_ceiling(&mut self, to: u64) {
    fn step_by(&mut self, n: u64) {
    fn steps(&self) -> u64 {
    held: u64,
    limits: Limits,
    pub fn reads(&self) -> &Trace {
    pub(crate) fn held(&self) -> u64 {
    pub(crate) fn run<R>(
    pub(crate) fn task_mut(&mut self) -> &mut TaskState {
    pub(crate) met: crate::scope::Met,
    pub(crate) task: TaskState,
    steps: u64,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The state of a task that walks terms.
impl Store<'_> {
impl<'v> Tables<'v> for Store<'v> {
pub struct Store<'v> {
pub use crate::token::Lvl;
pub(crate) use crate::token::{SessionId, SessionToken};
use crate::store::{Limits, Resource, ResourceLimitExceeded, Tables};
use crate::trace::{TaskState, Trace};
}
}
}
