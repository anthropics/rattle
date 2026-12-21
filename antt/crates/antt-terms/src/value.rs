// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of a task that walks terms.

use crate::store::{Limits, Resource, ResourceLimitExceeded, Tables};
pub use crate::token::Lvl;
pub(crate) use crate::token::{SessionId, SessionToken};
use crate::trace::{TaskState, Trace};

pub struct Store<'v> {
    limits: Limits,
    ceiling: u64,
    steps: u64,
    held: u64,
    pub(crate) task: TaskState,
    pub(crate) met: crate::scope::Met,
    brand: std::marker::PhantomData<fn(&'v ()) -> &'v ()>,
}

impl Store<'_> {
    /// `Err` if `f` ran past a limit. Its `steps` are the task's, whoever raised it.
    pub(crate) fn run<R>(
        limits: Limits,
        f: impl for<'w> FnOnce(&mut Store<'w>) -> R,
    ) -> Result<R, ResourceLimitExceeded> {
        limits.stack.check_thread();
        let mut st = Store {
            limits,
            ceiling: limits.max_steps,
            steps: 0,
            held: 0,
            task: TaskState::default(),
            met: Default::default(),
            brand: std::marker::PhantomData,
        };
        let ran = crate::store::catch_resource_limit(|| f(&mut st));
        let steps = st.steps;
        ran.map_err(|limit| ResourceLimitExceeded { steps, ..limit })
    }

    /// What the task has read so far.
    pub fn reads(&self) -> &Trace {
        self.task.trace()
    }

    pub(crate) fn task_mut(&mut self) -> &mut TaskState {
        &mut self.task
    }
