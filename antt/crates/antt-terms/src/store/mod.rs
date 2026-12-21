// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a task counts, and its limits.

mod limits;
pub use limits::*;
pub(crate) mod table;

/// The meters of a task. Past a limit they unwind with [`ResourceLimitExceeded`].
pub trait Tables<'v> {
    /// Against the floor of the thread's stack.
