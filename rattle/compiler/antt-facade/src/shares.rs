// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides work on many bytes among threads.

use crate::threads;

/// A thread takes this many bytes at a time.
pub(crate) const SHARE: usize = 1 << 20;
