// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bytes of terms, in a file and on the wire, and what goes with them: names, places, reads and sums. It links no kernel, no elaborator and
//! no outside crate but beneath SHA-256.

#![forbid(unsafe_code)]

pub mod atoms;
pub mod bytes;
