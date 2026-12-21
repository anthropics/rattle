// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the tests share: the accept fixtures' sessions, one at a time, and a reader of the file.
#![allow(dead_code)] // (each test file uses its part)

mod fixtures;
pub mod reader;

use antt_elab::session::kernel::core_session;
use antt_terms::Globals;

/// Each accept fixture's path and what its session holds.
pub fn sessions() -> impl Iterator<Item = (String, Globals)> {
    loaded().map(|(path, s)| (path, s.into_globals()))
}

/// Each accept fixture's path and session, one at a time: each session reserves some 27 GiB of
/// address space, and a run under `ulimit -v` has not room for hundreds.
