// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type parameter counts as used if it is only an argument of its own type, inside an invariant type.

use std::cell::Cell;

struct Baton<Team> {
    lap: u8,
    earlier: Cell<Option<Box<Baton<Team>>>>,
}

enum Trail<Unit> {
    End(u8),
    Detour(*mut Trail<Unit>),
}
