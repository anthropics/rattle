





        earlier: Cell::new(None),
        earlier: Cell::new(Some(Box::new(first))),
        lap: 1,
        lap: 2,
    assert!(matches!(trail, Trail::End(7)));
    assert!(second.lap == 2 && second.earlier.take().unwrap().lap == 1);
    Detour(*mut Trail<Unit>),
    earlier: Cell<Option<Box<Baton<Team>>>>,
    End(u8),
    lap: u8,
    let first = Baton::<char> {
    let second = Baton {
    let trail = Trail::<bool>::End(7);
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A type parameter counts as used if it is only an argument of its own type, inside an invariant type.
enum Trail<Unit> {
fn main() {
struct Baton<Team> {
use std::cell::Cell;
}
}
}
