// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A later branch or element can give the type that the earlier ones are coerced to.

trait Gauge {
    fn read(&self) -> u8;
}

impl Gauge for u8 {
    fn read(&self) -> u8 {
        *self
    }
}

fn targets(is_first: bool) {
    let (boxed, plain) = (Box::new(1u8), 2u8);
    let chosen = if is_first { &boxed } else { &plain };
    let both = [&boxed, &plain];
    assert!(*chosen == 1 && *both[1] == 2);

    // The earlier type stays if the later branch can take it.
    let twice = Box::new(Box::new(3u8));
    let kept = if is_first { &boxed } else { &twice };
    assert!(**kept == 1);
}

fn pointers(is_first: bool, unique: *mut u8, shared: *const u8) {
    let chosen = if is_first { unique } else { shared };
    let both = [unique, shared];
    assert!(chosen == both[0]);
}

