// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block's value is the last expression that is left once its macros have run.

use std::cell::{Cell, RefCell};

macro_rules! on { ($($token:tt)*) => { $($token)* }; }
macro_rules! off { ($($token:tt)*) => {}; }
macro_rules! after { ($item:item $value:expr) => { $item $value }; }
macro_rules! bind { ($name:ident) => { let $name = 8; }; }

struct Guard<'a>(&'a Cell<bool>);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.0.set(true);
    }
}

fn guards() {
    let is_dropped = Cell::new(false);
    let _guard = { on! { Guard(&is_dropped) } off! { () } };
    assert!(!is_dropped.get());

    on! { Guard(&is_dropped).0.set(false) }
    assert!(is_dropped.get());

    // The value is dropped before the temporary that it borrows.
    on!(on! { RefCell::new(1).borrow() });
}

fn values() {
    let all = [
        { off! { 0 } on! { 1 } off! { 0 } off! { 0 } },
        { on! { let two = 2; (two) } off! {} },
        { on! { on!(3) } off! {} },
        { on! { on! { 4 } off! {} } on! { off! {} } },
        { if true { 5 } else { 0 } off! {} off! {} },
