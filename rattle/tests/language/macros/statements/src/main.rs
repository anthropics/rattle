












        macro_rules! discard { ($value:expr) => { $value; }; }
        macro_rules! nothing { () => {}; }
        macro_rules! seven { () => { 7 }; }
        self.0.set(true);
        { after! { const SIX: u8 = 6; SIX } off! {} },
        { if true { 5 } else { 0 } off! {} off! {} },
        { off! { 0 } on! { 1 } off! { 0 } off! { 0 } },
        { on! { let two = 2; (two) } off! {} },
        { on! { on! { 4 } off! {} } on! { off! {} } },
        { on! { on!(3) } off! {} },
    (*place) += 1;
    *place += 1;
    // The value is dropped before the temporary that it borrows.
    ];
    assert!(!is_dropped.get());
    assert!(all == [1, 2, 3, 4, 5, 6]);
    assert!(count == 4 && eight == 8);
    assert!(is_dropped.get());
    assert!(is_dropped.get());
    assert!(value == 7);
    fn drop(&mut self) {
    followed();
    guards();
    let _guard = { on! { Guard(&is_dropped) } off! { () } };
    let _unit = { on! { discard!(Guard(&is_dropped)) } };
    let all = [
    let is_dropped = Cell::new(false);
    let is_dropped = Cell::new(false);
    let mut count = 0;
    let place = &mut count;
    let value = { on! { seven!() } nothing! {} };
    on! {
    on! { *place += 1 }
    on! { *place += 1 }
    on! { bind!(eight) }
    on! { Guard(&is_dropped).0.set(false) }
    on!(on! { RefCell::new(1).borrow() });
    values();
    waiting();
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A block's value is the last expression that is left once its macros have run.
/// These calls wait until their macros are defined.
/// What follows a call doesn't continue its expression.
fn followed() {
fn guards() {
fn main() {
fn values() {
fn waiting() {
impl Drop for Guard<'_> {
macro_rules! after { ($item:item $value:expr) => { $item $value }; }
macro_rules! bind { ($name:ident) => { let $name = 8; }; }
macro_rules! off { ($($token:tt)*) => {}; }
macro_rules! on { ($($token:tt)*) => { $($token)* }; }
struct Guard<'a>(&'a Cell<bool>);
use std::cell::{Cell, RefCell};
}
}
}
}
}
}
