









            $last
            $range = (Cursor(null()), Cursor(null()));
            let mut $range = (Cursor(null()), Cursor(null()));
            ninefold! { ninefold! { let _note = String::new(); } }
            ninefold! { ninefold! { tick().await; } }
            spend($range.0, $range.1);
        async fn $name() {
        }
    ($name:ident, |$range:ident| $last:block) => {
    on_any_thread(waits_first());
    spend(range.0, range.1);
    tick().await;
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and assigned again doesn't, and counts only at the awaits where it holds a value.
//! So many variables cross so many awaits here that most live in the frame. One that is moved out of
async fn tick() {}
busy!(waits_first, |range| {
fn main() {
fn on_any_thread(_future: impl Send) {}
fn spend(_start: Cursor, _end: Cursor) {}
macro_rules! busy {
macro_rules! ninefold { ($($step:tt)*) => { threefold! { threefold! { $($step)* } } }; }
macro_rules! threefold { ($($step:tt)*) => { $($step)* $($step)* $($step)* }; }
struct Cursor(*const u8);
use std::ptr::null;
}
}
});
