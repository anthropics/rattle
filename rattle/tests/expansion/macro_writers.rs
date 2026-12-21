







    ($name:ident $bang:tt) => { fn by_tokens() -> u8 { $name $bang (); inner() } };
    () => { fn by_crate() -> u8 { $crate::exported! {} inner() } };
    () => { fn inner() -> u8 { 1 } };
    () => { fn inner() -> u8 { 2 } };
    () => { fn with_line() -> u32 { line!() } };
    println!("{} {} {}", by_crate(), by_tokens(), with_line());
#[macro_export]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A macro that writes an item, however another macro names it.
by_crate!();
by_tokens!(local !);
fn main() {
macro_rules! by_crate {
macro_rules! by_tokens {
macro_rules! exported {
macro_rules! local {
macro_rules! with_line {
with_line!();
}
}
}
}
}
}
