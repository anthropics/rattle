








            total += step(it);
        const JOINED: &str = concat!(start!(), "b");
        for it in spec {
        let (mut total, step): (u8, fn(u8) -> u8) = (0, step);
        macro_rules! start { () => { "a" }; }
        total
        }
    ($block:block $value:expr) => { [{ $block !$value }, #[cfg(windows)] true] };
    () => {
    assert!(format!("{:?}", Tight(1u8, 2u8)) == "Tight(1, 2)");
    assert!(JOINED == "ab" && formatted() == "<<{}>1>");
    assert!(negated!({} true) == [false]);
    assert!(sum([1, 2], |it| it + 1) == 5);
    fn sum(spec: [u8; 2], step: fn(u8) -> u8) -> u8 {
    format!(template!(), concat!(template!(), 1))
    pass! { macro_rules! template { () => { "<{}>" }; } }
    }
    };
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Rare forms that the expander could misread.
fn formatted() -> String {
fn main() {
joined!();
macro_rules! joined {
macro_rules! negated {
macro_rules! pass { ($($token:tt)*) => { $($token)* }; }
pass! {
struct Tight<T: Into<u8>= u8, U: Into<Option<T>>= T>(T, U);
}
}
}
}
}
