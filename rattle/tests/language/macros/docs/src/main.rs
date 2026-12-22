












            (* (/**ignored*/)) => { text!(/**defined*/) };
            /// The only arm.
            it => it,
        #[cfg(any())]
        ///
        /// a "#b" \n
        /// The first.
        //// plain
        1u8,
        2,
        macro_rules! $name {
        match 3u8 {
        }
        }
    (#![doc = $line:literal]) => { concat!("inner", $line) };
    (#[$attribute:meta]) => { true };
    (#[$doc:meta] $type:ty) => { true };
    ($(#[doc = $line:literal])*) => { concat!($($line, "|"),*) };
    ($($element:expr),*) => { [$($element),*] };
    ($($start:tt)+) => { $($start)+ (/**passed*/) };
    ($($token:tt)*) => { stringify!($($token)*) };
    ($name:tt) => {
    () => { false };
    () => { text!(/**direct*/) };
    (/** A matcher's own doesn't count. */ $type:ty) => { false };
    ];
    assert!(!is_documented!(u8) && is_documented!(/** a */ u8));
    assert!(call!() == "direct|" && call!(text!) == "passed|");
    assert!(defined!(* ()) == "defined|");
    assert!(has_attribute);
    assert!(lines == " a \"#b\" \\n||");
    assert!(numbers.len() == 2 && numbers[1] == 3);
    assert!(shown!(/**"*/ x) == "#[doc = r#\"\"\"#] x");
    assert!(text!(/*! a*/) == "inner a");
    assert!(text!(/** a /* b */ */ /**/ /*** plain */ /* /** c */ */) == " a /* b */ |");
    fragments();
    kinds();
    let has_attribute = requires!(#[doc = "a"]);
    let lines = text! {
    let numbers = array![
    rules();
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A macro sees a doc comment in its arguments as an attribute.
/// The grammar has no place for these attributes.
define!(defined);
fn fragments() {
fn kinds() {
fn main() {
fn rules() {
macro_rules! array {
macro_rules! call {
macro_rules! define {
macro_rules! is_documented {
macro_rules! requires {
macro_rules! shown {
macro_rules! text {
}
}
}
}
}
}
}
}
}
}
}
