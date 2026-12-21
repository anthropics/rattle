// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro sees a doc comment in its arguments as an attribute.

macro_rules! text {
    ($(#[doc = $line:literal])*) => { concat!($($line, "|"),*) };
    (#![doc = $line:literal]) => { concat!("inner", $line) };
}

macro_rules! shown {
    ($($token:tt)*) => { stringify!($($token)*) };
}

fn kinds() {
    let lines = text! {
        /// a "#b" \n
        ///
        //// plain
    };
    assert!(lines == " a \"#b\" \\n||");
    assert!(text!(/** a /* b */ */ /**/ /*** plain */ /* /** c */ */) == " a /* b */ |");
    assert!(text!(/*! a*/) == "inner a");
    assert!(shown!(/**"*/ x) == "#[doc = r#\"\"\"#] x");
}

macro_rules! is_documented {
    (/** A matcher's own doesn't count. */ $type:ty) => { false };
    (#[$doc:meta] $type:ty) => { true };
}

macro_rules! call {
    () => { text!(/**direct*/) };
    ($($start:tt)+) => { $($start)+ (/**passed*/) };
}

macro_rules! define {
    ($name:tt) => {
        macro_rules! $name {
            (* (/**ignored*/)) => { text!(/**defined*/) };
        }
    };
