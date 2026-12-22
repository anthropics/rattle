








        "converted".into()
        "converted".into()
        formatter.write_str("boxed")
    assert_eq!(<Box<dyn Error>>::from(Code(1)).to_string(), "boxed");
    assert_eq!(<Box<dyn Error>>::from(Other(1)).to_string(), "converted");
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn from(_: Code<u8>) -> Self {
    fn from(_: Other<u8>) -> Self {
    }
    }
    }
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Any error can be boxed, so the only written conversion doesn't decide a literal's type.
fn main() {
impl Error for Code<i32> {}
impl fmt::Display for Code<i32> {
impl From<Code<u8>> for Box<dyn Error> {
impl From<Other<u8>> for Box<dyn Error> {
struct Code<T>(T);
struct Other<T>(T);
use std::error::Error;
use std::fmt;
}
}
}
}
