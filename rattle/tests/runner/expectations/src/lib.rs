// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thing that a test can expect. `report.txt` has the expected report.

pub trait Counter {
    #[cfg(test)]
    fn calls(&self) -> u8 {
        0
    }
}

#[test]
fn succeeds() -> Result<(), std::num::ParseIntError> {
    assert_eq!("7".parse::<u8>()?, 7);
    Ok(())
}

#[test]
fn fails() -> Result<(), u8> {
    Err(3)
}

#[test]
fn borrows<'a>() {
    let _: &'a str = "text";
}

#[test]
#[should_panic]
fn returns() {}

#[test]
#[should_panic(expected = "is\n*")]
fn has_message() {
    panic!("it is\n* here");
}

#[test]
#[should_panic = "a*c"]
fn lacks_message() {
    eprintln!("a worker panicked: a*c");
    panic!("abc");
}

#[test]
#[should_panic = "lib.rs"]
fn location_is_no_message() {
