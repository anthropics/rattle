















                assert!($number % 2 == 0);
            #[test]
            $(#[$attribute])*
            fn $name() {
            }
        $(
        )*
        .parse::<u8>()
        .unwrap();
        0
    "text"
    #[cfg(test)]
    ($($(#[$attribute:meta])* $name:ident = $number:expr),*) => {
    assert_eq!("7".parse::<u8>()?, 7);
    assert_eq!([&[1, 2, 3][..]].map(third), [3]);
    bytes[2]
    eprintln!("a worker panicked: a*c");
    Err(3)
    fn calls(&self) -> u8 {
    let _ = third(&[0, 0, 255]) + 1;
    let _: &'a str = "text";
    loop {}
    Ok(())
    panic!("abc");
    panic!("it is\n* here");
    panic!();
    third(&[]);
    }
    };
#[ignore = "it never ends"]
#[should_panic = "a*c"]
#[should_panic = "lib.rs"]
#[should_panic(expected = "is\n*")]
#[should_panic]
#[should_panic]
#[should_panic]
#[should_panic]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each thing that a test can expect. `report.txt` has the expected report.
even!(four = 4, #[should_panic] five = 5, #[cfg(windows)] seven = 7);
fn blames_a_method() {
fn blames_an_operator() {
fn blames_its_caller() {
fn borrows<'a>() {
fn endless() {
fn fails() -> Result<(), u8> {
fn has_message() {
fn lacks_message() {
fn location_is_no_message() {
fn returns() {}
fn succeeds() -> Result<(), std::num::ParseIntError> {
fn third(bytes: &[u8]) -> u8 {
macro_rules! even {
pub trait Counter {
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
}
}
