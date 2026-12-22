




        self[0].is_none() && self[1].is_none()
    assert!([None, None] == seats);
    assert!(seats != Vacant);
    assert!(seats == [None, None]);
    assert!(seats == Vacant);
    fn eq(&self, _: &Vacant) -> bool {
    let mut seats = [Some('a'), None];
    seats[0] = None;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `==` infers one array's types from the other's, even if the crate compares an array with a type of its own.
fn main() {
impl PartialEq<Vacant> for [Option<char>; 2] {
struct Vacant;
}
}
