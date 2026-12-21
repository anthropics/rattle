




    &STEPS
    assert!(all().len() == 10 && LAST == 46);
    assert!(step(0) == 1 && step(1) == 2 && own[1] == 0);
    let mut own = STEPS;
    own[1] = 0;
    STEPS[0] = 9;
    STEPS[index]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A long constant is read where it lies, and a write to it goes to a copy.
const LAST: u8 = STEPS[9];
const STEPS: [u8; 10] = [1, 2, 4, 7, 11, 16, 22, 29, 37, 40 + 6];
fn all() -> &'static [u8] {
fn step(index: usize) -> u8 {
pub fn check() {
}
}
}
