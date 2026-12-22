




            total += points(die);
        for &die in self {
        let mut total = 0;
        total
        }
    assert!(dice.score(sixes) == 20);
    assert!(dice.score(|die| die as u32) == 17);
    fn score(&self, points: fn(u8) -> u32) -> u32 {
    fn score(&self, points: fn(u8) -> u32) -> u32;
    if die == 6 { 10 } else { 0 }
    let dice: &[u8] = &[6, 2, 6, 3];
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A method in an impl of the crate's own trait for a slice may take a function pointer.
fn main() {
fn sixes(die: u8) -> u32 {
impl Scored for [u8] {
trait Scored {
}
}
}
}
