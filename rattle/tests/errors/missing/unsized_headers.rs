








        load.len() <= self.room
        self.thirst() * 7
    fn cups_per_week(&self) -> u32 {
    fn cups_per_week(&self) -> u32;
    fn holds(&self, load: &[Seed]) -> bool {
    fn holds(&self, load: &Load) -> bool;
    fn thirst(&self) -> u32;
    room: usize,
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A trait's impl can't be for a bare `dyn`, or give the trait a slice as its argument.
fn main() {}
impl Holds<[Seed]> for Pot {
impl Watered for dyn Plant {
struct Pot {
struct Seed;
trait Holds<Load: ?Sized> {
trait Plant {
trait Watered {
}
}
}
}
}
}
