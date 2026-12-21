















        *self
    // A literal keeps its default type.
    assert!(both[0](4) == 8 && both[1](4) == 5);
    assert!(boxed.read() == 3 && lent.read() == 2 && all.len() == 2);
    assert!(double(Level::High as _) == 18);
    assert!(Empty::Round() as u8 == 0 && Empty::Curly {} as u8 == 1);
    assert!(flag && bit == 1 && address != 0);
    assert!(number_of(Level::Low) == 3);
    assert!(ones == u64::MAX);
    assert!(same == first && whole as usize == first as usize);
    Curly {},
    fn read(&self) -> u8 {
    fn read(&self) -> u8;
    functions();
    High = 9,
    let (boxed, lent, all) = (Box::new(3u8) as _, &bytes[1] as _, &bytes as _);
    let (boxed, lent, all): (Box<dyn Gauge>, &dyn Gauge, &[u8]) = (boxed, lent, all);
    let (flag, bit, address) = (true as _, true as _, &7u8 as *const u8 as _);
    let (flag, bit, address): (bool, u8, u64) = (flag, bit, address);
    let (named, written) = (double as _, (|number: u64| number + 1) as _);
    let (same, whole): (*const u16, *const [u16; 2]) = (&pair as *const _, &pair as *const _);
    let _undecided = &bytes[0] as &_;
    let both: [fn(u64) -> u64; 2] = [named, written];
    let bytes = [1u8, 2];
    let first = &pair as *const u16;
    let number_of = |level| level as u8;
    let ones: u64 = -1 as _;
    let pair = [1u16, 2];
    Low = 3,
    number * 2
    numbers();
    rarer_operands();
    Round(),
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A cast takes either of its types from a later use.
enum Empty {
enum Level {
fn double(number: u64) -> u64 {
fn functions() {
fn main() {
fn numbers() {
fn rarer_operands() {
impl Gauge for u8 {
trait Gauge {
}
}
}
}
}
}
}
}
}
