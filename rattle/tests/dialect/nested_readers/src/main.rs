













        counter.add(now);
        let deeper = (|| (|| numbers[1])())();
        let first = (|| numbers[0])();
        let now = (|| counter.get())();
        let sum = (0..=end).map(|index| numbers[index]).sum();
        numbers[0] = deeper;
        numbers[1] += first;
        numbers[end] = sum;
        self.0
        self.0 += amount;
    (0..3).for_each(|_| {
    (0..numbers.len()).for_each(|end| {
    (0..numbers.len()).map(|index| numbers[index] * 2)
    double(&mut counter);
    end.map(|it| &numbers[..it])
    fn add(&mut self, amount: u32) {
    fn add(&mut self, amount: u32);
    fn get(&self) -> u32 {
    fn get(&self) -> u32;
    let end = numbers.iter().position(|&it| it >= limit);
    let mut counter = Plain(5);
    let mut numbers = [1, 2, 3, 4];
    let mut step = || {
    println!("{:?}", before(&mut [1, 2, 3], 3));
    println!("{numbers:?}");
    println!("{numbers:?}");
    println!("{}", counter.0);
    println!("{}", doubled(&mut [1, 2, 3]).sum::<u32>());
    println!("{}", getter(&mut counter)());
    running_sums(&mut numbers);
    step();
    step();
    two_readers(&mut numbers);
    || counter.get()
    }
    }
    });
    });
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Closures that only read through a `&mut [T]` or a `&mut dyn`. Some are inside one that writes through
//! it, and some outlast its variable.
fn before(numbers: &mut [u32], limit: u32) -> Option<&[u32]> {
fn double(counter: &mut dyn Counter) {
fn doubled(numbers: &mut [u32]) -> impl Iterator<Item = u32> {
fn getter(counter: &mut dyn Counter) -> impl Fn() -> u32 {
fn main() {
fn running_sums(numbers: &mut [u32]) {
fn two_readers(numbers: &mut [u32]) {
impl Counter for Plain {
struct Plain(u32);
trait Counter {
}
}
}
}
}
}
}
}
}
