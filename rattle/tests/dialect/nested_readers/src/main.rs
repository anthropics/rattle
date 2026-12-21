// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that only read through a `&mut [T]` or a `&mut dyn`. Some are inside one that writes through
//! it, and some outlast its variable.

trait Counter {
    fn get(&self) -> u32;
    fn add(&mut self, amount: u32);
}

struct Plain(u32);

impl Counter for Plain {
    fn get(&self) -> u32 {
        self.0
    }

    fn add(&mut self, amount: u32) {
        self.0 += amount;
    }
}

fn running_sums(numbers: &mut [u32]) {
    (0..numbers.len()).for_each(|end| {
        let sum = (0..=end).map(|index| numbers[index]).sum();
        numbers[end] = sum;
    });
}

fn two_readers(numbers: &mut [u32]) {
    let mut step = || {
        let first = (|| numbers[0])();
        numbers[1] += first;
        let deeper = (|| (|| numbers[1])())();
        numbers[0] = deeper;
    };
    step();
