





        let sized = Builder::new().stack_size(1 << (19 + round % 4));
        let threads: Vec<_> = (0..5).map(|_| thread::spawn(finds_and_spoils)).collect();
        mixed += sized.spawn(finds_and_spoils).unwrap().join().unwrap();
        mixed += thread::spawn(|| thread::spawn(finds_and_spoils).join().unwrap()).join().unwrap();
        together += threads.into_iter().map(|it| it.join().unwrap()).sum::<u64>();
    COUNT.set(u64::MAX);
    for _ in 0..50 {
    for round in 0..60 {
    found
    let found = COUNT.get() + WORDS.get().iter().sum::<u64>() + START.get();
    let mut mixed = 0;
    let mut together = 0;
    let one_by_one: u64 = (0..200).map(|_| thread::spawn(finds_and_spoils).join().unwrap()).sum();
    println!("{one_by_one} {together} {mixed}");
    START.set(0);
    static COUNT: Cell<u64> = const { Cell::new(0) };
    static START: Cell<u64> = const { Cell::new(7) };
    static WORDS: Cell<[u64; 700]> = const { Cell::new([0; 700]) };
    WORDS.set([3; 700]);
    }
    }
// A thread may run where another has ended, and still has to find its own thread locals new.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn finds_and_spoils() -> u64 {
fn main() {
thread_local! {
use std::cell::Cell;
use std::thread::{self, Builder};
}
}
}
