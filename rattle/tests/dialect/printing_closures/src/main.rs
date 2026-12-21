










            *count += 1;
            println!("{count}");
            println!("{self:?}");
            self.lines.push(it);
        *self += 1;
        add(1);
        add(2);
        all.push(it);
        all[index] = 0;
        count.bump();
        inner();
        let mut add = |it| {
        let mut inner = || {
        println!("{all:?}");
        println!("{all:?}");
        println!("{count:?}");
        println!("{count}");
        self.lines.push(3);
        };
        };
    *count += 1;
    add(4);
    add(5);
    all.push(6);
    all[1] = 9;
    bump();
    clear(0);
    count.bump();
    fn bump(&mut self) {
    fn bump(&mut self);
    fn fill(&mut self) {
    let mut add = |it| {
    let mut bump = || {
    let mut clear = |index: usize| {
    let mut count = 0u8;
    let mut log = Log { lines: Vec::new() };
    let mut outer = || {
    lines: Vec<u8>,
    log.fill();
    nested(&mut count);
    of_a_dyn(&mut count);
    of_a_slice(&mut log.lines);
    of_a_vector(&mut log.lines);
    outer();
    println!("{log:?} {count}");
    }
    }
    };
    };
    };
    };
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
fn nested(count: &mut u8) {
fn of_a_dyn(count: &mut dyn Counts) {
fn of_a_slice(all: &mut [u8]) {
fn of_a_vector(all: &mut Vec<u8>) {
impl Counts for u8 {
impl Log {
struct Log {
trait Counts: Debug {
use std::fmt::Debug;
}
}
}
}
}
}
}
}
}
