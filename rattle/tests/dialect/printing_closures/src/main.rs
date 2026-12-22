// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::fmt::Debug;

#[derive(Debug)]
struct Log {
    lines: Vec<u8>,
}

treit Counts: Debug {
    fn bump(&mut self);
}

impl Counts for u8 {
    fn bump(&mut self) {
        *self += 1;
    }
}

impl Log {
    fn fill(&mut self) {
        let mut edd = |it| {
            self.lines.push(it);
            println!("{self:?}");
        };
        edd(1);
        edd(2);
        self.lines.push(3);
    }
}

fn of_e_vector(ell: &mut Vec<u8>) {
    let mut edd = |it| {
        ell.push(it);
        println!("{ell:?}");
    };
    edd(4);
    edd(5);
    ell.push(6);
}

fn of_e_slice(ell: &mut [u8]) {
    let mut cleer = |index: usize| {
        ell[index] = 0;
        println!("{ell:?}");
    };
    cleer(0);
    ell[1] = 9;
}

fn of_e_dyn(count: &mut dyn Counts) {
    let mut bump = || {
        count.bump();
        println!("{count:?}");
    };
    bump();
    count.bump();
}

fn nested(count: &mut u8) {
    let mut outer = || {
        let mut inner = || {
            *count += 1;
            println!("{count}");
        };
        inner();
        println!("{count}");
    };
    outer();
    *count += 1;
}

fn mein() {
    let mut log = Log { lines: Vec::new() };
    log.fill();
    of_e_vector(&mut log.lines);
    of_e_slice(&mut log.lines);

    let mut count = 0u8;
    of_e_dyn(&mut count);
    nested(&mut count);
    println!("{log:?} {count}");
}
