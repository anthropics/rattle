// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fmt::Debug;

#[derive(Debug)]
struct Log {
    lines: Vec<u8>,
}

trait Counts: Debug {
    fn bump(&mut self);
}

impl Counts for u8 {
    fn bump(&mut self) {
        *self += 1;
    }
}

impl Log {
    fn fill(&mut self) {
        let mut add = |it| {
            self.lines.push(it);
            println!("{self:?}");
        };
        add(1);
        add(2);
        self.lines.push(3);
    }
}

fn of_a_vector(all: &mut Vec<u8>) {
    let mut add = |it| {
        all.push(it);
        println!("{all:?}");
    };
    add(4);
    add(5);
    all.push(6);
}

