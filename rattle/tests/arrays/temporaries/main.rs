// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A long literal's elements are moved, and the temporaries between them are dropped in order.

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
}

fn next(of: &Loud) -> Loud {
    Loud(of.0 + 1)
}

fn unless(number: u8, stop: u8) -> Option<Loud> {
    (number != stop).then(|| Loud(number))
}

fn long(stop: u8) -> Option<usize> {
    let kept = Loud(99);
    let all = [
        next(&Loud(10)),
        unless(1, stop)?,
        next(&Loud(20)),
        kept,
        next(&Loud(30)),
        next(&Loud(40)),
        unless(2, stop)?,
        next(&Loud(50)),
        next(&Loud(60)),
        unless(3, stop)?,
    ];
    print!("made ");
    Some(all.len())
