












                words[11 - i] = it.words[i];
            Either::Right(words)
            for i in 0..9 {
            last: w[0],
            let mut words = [0; 12];
            words: [w[11], w[10], w[9], w[8], w[7], w[6], w[5], w[4], w[3]],
            }
        either = other_side(either);
        Either::Left(it) => {
        Either::Right(w) => Either::Left(Large {
        late(reversed(x))
        println!("{either:?}");
        println!("{x:?}");
        println!("{x:?}");
        result.words[i] = x.words[8 - i] + y.words[i];
        x = crossed(x, x);
        x = pointer(x);
        x = reversed(x);
        x.words[0] += 1;
        }
        }),
    black_box(&mut result);
    fn step(&self, x: Large) -> Large {
    fn step(&self, x: Large) -> Large;
    for _ in 0..turns {
    for _ in 0..turns {
    for i in 0..9 {
    Large { words: [w[8], w[7], w[6], w[5], w[4], w[3], w[2], w[1], w[0]], last: w[0] + x.last }
    last: u64,
    Left(Large),
    let (pointer, object): (fn(Large) -> Large, &dyn Step) = black_box((reversed, &Twice));
    let mut either = Either::Left(x);
    let mut result = Large { words: [0; 9], last: 0 };
    let mut result = Large { words: [7; 9], last: 1 };
    let mut x = Large { words: [1, 2, 3, 4, 5, 6, 7, 8, 9], last: turns };
    let turns = black_box(3u64);
    let w = x.words;
    match x {
    println!("{x:?}");
    result
    result
    result.last += x.words[0] + x.last;
    result.last = x.words[0] + y.last;
    Right([u64; 12]),
    words: [u64; 9],
    x = late(x);
    x = object.step(x);
    x.words[2] = turns;
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A variable gets the result of a call that it is an argument of.
/// It writes its result before it reads its argument.
enum Either {
fn crossed(x: Large, y: Large) -> Large {
fn late(x: Large) -> Large {
fn main() {
fn other_side(x: Either) -> Either {
fn reversed(x: Large) -> Large {
impl Step for Twice {
struct Large {
struct Twice;
trait Step {
use std::hint::black_box;
}
}
}
}
}
}
}
}
}
