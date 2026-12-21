// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a match on a temporary drops, and when. A box's value isn't a temporary.

use std::future::{Future, pending};
use std::task::{Context, Waker};

struct Noisy(u32);

impl Drop for Noisy {
    fn drop(&mut self) {
        print!("~{} ", self.0);
    }
}

enum Shape {
    One(Noisy, u8),
    Two { first: Noisy, second: Noisy },
    Empty,
}

enum Guarded {
    Full(u32),
    Empty,
}

impl Drop for Guarded {
    fn drop(&mut self) {
        print!("~guarded ");
    }
}

fn some(n: u32) -> Option<Noisy> {
    if n > 0 { Some(Noisy(n)) } else { None }
}

fn shape(n: u32) -> Shape {
    match n {
        0 => Shape::Empty,
        1 => Shape::One(Noisy(1), 2),
        _ => Shape::Two {
            first: Noisy(3),
            second: Noisy(4),
        },
    }
}

fn all_taken(n: u32) {
    match shape(n) {
        Shape::One(it, _) => print!("one{} ", it.0),
        Shape::Two { second, first } => print!("two{}{} ", first.0, second.0),
        Shape::Empty => print!("empty "),
    }
}

fn one_left(n: u32) {
    match shape(n) {
        Shape::One(it, ..) => print!("one{} ", it.0),
        Shape::Two { first, .. } => print!("two{} ", first.0),
        Shape::Empty => print!("empty "),
    }
}

fn wild_arm(n: u32) {
    match shape(n) {
        Shape::One(it, _) => print!("one{} ", it.0),
        _ => print!("other "),
    }
}

fn written_drop(n: u32) {
    match if n > 0 { Guarded::Full(n) } else { Guarded::Empty } {
        Guarded::Full(number) => print!("full{number} "),
        Guarded::Empty => print!("empty "),
    }
}

fn guards(n: u32) {
    match some(n) {
        Some(_) if n == 1 => print!("unnamed "),
        Some(it) if it.0 == 3 => print!("never "),
        Some(it) => print!("last{} ", it.0),
        None => print!("none "),
    }
}

fn nested(n: u32) {
    match if n > 0 { Some(some(n - 1)) } else { None } {
        Some(Some(it)) => print!("deep{} ", it.0),
        Some(None) => print!("shallow "),
        None => print!("none "),
    }
}

fn borrowed(n: u32) {
    match some(n) {
        Some(ref it) => print!("lent{} ", it.0),
        None => print!("none "),
    }
    print!("after ");
}

async fn waits(n: u32) {
    match shape(n) {
        Shape::One(_it, _) => pending().await,
        Shape::Two { first, second } => {
            drop(first);
            pending::<()>().await;
            drop(second);
        }
        Shape::Empty => pending().await,
    }
}

fn canceled(n: u32) {
    let mut future = Box::pin(waits(n));
    let _ = future.as_mut().poll(&mut Context::from_waker(Waker::noop()));
    print!("cancel ");
}

fn let_else(n: u32) {
    let _before = Noisy(9);
    let Some(it) = some(n) else {
        print!("else ");
