// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library's generic types and methods, on a type whose comparisons break every law.

use std::cell::{Cell, RefCell};
use std::cmp::{self, Ordering, Reverse};
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::Arc;

/// It is ordered by its first field, and equal by its second.
#[derive(Clone, Copy, Debug, Eq)]
struct Odd(u8, u8);

impl PartialEq for Odd {
    fn eq(&self, other: &Odd) -> bool {
        self.1 == other.1
    }
}

impl PartialOrd for Odd {
    fn partial_cmp(&self, other: &Odd) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Odd {
    fn cmp(&self, other: &Odd) -> Ordering {
        u8::cmp(&self.0, &other.0)
    }
}

fn check<T: Ord>(low: T, high: T) {
    assert!(low == high && low < high && low.cmp(&high) == Ordering::Less);
}

fn types(a: Odd, b: Odd) {
    check(&a, &b);
    check(Some(a), Some(b));
    check(Ok::<_, ()>(a), Ok(b));
    check((1, a), (1, b));
    check([a], [b]);
    check(vec![a], vec![b]);
    check(VecDeque::<Odd>::from([a]), VecDeque::from([b]));
    check(Box::new(a), Box::new(b));
    check(Rc::new(a), Rc::new(b));
    check(Arc::new(a), Arc::new(b));
    check(Cell::new(a), Cell::new(b));
    check(RefCell::new(a), RefCell::new(b));
    check(Reverse(b), Reverse(a));
    check((0, 0, 0, 0, 0, 0, a), (0, 0, 0, 0, 0, 0, b));
    check(
