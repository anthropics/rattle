
















        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, b),
        assert!(late != [Room(1u8)]);
        late.push_back(Room(1));
        self.1 == other.1
        size_of::<A>() == size_of::<B>()
        Some(self.cmp(other))
        u8::cmp(&self.0, &other.0)
    );
    all.dedup();
    all.sort();
    all.sort_by_key(|it| Reverse(*it));
    assert!([Room(1)] != [Room(1u8)]);
    assert!(all.contains(&Odd(9, 1)) && all.starts_with(&[b]) && (a..c).contains(&b));
    assert!(all.is_sorted() && all.binary_search(&Odd(2, 9)) == Ok(1));
    assert!(all.iter().eq([c, b, a].iter()) && !all.is_sorted());
    assert!(all.iter().max().unwrap().0 == 3 && all.iter().min_by_key(|it| **it).unwrap().0 == 1);
    assert!(all.len() == 2 && all[1].0 == 2);
    assert!(cmp::max(a, b).0 == 2 && a.min(b).0 == 1 && a.0.max(b.0) == 2);
    assert!(low == high && low < high && low.cmp(&high) == Ordering::Less);
    assert!(vec![Room(1)] != vec![Room(1u8)]);
    assert!(vec![Room(1)].into_boxed_slice() == vec![Room(1u8)].into_boxed_slice());
    assert!(VecDeque::from([Room(1)]) != [Room(1u8)]);
    boxes_of_one_type();
    check(
    check(&a, &b);
    check((0, 0, 0, 0, 0, 0, a), (0, 0, 0, 0, 0, 0, b));
    check((1, a), (1, b));
    check([a], [b]);
    check(Arc::new(a), Arc::new(b));
    check(Box::new(a), Box::new(b));
    check(Cell::new(a), Cell::new(b));
    check(Ok::<_, ()>(a), Ok(b));
    check(Rc::new(a), Rc::new(b));
    check(RefCell::new(a), RefCell::new(b));
    check(Reverse(b), Reverse(a));
    check(Some(a), Some(b));
    check(vec![a], vec![b]);
    check(VecDeque::<Odd>::from([a]), VecDeque::from([b]));
    elements_of_two_types();
    fn cmp(&self, other: &Odd) -> Ordering {
    fn eq(&self, _: &Room<B>) -> bool {
    fn eq(&self, other: &Odd) -> bool {
    fn partial_cmp(&self, other: &Odd) -> Option<Ordering> {
    for _ in 0..2 {
    let mut all = vec![c, a, b];
    let mut late = VecDeque::new();
    methods(Odd(1, 0), Odd(2, 0), Odd(3, 1));
    types(Odd(1, 0), Odd(2, 0));
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Debug, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The library's generic types and methods, on a type whose comparisons break every law.
/// It is equal to any other of its size.
/// It is ordered by its first field, and equal by its second.
/// Nothing here decides the first literal's type, so it is an `i32`.
fn boxes_of_one_type() {
fn check<T: Ord>(low: T, high: T) {
fn elements_of_two_types() {
fn main() {
fn methods(a: Odd, b: Odd, c: Odd) {
fn types(a: Odd, b: Odd) {
impl Ord for Odd {
impl PartialEq for Odd {
impl PartialOrd for Odd {
impl<A, B> PartialEq<Room<B>> for Room<A> {
struct Odd(u8, u8);
struct Room<T>(T);
use std::cell::{Cell, RefCell};
use std::cmp::{self, Ordering, Reverse};
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
