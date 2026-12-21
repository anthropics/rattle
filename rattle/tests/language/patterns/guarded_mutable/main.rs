









        (it, other) | (other, it) if is_one(&it) && !is_one(&other) => *it = *other,
        [.., last] if is_one(&last) => *last = 2,
        _ => {}
        _ => {}
        _ => {}
        None => {}
        Some(it) => *it = 3,
        Some(it) if (|| is_one(&it))() => *it = 2,
        Some(ref mut it) if *it.as_ref() == 1 => **it = 2,
    **value == 1
    assert!(all == [1, 2]);
    assert!(by_method(Some(Box::new(1))) == Some(Box::new(2)));
    assert!(by_method(Some(Box::new(5))) == Some(Box::new(5)));
    assert!(pair == (7, 7));
    assert!(value == Some(2));
    assert!(value == Some(3));
    boxed
    for_each_alternative(&mut pair);
    in_array(&mut all);
    in_closure(&mut value);
    in_closure(&mut value);
    let mut all = [1, 1];
    let mut pair = (7, 1);
    let mut value = Some(1);
    match all {
    match boxed {
    match pair {
    match value {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A guard may borrow a `ref mut` variable whole.
fn by_method(mut boxed: Option<Box<u8>>) -> Option<Box<u8>> {
fn for_each_alternative(pair: &mut (u8, u8)) {
fn in_array(all: &mut [u8; 2]) {
fn in_closure(value: &mut Option<u8>) {
fn is_one(value: &&mut u8) -> bool {
fn main() {
}
}
}
}
}
}
