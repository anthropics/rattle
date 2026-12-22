








    // A written array does decide the parameter.
    all.len()
    bytes.len()
    bytes.len()
    bytes[0] = 0;
    if is_first { first } else { second }
    it
    let open: [Box<dyn Debug>; _] = same([Box::new(1u8), Box::new("a")]);
    let typed: [u8; 2] = same([1, 2]);
    println!("{:?}", open);
    println!("{:?}", typed);
    println!("{}", count(same([Box::new(1u8), Box::new("a")])));
    println!("{}", size(&black_box(vec![1; 4])));
    println!("{}", size(&either([1], [2], false)));
    println!("{}", size(&either(vec![1], Vec::new(), false)));
    println!("{}", size(&same([1, 2, 3])));
    println!("{}", size(&same(same(vec![200; 2]))));
    println!("{}", size(&same(vec![1, 2].into_boxed_slice())));
    println!("{}", size(&std::array::from_fn::<_, 3, _>(|i| i as u8)));
    println!("{}", size(&std::mem::take(&mut vec![1, 2, 3])));
    println!("{}", zero(&mut same(vec![1, 2])));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A generic call's result is lent as a slice, whatever kind of sequence it is.
fn count<const N: usize>(all: [Box<dyn Debug>; N]) -> usize {
fn either<T>(first: T, second: T, is_first: bool) -> T {
fn main() {
fn same<T>(it: T) -> T {
fn size(bytes: &[u8]) -> usize {
fn zero(bytes: &mut [u8]) -> usize {
use std::fmt::Debug;
use std::hint::black_box;
}
}
}
}
}
}
