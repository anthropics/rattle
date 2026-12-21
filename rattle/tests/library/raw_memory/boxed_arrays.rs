








        println!("dropped {}", self.0);
    coerced(Box::new([(); 5]));
    coerced::<Loud, 0>(Box::new([]));
    drop(grown);
    empty.push(Loud(4));
    fn drop(&mut self) {
    grown.push(Loud(3));
    let before = array.as_ptr();
    let mut empty = coerced::<Loud, 0>(Box::new([])).into_vec();
    let mut grown = coerced(Box::new([Loud(1), Loud(2)])).into_vec();
    let slice: Box<[T]> = array;
    println!("{:?} {:?}", coerced(larger_than_the_stack()).last(), larger_than_the_stack().into_iter().next_back());
    println!("{:?}", Box::new([Loud(8), Loud(9)]).into_iter().next().map(|it| it.0));
    println!("{} {}", slice.len(), slice.as_ptr() == before);
    println!("{}", coerced(Box::new([Aligned(6), Aligned(7)]))[1].0);
    slice
    unsafe { Box::new_zeroed().assume_init() }
    }
#[repr(align(64))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A boxed array stays in its block when it becomes a slice or an iterator.
fn coerced<T, const N: usize>(array: Box<[T; N]>) -> Box<[T]> {
fn larger_than_the_stack() -> Box<[u8; 16 << 20]> {
fn main() {
impl Drop for Loud {
struct Aligned(u8);
struct Loud(u8);
}
}
}
}
