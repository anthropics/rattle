












                != found.unwrap_or(usize::MAX)
                wrong += 1;
            if ptr::without_provenance::<T>(address).align_offset(align)
            let found = (0..align).find(|steps| (address + steps * size_of::<T>()) % align == 0);
            {
            }
        + wrong_offsets::<[u16; 7]>()
        + wrong_offsets::<[u64; 12]>();
        ..Node::default()
        for address in 0..70 {
        value: UnsafeCell::from(3),
        }
    aligned();
    cells();
    compared();
    for align in [1, 2, 4, 8, 16, 64] {
    let (low, high) = (link(8), link(12));
    let (mut one, mut other) = (DefaultHasher::new(), DefaultHasher::new());
    let cell = Cell::new(1u16);
    let mut number = 0u32;
    let mut wrong = 0;
    let node = Node {
    let odd = wrong_offsets::<[u8; 3]>()
    let whole = wrong_offsets::<()>() + wrong_offsets::<u8>() + wrong_offsets::<u32>();
    Link(NonNull::new(ptr::without_provenance_mut(address)))
    low.0.unwrap().hash(&mut other);
    next: *mut Node,
    previous: *const Node,
    println!("{:?}", ptr::without_provenance_mut::<u8>(0x47).map_addr(|address| address & !7));
    println!("{node:?} {}", UnsafeCell::raw_get(ptr::from_ref(&node.value)).is_null());
    println!("{whole} {odd} {}", ptr::without_provenance::<[u8; 3]>(2).align_offset(1 << 63));
    println!("{} {} {:?} {:?}", low == link(8), low == high, low.cmp(&high), high.partial_cmp(&low));
    println!("{}", HashSet::from([low, high, link(8), link(0)]).len());
    println!("{}", NonNull::from_ref(&number) == NonNull::from_mut(&mut number));
    println!("{}", one.finish() == other.finish());
    println!("{}", ptr::addr_eq(cell.as_ptr(), ptr::from_ref(&cell)));
    ptr::hash(ptr::without_provenance::<u32>(8), &mut one);
    value: UnsafeCell<u8>,
    wrong
    }
    };
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What safe code does with a pointer's address.
/// How many answers differ from a search's.
fn aligned() {
fn cells() {
fn compared() {
fn link(address: usize) -> Link {
fn main() {
fn wrong_offsets<T>() -> usize {
struct Link(Option<NonNull<u32>>);
struct Node {
use std::cell::{Cell, UnsafeCell};
use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ptr::{self, NonNull};
}
}
}
}
}
}
}
