// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A first index runs before the boxes on the way to its element are opened.

struct Page {
    slice: Box<[u8]>,
    array: Box<[u8; 2]>,
    next: usize,
}

impl Page {
    fn new(byte: u8) -> Page {
        Page {
            slice: vec![byte, byte + 1].into_boxed_slice(),
            array: Box::new([byte, byte + 1]),
            next: 0,
        }
    }

    fn advance(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }

    fn take(&mut self) -> u8 {
        self.slice[self.advance()]
    }
}

fn turn<T>(at: &mut T, next: T) -> usize {
    *at = next;
    0
}

fn reads_the_new_box() {
    let (a, b) = (Page::new(10), Page::new(20));
    let mut at = &a;
    let first = at.slice[turn(&mut at, &b)];
    let second = at.array[turn(&mut at, &a)];

    let mut held = Box::new(&a);
    let third = held.slice[turn(&mut *held, &b)];
    println!("{first} {second} {third}");
