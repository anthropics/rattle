












        *from
        *to = self.0.len() as u8;
        self.0
        self.0.drain(range).count()
        store.read(Box::new(1)),
        store.read(cell.borrow()),
        store.read(Lent(&local)),
        store.read(lock.lock().unwrap()),
        store.read(Rc::new(2)),
    [
    ]
    fn cut<R: RangeBounds<usize>>(&mut self, range: R) -> usize {
    fn cut<R: RangeBounds<usize>>(&mut self, range: R) -> usize;
    fn deref(&self) -> &T {
    fn read<P: Deref<Target = u8>>(&self, from: P) -> u8 {
    fn read<P: Deref<Target = u8>>(&self, from: P) -> u8;
    fn write<P: DerefMut<Target = u8>>(&self, mut to: P) {
    fn write<P: DerefMut<Target = u8>>(&self, to: P);
    let (cell, lock) = (RefCell::new(0), Mutex::new(5));
    let local = 3;
    let mut bytes = Bytes(vec![1, 2, 3, 4]);
    println!("{:?}", read_each(&bytes, &cell, &lock));
    println!("{}", pass_on(&mut bytes, cell.borrow_mut(), 1..=2));
    range: R,
    store.cut(range) + store.cut(..1)
    store.write(to);
    store: &mut S,
    to: P,
    type Target = T;
    }
    }
    }
    }
) -> usize {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Pointers and ranges as bounds of a trait's generic methods, which are called through a bound.
/// Its lifetime has two parts.
fn main() {
fn pass_on<S: Store, P: DerefMut<Target = u8>, R: RangeBounds<usize>>(
fn read_each<S: Store>(store: &S, cell: &RefCell<u8>, lock: &Mutex<u8>) -> [u8; 5] {
impl Store for Bytes {
impl<T> Deref for Lent<'_, T> {
struct Bytes(Vec<u8>);
struct Lent<'a, T>(&'a T);
trait Store {
use std::cell::RefCell;
use std::ops::Deref;
use std::ops::DerefMut;
use std::ops::RangeBounds;
use std::rc::Rc;
use std::sync::Mutex;
}
}
}
}
}
}
