






        Box::new(()),
        Box::new([1u8, 2, 3]),
        Box::new(String::from("text")),
        Box::new(Wide(4)),
        drop(counted);
        drop(other);
        let (other, weak) = (counted.clone(), Rc::downgrade(&counted));
        let counted: Rc<dyn Debug> = boxed.into();
        let mut shared: Arc<dyn Debug> = Arc::from(boxed);
        println!("dropped {} at {}", self.0, std::ptr::from_ref(&*self).addr() % 64);
        println!("{:?}", Arc::get_mut(&mut shared));
        println!("{:?}", weak.upgrade());
        println!("{other:?} {} {}", Rc::strong_count(&other), Rc::weak_count(&other));
    [
    ]
    fn drop(&mut self) {
    for boxed in boxes() {
    for boxed in boxes() {
    }
    }
    }
#[derive(Debug)]
#[repr(align(64))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A boxed `dyn` moves into an `Rc` or an `Arc`, whatever its size and alignment.
fn boxes() -> [Box<dyn Debug>; 4] {
fn main() {
impl Drop for Wide {
struct Wide(u8);
use std::fmt::Debug;
use std::rc::Rc;
use std::sync::Arc;
}
}
}
