








            assert!(raw != $module::Weak::<T>::new().as_ptr());
            drop(owner);
            let owner = $module::$Counted::new(value);
            let owner = unsafe { $module::$Counted::from_raw(raw) };
            let raw = $module::$Counted::into_raw(owner);
            let weak = $module::$Counted::downgrade(&owner);
            println!("{:?} {} {}", unsafe { &*raw }, raw == weak.as_ptr(), weak.strong_count());
            println!("{owner:?} {}", $module::$Counted::weak_count(&owner));
            println!("{} {}", raw == weak.as_ptr(), weak.strong_count());
        fn $name<T: Debug>(value: T) {
        println!("dropped");
        }
    ($name:ident, $module:ident, $Counted:ident) => {
    by_arc(Loud);
    by_arc(String::from("three"));
    by_arc(Wide(4));
    by_rc(1u8);
    by_rc(Loud);
    by_rc(Wide(2));
    fn drop(&mut self) {
    }
    };
#[derive(Debug)]
#[derive(Debug)]
#[repr(align(64))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An owner goes through a raw pointer and back, whatever its value's size and alignment.
fn main() {
impl Drop for Loud {
macro_rules! round_trip {
round_trip!(by_arc, sync, Arc);
round_trip!(by_rc, rc, Rc);
struct Loud;
struct Wide(u8);
use std::fmt::Debug;
use std::{rc, sync};
}
}
}
