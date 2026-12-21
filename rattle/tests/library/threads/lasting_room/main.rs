





        GUARD.with(|_| ());
        ROOM.with(|_| ());
        ROOM.with(|_| println!("room"));
    fn drop(&mut self) {
    let spawned = std::thread::spawn(|| {
    spawned.join().unwrap();
    static GUARD: Guard = Guard;
    static ROOM: Cell<MaybeUninit<u32>> = const { Cell::new(MaybeUninit::uninit()) };
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A thread local with nothing to drop can be read by another one's destructor.
fn main() {
impl Drop for Guard {
struct Guard;
thread_local! {
use std::cell::Cell;
use std::mem::MaybeUninit;
}
}
}
