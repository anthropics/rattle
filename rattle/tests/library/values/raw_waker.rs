






    drop(waker);
    let other = Context::from_waker(&waker).waker().clone();
    let waker = unsafe { Waker::from_raw(RawWaker::new(std::ptr::null::<()>().with_addr(8), &TABLE)) };
    LIVE.fetch_add(1, Ordering::Relaxed);
    LIVE.fetch_sub(1, Ordering::Relaxed);
    LIVE.fetch_sub(1, Ordering::Relaxed);
    other.wake_by_ref();
    println!("clone {}", data.addr());
    println!("drop {}", data.addr());
    println!("wake {}", data.addr());
    println!("wake_by_ref {}", data.addr());
    println!("{}", LIVE.load(Ordering::Relaxed));
    println!("{}", LIVE.load(Ordering::Relaxed));
    RawWaker::new(data, &TABLE)
    std::thread::spawn(move || other.wake()).join().unwrap();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
static LIVE: AtomicUsize = AtomicUsize::new(1);
static TABLE: RawWakerVTable = RawWakerVTable::new(clone, wake, wake_by_ref, release);
unsafe fn clone(data: *const ()) -> RawWaker {
unsafe fn release(data: *const ()) {
unsafe fn wake(data: *const ()) {
unsafe fn wake_by_ref(data: *const ()) {
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
}
}
}
}
}
