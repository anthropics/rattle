// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, RawWaker, RawWakerVTable, Waker};

static LIVE: AtomicUsize = AtomicUsize::new(1);
static TABLE: RawWakerVTable = RawWakerVTable::new(clone, wake, wake_by_ref, release);

unsafe fn clone(data: *const ()) -> RawWaker {
    LIVE.fetch_add(1, Ordering::Relaxed);
    println!("clone {}", data.addr());
    RawWaker::new(data, &TABLE)
}

unsafe fn wake(data: *const ()) {
    LIVE.fetch_sub(1, Ordering::Relaxed);
    println!("wake {}", data.addr());
}
