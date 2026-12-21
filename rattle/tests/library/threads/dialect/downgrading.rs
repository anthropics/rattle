// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::{RwLock, RwLockWriteGuard};
use std::thread;
use std::time::Duration;

fn main() {
    let lock = RwLock::new(0u32);

    // Readers that are already asleep join it.
    thread::scope(|scope| {
        let mut writer = lock.write().unwrap();
        let readers: Vec<_> = (0..3).map(|_| scope.spawn(|| *lock.read().unwrap())).collect();
        thread::sleep(Duration::from_millis(20));
        *writer = 1;

        let reader = RwLockWriteGuard::downgrade(writer);
        for it in readers {
            println!("{} {}", it.join().unwrap(), *reader);
