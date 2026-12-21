




                    *writer += 1;
                    assert_eq!(*RwLockWriteGuard::downgrade(writer), written);
                    let mut writer = lock.write().unwrap();
                    let written = *writer;
                for _ in 0..5000 {
                }
            println!("{} {}", it.join().unwrap(), *reader);
            scope.spawn(|| {
            });
        *writer = 1;
        for _ in 0..4 {
        for it in readers {
        let mut writer = lock.write().unwrap();
        let reader = RwLockWriteGuard::downgrade(writer);
        let readers: Vec<_> = (0..3).map(|_| scope.spawn(|| *lock.read().unwrap())).collect();
        println!("{}", lock.try_write().is_ok());
        thread::sleep(Duration::from_millis(20));
        }
        }
    // No writer gets in between.
    // Readers that are already asleep join it.
    let lock = RwLock::new(0u32);
    println!("{}", *lock.read().unwrap());
    thread::scope(|scope| {
    thread::scope(|scope| {
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
use std::sync::{RwLock, RwLockWriteGuard};
use std::thread;
use std::time::Duration;
}
