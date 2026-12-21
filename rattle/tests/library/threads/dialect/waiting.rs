


        thread::park_timeout(pause);
        waits += 1;
    let mut waits = 0;
    let pause = Duration::from_millis(30);
    let start = Instant::now();
    println!("{} {}", waits < 10, start.elapsed() < Duration::from_secs(10));
    while start.elapsed() < pause {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! No proof says how long a timed wait takes. It neither spins nor sleeps on.
fn main() {
use std::thread;
use std::time::{Duration, Instant};
}
