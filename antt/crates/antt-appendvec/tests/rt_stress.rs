


                            "is_it offered id {id} >= visible {len}"
                            (id as usize) < len,
                        "reader {r}: index lost {j} (visible {len})"
                        "reader {r}: slot {i} of {len} read {got:#x}, expected {:#x}",
                        );
                        assert!(
                        assert_eq!(*x, val(s + k, 0), "reader {r}: slice slot {}", s + k);
                        found,
                        got,
                        rd.get(id as usize) == val(j, 0) && id as usize == j
                        Some(j as u32),
                        val(i, 0)
                        val(i, 0),
                    );
                    );
                    // index probe: j < len must be found, and is_it must never be offered an id >= visible
                    // the last few slots as a slice
                    assert_eq!(
                    assert_eq!(
                    continue;
                    for (k, x) in sl.iter().enumerate() {
                    let found = index.find(h(j), len as u32, |id| {
                    let got = rd.get(i);
                    let i = (seed as usize) % len;
                    let j = ((seed >> 20) as usize) % len;
                    let s = len.saturating_sub(5);
                    let sl = rd.slice(s, len);
                    n += 1;
                    seed ^= seed << 13;
                    seed ^= seed << 17;
                    seed ^= seed >> 7;
                    }
                    });
                for _ in 0..round {
                if len == 0 {
                let i = w.used();
                let len = rd.len();
                rd.refresh();
                w.push(val(i, 7)).expect("push");
                }
                }
            assert_eq!(got, i);
            for _ in 0..(1 + (seed as usize >> 8) % 32) {
            iw.insert(h(i), i as u32).expect("insert");
            let base = w.used();
            let got = w.push(val(i, 0)).expect("push");
            let i = w.used();
            let mut n = 0usize;
            let mut rd = vec.reader();
            let mut seed = 0x1234_5678_9ABC_DEF0u64 ^ (r as u64);
            let to = published + (w.used() - published) / 2;
            published = to;
            published = w.used();
            reads.fetch_add(n, Ordering::Relaxed);
            w.publish();
            w.publish_to(to);
            w.truncate(base);
            while !stop.load(Ordering::Relaxed) {
            }
            }
        "readers did almost nothing"
        "stress: {} slots written, {} reader checks, {}, {} readers",
        .and_then(|s| s.parse().ok())
        .and_then(|s| s.parse().ok())
        .and_then(|s| s.parse().ok())
        .map(|b: u32| 1usize << b)
        .ok()
        .ok()
        .ok()
        .or(if cfg!(miri) { None } else { Some(1) });
        .rotate_left(17)
        .unwrap_or(if cfg!(miri) { 1 << 12 } else { 1 << 22 });
        .unwrap_or(if cfg!(miri) { 3 } else { 8 });
        .wrapping_mul(0x243F_6A88_85A3_08D3)
        // publish: sometimes only part of what is final
        // sometimes scribble a speculative tail with a different epoch and truncate it away again (never published)
        // write k final slots
        assert_eq!(vec.len(), published);
        for _ in 0..k {
        if seed & 3 == 0 {
        if seed & 4 == 0 && w.used() > published + 1 {
        let index = Arc::clone(&index);
        let k = 1 + (seed as usize % 64);
        let reads = Arc::clone(&reads);
        let stop = Arc::clone(&stop);
        let vec = Arc::clone(&vec);
        nreaders
        r.join().expect("reader panicked");
        readers.push(std::thread::spawn(move || {
        reads.load(Ordering::Relaxed) > if cfg!(miri) { 100 } else { 1000 },
        reads.load(Ordering::Relaxed),
        secs.map_or("no time bound".to_string(), |s| format!("{s} s")),
        seed ^= seed << 13;
        seed ^= seed << 17;
        seed ^= seed >> 7;
        w.used(),
        | 1
        }
        }
        }
        } else {
        }));
    (i as u64)
    (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (epoch << 56) ^ 0xA5A5
    );
    );
    // how many checks a reader makes between two looks at the published length
    // published slots are FINAL: value val(i, 0). Unpublished tail slots may be written with other epochs and truncated.
    assert!(
    eprintln!(
    for r in 0..nreaders {
    for r in readers {
    let (index, mut iw) = AtomicIndex::with_capacity(cap * 2).expect("index");
    let (vec, mut w) = AppendVec::<u64>::with_capacity(cap).expect("reserve");
    let cap: usize = std::env::var("RT_STRESS_CAP_LOG2")
    let mut published = 0usize;
    let mut readers = Vec::new();
    let mut seed = 0xDEAD_BEEF_CAFE_F00Du64;
    let nreaders: usize = std::env::var("RT_STRESS_READERS")
    let reads = Arc::new(AtomicUsize::new(0));
    let round = if cfg!(miri) { 16 } else { 256 };
    let secs: Option<u64> = std::env::var("RT_STRESS_SECS")
    let stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();
    stop.store(true, Ordering::Relaxed);
    w.publish();
    while secs.is_none_or(|s| t0.elapsed() < Duration::from_secs(s)) && w.used() + 200 < cap {
    }
    }
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A stress test: one writer appends + publishes (with truncations of the
//! Runs for RT_STRESS_SECS seconds (env, default 1) or until the vector's 2^RT_STRESS_CAP_LOG2
//! slots (default 2²²) are nearly full, whichever is first; RT_STRESS_READERS sets the readers.
//! the index; every value is a function of its index, so any torn/stale/misdirected read is caught.
//! three readers and no time bound: the run ends when the vector is nearly full. The RT_STRESS_*
//! Under Miri (which interprets every access, on a virtual clock) the defaults are 2¹² slots,
//! unpublished tail and partial publications) while N readers read random published slots and probe
//! variables have no effect there: Miri hides the host's environment from the program.
fn append_while_read_stress() {
fn h(i: usize) -> u64 {
fn val(i: usize, epoch: u64) -> u64 {
use antt_appendvec::{AppendVec, AtomicIndex};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
}
}
}
