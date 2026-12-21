// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[test]
fn push_publish_get_truncate() {
    let (v, mut w) = AppendVec::<u32>::with_capacity(1000).unwrap();
    assert_eq!((v.len(), v.capacity(), w.used()), (0, 1000, 0));
    for i in 0..10u32 {
        assert_eq!(w.push(i * 3).unwrap(), i as usize);
    }
    // written but not published: the writer sees them, readers do not
    assert_eq!(w.get(9), 27);
    assert_eq!(v.len(), 0);
    let r0 = v.reader();
    assert!(r0.is_empty());
    w.publish();
    assert_eq!(v.len(), 10);
    assert_eq!(v.get(4), 12);
    // a snapshot taken before the publication still sees nothing until refreshed
    assert_eq!(r0.len(), 0);
    let mut r1 = v.reader();
    assert_eq!((r1.len(), r1.get(9)), (10, 27));
    // the unpublished tail can be truncated and rewritten; the published prefix cannot
    w.push(100).unwrap();
    w.push(101).unwrap();
    assert_eq!(w.used(), 12);
    w.truncate(10);
    assert_eq!(w.push(200).unwrap(), 10);
    w.publish();
    r1.refresh();
    assert_eq!((r1.len(), r1.get(10)), (11, 200));
    assert_eq!(w.extend_from_slice(&[7, 8, 9]).unwrap(), 11);
    assert_eq!(w.slice(11, 14), &[7, 8, 9]); // the writer reads its unpublished tail in place
    w.publish();
    assert_eq!((v.len(), v.get(13)), (14, 9));
    r1.refresh();
    assert_eq!(r1.slice(10, 14), &[200, 7, 8, 9]);
    assert!(r1.slice(5, 5).is_empty());
}

#[test]
#[should_panic(expected = "published 3")]
fn truncating_below_the_published_length_panics() {
    let (_v, mut w) = AppendVec::<u8>::with_capacity(16).unwrap();
    w.extend_from_slice(&[1, 2, 3]).unwrap();
    w.publish();
    w.truncate(2);
}

#[test]
#[should_panic(expected = "with 2 readable")]
fn reading_past_the_published_length_panics() {
    let (v, mut w) = AppendVec::<u8>::with_capacity(16).unwrap();
    w.extend_from_slice(&[1, 2, 3]).unwrap(); // three written…
    w.truncate(2);
    w.publish(); // …two published
    w.push(9).unwrap(); // a third written again, unpublished
    assert_eq!(v.get(1), 2);
    let _ = v.get(2);
}

#[test]
fn capacity_is_a_refusal_not_growth() {
    let (v, mut w) = AppendVec::<u64>::with_capacity(3).unwrap();
    w.extend_from_slice(&[1, 2, 3]).unwrap();
    assert_eq!(w.push(4), Err(Full::Capacity { cap: 3 }));
    assert_eq!(w.extend_from_slice(&[4]), Err(Full::Capacity { cap: 3 }));
    w.publish();
    assert_eq!((v.len(), v.get(2)), (3, 3));
}

/// The reservation is address space, not memory: gigabytes reserve instantly on a machine that
/// would refuse to commit them, and only what is written is ever made writable.
#[test]
#[cfg_attr(
    miri,
    ignore = "to Miri a mapping is memory: it would allocate the 8 GiB"
)]
fn a_large_reservation_costs_nothing_until_written() {
    let (v, mut w) = AppendVec::<u64>::with_capacity(1 << 30).unwrap(); // 8 GiB of address space
    assert_eq!(v.capacity(), 1 << 30);
    for i in 0..100_000u64 {
        w.push(i).unwrap();
    }
    w.publish();
    assert_eq!(v.get(99_999), 99_999);
}

/// A live reader follows a writer on another thread with no refresh, and still refuses what is not published.
#[test]
fn a_live_reader_reads_what_has_been_published_since() {
    const N: usize = 64;
    let (v, mut w) = AppendVec::<u64>::with_capacity(N + 1).unwrap();
    let (live, still) = (v.reader().live(true), v.reader());
    let (send, published) = std::sync::mpsc::channel();
    let reader = std::thread::spawn(move || {
        for i in published {
            assert_eq!(live.get(i), i as u64);
            assert_eq!(live.slice(i, i + 1), [i as u64]);
        }
        assert!(live.covers(N) && !live.covers(N + 1));
        let past = std::panic::AssertUnwindSafe(|| live.get(usize::MAX));
        assert!(std::panic::catch_unwind(past).is_err());
    });
    for i in 0..N {
        w.push(i as u64).unwrap();
        w.publish();
        send.send(i).unwrap();
    }
    w.push(0).unwrap();
    drop(send);
    reader.join().unwrap();
    assert!(still.now() == 0 && !still.covers(1));
}

/// One writer publishing in batches while several readers chase the published length: every
/// value a reader can read is the value that was written (slot i holds f(i)), lengths never go
/// backward, and at the end everyone sees everything.
#[test]
fn readers_chasing_a_publishing_writer_see_only_written_values() {
    // (under Miri, which interprets every access: sixteen publications, not minutes of them)
    const N: usize = if cfg!(miri) { 3_000 } else { 200_000 };
    let f = |i: usize| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xABCD;
    let (v, mut w) = AppendVec::<u64>::with_capacity(N).unwrap();
    let readers: Vec<_> = (0..4)
        .map(|k| {
            let v = Arc::clone(&v);
            std::thread::spawn(move || {
                let mut r = v.reader();
                let mut seen = 0usize;
                let mut checked = 0u64;
                while seen < N {
                    r.refresh();
                    assert!(r.len() >= seen, "published length went backward");
                    // check the newly visible slots: all of them for reader 0, a stride for the
                    // others
                    let step = if k == 0 { 1 } else { 7 + k };
                    let mut i = seen;
                    while i < r.len() {
                        assert_eq!(r.get(i), f(i), "slot {i}");
                        checked += 1;
                        i += step;
                    }
                    seen = r.len();
                    std::hint::spin_loop();
                }
                checked
            })
        })
        .collect();
    let mut i = 0;
    while i < N {
        let batch = (i % 977) + 1;
        for j in i..(i + batch).min(N) {
            w.push(f(j)).unwrap();
        }
        i = w.used();
        w.publish();
    }
    let checked: Vec<u64> = readers.into_iter().map(|r| r.join().unwrap()).collect();
    assert_eq!(
        checked[0], N as u64,
        "reader 0 read every slot exactly once"
    );
    assert_eq!(v.len(), N);
}

#[test]
fn the_writer_moves_between_threads_and_stays_the_only_one() {
    let (v, mut w) = AppendVec::<u16>::with_capacity(64).unwrap();
    w.push(1).unwrap();
    w.publish();
    let w = std::thread::spawn(move || {
        let mut w = w;
        w.push(2).unwrap();
        w.publish();
        w
    })
    .join()
    .unwrap();
    assert_eq!((v.len(), v.get(1), w.used()), (2, 2, 2));
}

/// The interner index: ids recorded under their keys' hashes are found again by a probe that
/// confirms candidates against the table; absent keys are misses; a colliding hash is told
/// apart by the confirmation; and "full" comes at half capacity, not at the last slot.
#[test]
fn the_index_finds_what_was_inserted_and_confirms_candidates() {
    let (table, mut tw) = AppendVec::<u64>::with_capacity(1000).unwrap();
    let (ix, mut iw) = AtomicIndex::with_capacity(64).unwrap();
    assert_eq!(ix.capacity(), 64);
    let h = |k: u64| k.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    // intern 20 keys: write the entry (published here; a writer may also publish later), index it
    for k in 0..20u64 {
        let key = k * 1000 + 7;
        let id = tw.push(key).unwrap() as u32;
        tw.publish();
        iw.insert(h(key), id).unwrap();
    }
    let r = table.reader();
    for k in 0..20u64 {
        let key = k * 1000 + 7;
        let found = ix.find(h(key), u32::MAX, |id| r.get(id as usize) == key);
        assert_eq!(found, Some(k as u32));
    }
    assert_eq!(
        ix.find(h(999), u32::MAX, |id| r.get(id as usize) == 999),
        None
    );
    // a forced collision (same hash, different key) is resolved by the confirmation
    let id = tw.push(424242).unwrap() as u32;
    tw.publish();
    iw.insert(h(7), id).unwrap(); // same hash as key 7
    let mut r = table.reader();
    r.refresh();
    assert_eq!(
        ix.find(h(7), u32::MAX, |id| r.get(id as usize) == 424242),
        Some(id)
    );
    assert_eq!(
        ix.find(h(7), u32::MAX, |id| r.get(id as usize) == 7),
        Some(0)
    );
    // half full is full
    let mut n = iw.len();
    let mut k = 100u64;
