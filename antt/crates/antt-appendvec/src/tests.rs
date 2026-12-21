














                        assert_eq!(r.get(i), f(i), "slot {i}");
                        assert_eq!(table.get(id as usize), k);
                        check_entry(&i, &p, e); // on its own
                        check_entry(&i, &p, n.get(at) as usize); // through a node
                        checked += 1;
                        half_built.fetch_add(1, Ordering::Relaxed);
                        hits += 1;
                        i += step;
                        told = true;
                    (seen, entries) = (n.len(), i.len());
                    // check the newly visible slots: all of them for reader 0, a stride for the
                    // only ids below the snapshot are offered; those are published and final
                    // others
                    assert!(r.len() >= seen, "published length went backward");
                    assert_eq!(r.get(i), f(i), "slot {i}");
                    for at in seen..n.len() {
                    for e in entries..i.len() {
                    i.refresh();
                    if !told && 0 < seen && seen < 2 * SETTLES {
                    if let Some(id) = ix.find(h(k), r.len() as u32, |id| r.get(id as usize) == k) {
                    let mut i = seen;
                    let step = if k == 0 { 1 } else { 7 + k };
                    n.refresh(); // first
                    p.refresh();
                    r.refresh();
                    seen = r.len();
                    std::hint::spin_loop();
                    std::hint::spin_loop();
                    while i < r.len() {
                    }
                    }
                    }
                    }
                    }
                && !readers.iter().any(|r| r.is_finished())
                (seen, entries)
                checked
                for i in (seen..r.len()).step_by(4099) {
                for k in (round * 97 % N..N).step_by(61) {
                k += 1;
                let (mut seen, mut entries, mut told) = (0usize, 0usize, false);
                let mut checked = 0u64;
                let mut r = v.reader();
                let mut seen = 0usize;
                n += 1;
                r.refresh();
                r.refresh();
                seen = r.len();
                std::hint::spin_loop();
                std::thread::yield_now();
                while seen < 2 * SETTLES {
                while seen < N {
                }
                }
                }
                }
            // (a reader that has died cannot report: it is met at the join below instead)
            assert_eq!(*w, word(start as usize + k), "entry {e}");
            assert_eq!(live.get(i), i as u64);
            assert_eq!(live.slice(i, i + 1), [i as u64]);
            Err(e) => break e,
            for round in 0..200u64 {
            hits
            ix.find(h(k), u32::MAX, |id| r.get(id as usize) == k),
            let (mut n, mut i, mut p) = (nodes.reader(), interned.reader(), payload.reader());
            let half_built = Arc::clone(&half_built);
            let mut hits = 0u64;
            let mut r = table.reader();
            let mut r = v.reader();
            let mut seen = 0;
            let v = Arc::clone(&v);
            Ok(()) => {
            Some(k as u32)
            std::thread::spawn(move || {
            std::thread::spawn(move || {
            tw.publish();
            w.publish();
            w.push(f(j)).unwrap();
            while half_built.load(Ordering::Relaxed) < READERS
            while seen < N {
            {
            }
            }
            }
            }
            })
            })
        "reader 0 read every slot exactly once"
        (k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1
        );
        .collect();
        .collect();
        .map(|_| {
        .map(|k| {
        // one interned entry over a fresh span of one to four payload words, written as antt
        // second node, which the next settle publishes
        // settle as antt does: tables whole, nodes only below the open segment — here the
        // the lengths a reader ends on: every node and, taken after it, every entry
        // writes a payload — by slice; two nodes name it
        AppendVec::<u64>::with_capacity(too_large / 8).err(),
        AppendVec::<u8>::with_capacity(too_large).err(),
        assert!(!span.is_empty());
        assert!(live.covers(N) && !live.covers(N + 1));
        assert!(std::panic::catch_unwind(past).is_err());
        assert_eq!(
        assert_eq!(found, Some(k as u32));
        assert_eq!(r.get(i), f(i));
        assert_eq!(r.join().unwrap(), (2 * SETTLES, SETTLES));
        assert_eq!(w.push(i * 3).unwrap(), i as usize);
        checked[0], N as u64,
        for (k, w) in span.iter().enumerate() {
        for i in published {
        for j in i..(i + batch).min(N) {
        i = w.used();
        if i % 65_521 == 0 {
        if k % 64 == 63 {
        if s == SETTLES / 2 {
        iw.insert(h(k), id).unwrap();
        iw.insert(h(key), id).unwrap();
        iw.publish();
        ix.find(h(7), u32::MAX, |id| r.get(id as usize) == 424242),
        ix.find(h(7), u32::MAX, |id| r.get(id as usize) == 7),
        ix.find(h(77), r.len() as u32, |cand| r.get(cand as usize) == 77),
        ix.find(h(999), u32::MAX, |id| r.get(id as usize) == 999),
        let (start, end) = i.get(e);
        let (table, ix) = (Arc::clone(&table), Arc::clone(&ix));
        let batch = (i % 977) + 1;
        let found = ix.find(h(key), u32::MAX, |id| r.get(id as usize) == key);
        let id = iw.push((start as u32, pw.used() as u32)).unwrap() as u32;
        let id = tw.push(k).unwrap() as u32;
        let id = tw.push(key).unwrap() as u32;
        let key = k * 1000 + 7;
        let key = k * 1000 + 7;
        let mut w = w;
        let past = std::panic::AssertUnwindSafe(|| live.get(usize::MAX));
        let span = p.slice(start as usize, end as usize);
        let span: Vec<u64> = (0..=s % 4).map(|k| word(start + k)).collect();
        let start = pw.used();
        let v = Arc::clone(&v);
        match iw.insert(h(k), 0) {
        None
        nw.publish_to(nw.used() - 1);
        nw.push(id).unwrap();
        nw.push(id).unwrap();
        offered.push(cand);
        pw.extend_from_slice(&span).unwrap();
        pw.publish();
        r.get(cand as usize) == 77
        send.send(i).unwrap();
        Some(0)
        Some(id)
        Some(id)
        Some(ReserveError::TooLarge)
        Some(ReserveError::TooLarge)
        std::thread::spawn(move || {
        std::thread::spawn(move || {
        tw.publish();
        w
        w.publish();
        w.publish();
        w.publish();
        w.push(2).unwrap();
        w.push(f(i)).unwrap();
        w.push(i as u64).unwrap();
        w.push(i).unwrap();
        }
        }
        }
        }
        }
        }
        }
        })
        })
        })
        })
    );
    );
    );
    );
    );
    );
    );
    .join()
    .unwrap();
    // (the prober's `visible` is what keeps it off the unpublished ones meanwhile)
    // (under Miri, which interprets every access: sixteen publications, not minutes of them)
    // a forced collision (same hash, different key) is resolved by the confirmation
    // a snapshot taken before the publication still sees nothing until refreshed
    // entry `e`'s span is below the payload length taken after the entry's, and holds its words
    // half full is full
    // How many readers have read the tables HALF-BUILT: the writer waits for all of them at its
    // intern 20 keys: write the entry (published here; a writer may also publish later), index it
    // midpoint, so no run passes with the readers arriving after the writing is over. Relaxed on
    // purpose: the test is about what orders the threads, so its own scaffolding orders nothing.
    // the order antt's driver uses: write the entry, index it at once, publish in batches later
    // the slots on either side of the boundary, and the last
    // the unpublished tail can be truncated and rewritten; the published prefix cannot
    // written but not published: the writer sees them, readers do not
    assert!(r0.is_empty());
    assert!(r1.slice(5, 5).is_empty());
    assert!(still.now() == 0 && !still.covers(1));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((found, offered.is_empty()), (None, true));
    assert_eq!((r1.len(), r1.get(10)), (11, 200));
    assert_eq!((r1.len(), r1.get(9)), (10, 27));
    assert_eq!((v.len(), v.capacity(), w.used()), (0, 1000, 0));
    assert_eq!((v.len(), v.get(1), w.used()), (2, 2, 2));
    assert_eq!((v.len(), v.get(13)), (14, 9));
    assert_eq!((v.len(), v.get(2)), (3, 3));
    assert_eq!(err, IndexFull { cap: 64 });
    assert_eq!(ix.capacity(), 64);
    assert_eq!(n, 32);
    assert_eq!(r0.len(), 0);
    assert_eq!(r1.slice(10, 14), &[200, 7, 8, 9]);
    assert_eq!(v.capacity(), 1 << 30);
    assert_eq!(v.get(1), 2);
    assert_eq!(v.get(4), 12);
    assert_eq!(v.get(99_999), 99_999);
    assert_eq!(v.len(), 0);
    assert_eq!(v.len(), 10);
    assert_eq!(v.len(), N);
    assert_eq!(w.extend_from_slice(&[4]), Err(Full::Capacity { cap: 3 }));
    assert_eq!(w.extend_from_slice(&[7, 8, 9]).unwrap(), 11);
    assert_eq!(w.get(9), 27);
    assert_eq!(w.push(200).unwrap(), 10);
    assert_eq!(w.push(4), Err(Full::Capacity { cap: 3 }));
    assert_eq!(w.slice(11, 14), &[7, 8, 9]); // the writer reads its unpublished tail in place
    assert_eq!(w.used(), 12);
    const N: u64 = if cfg!(miri) { 1_000 } else { 20_000 };
    const N: usize = 64;
    const N: usize = 9 << 20; // 72 MiB of u64: one boundary crossed
    const N: usize = if cfg!(miri) { 3_000 } else { 200_000 };
    const READERS: usize = 3;
    const SETTLES: usize = if cfg!(miri) { 80 } else { 20_000 };
    drop(send);
    fn check_entry(i: &Reader<(u32, u32)>, p: &Reader<u64>, e: usize) {
    fn word(k: usize) -> u64 {
    for i in 0..100_000u64 {
    for i in 0..10u32 {
    for i in 0..N {
    for i in 0..N {
    for i in [boundary - 1, boundary, boundary + 1, N - 1] {
    for k in (0..N).step_by(7) {
    for k in 0..20u64 {
    for k in 0..20u64 {
    for k in 0..N {
    for r in readers {
    for s in 0..SETTLES {
    ignore = "to Miri a mapping is memory: it would allocate the 8 GiB"
    iw.insert(h(7), id).unwrap(); // same hash as key 7
    iw.insert(h(77), id).unwrap(); // indexed already
    let (_v, mut w) = AppendVec::<u8>::with_capacity(16).unwrap();
    let (interned, mut iw) = AppendVec::<(u32, u32)>::with_capacity(SETTLES).unwrap();
    let (ix, mut iw) = AtomicIndex::with_capacity(4 * N as usize).unwrap();
    let (ix, mut iw) = AtomicIndex::with_capacity(64).unwrap();
    let (ix, mut iw) = AtomicIndex::with_capacity(64).unwrap();
    let (live, still) = (v.reader().live(true), v.reader());
    let (nodes, mut nw) = AppendVec::<u32>::with_capacity(2 * SETTLES).unwrap();
    let (payload, mut pw) = AppendVec::<u64>::with_capacity(4 * SETTLES).unwrap();
    let (send, published) = std::sync::mpsc::channel();
    let (table, mut tw) = AppendVec::<u64>::with_capacity(100).unwrap();
    let (table, mut tw) = AppendVec::<u64>::with_capacity(1000).unwrap();
    let (table, mut tw) = AppendVec::<u64>::with_capacity(N as usize).unwrap();
    let (v, mut w) = AppendVec::<u16>::with_capacity(64).unwrap();
    let (v, mut w) = AppendVec::<u32>::with_capacity(1000).unwrap();
    let (v, mut w) = AppendVec::<u64>::with_capacity(1 << 30).unwrap(); // 8 GiB of address space
    let (v, mut w) = AppendVec::<u64>::with_capacity(2 * N).unwrap();
    let (v, mut w) = AppendVec::<u64>::with_capacity(3).unwrap();
    let (v, mut w) = AppendVec::<u64>::with_capacity(N + 1).unwrap();
    let (v, mut w) = AppendVec::<u64>::with_capacity(N).unwrap();
    let (v, mut w) = AppendVec::<u8>::with_capacity(16).unwrap();
    let _ = reader.join().unwrap();
    let _ = v.get(2);
    let boundary = (64 << 20) / 8;
    let checked: Vec<u64> = readers.into_iter().map(|r| r.join().unwrap()).collect();
    let err = loop {
    let f = |i: usize| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5A5A;
    let f = |i: usize| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xABCD;
    let found = ix.find(h(77), r.len() as u32, |cand| {
    let h = |k: u64| (k ^ 0x5555).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let h = |k: u64| k.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let h = |k: u64| k.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let half_built = Arc::new(AtomicUsize::new(0));
    let id = tw.push(424242).unwrap() as u32;
    let id = tw.push(77).unwrap() as u32; // written, NOT published
    let mut i = 0;
    let mut k = 100u64;
    let mut n = iw.len();
    let mut offered = Vec::new();
    let mut r = table.reader();
    let mut r = table.reader();
    let mut r1 = v.reader();
    let r = table.reader();
    let r = table.reader();
    let r = v.reader();
    let r0 = v.reader();
    let reader = std::thread::spawn(move || {
    let reader = {
    let reader = {
    let readers: Vec<_> = (0..4)
    let readers: Vec<_> = (0..READERS)
    let too_large = isize::MAX as usize + 1;
    let w = std::thread::spawn(move || {
    miri,
    nw.publish();
    r.refresh();
    r.refresh();
    r1.refresh();
    r1.refresh();
    reader.join().unwrap();
    reader.join().unwrap();
    tw.publish();
    tw.publish();
    tw.publish();
    w.extend_from_slice(&[1, 2, 3]).unwrap();
    w.extend_from_slice(&[1, 2, 3]).unwrap();
    w.extend_from_slice(&[1, 2, 3]).unwrap(); // three written…
    w.publish();
    w.publish();
    w.publish();
    w.publish();
    w.publish();
    w.publish();
    w.publish();
    w.publish();
    w.publish(); // …two published
    w.push(0).unwrap();
    w.push(1).unwrap();
    w.push(100).unwrap();
    w.push(101).unwrap();
    w.push(9).unwrap(); // a third written again, unpublished
    w.truncate(10);
    w.truncate(2);
    w.truncate(2);
    while i < N {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    });
    });
    };
    };
    };
#[cfg_attr(
#[cfg_attr(miri, ignore = "Miri has no page protections, and this writes 72 MiB")]
#[should_panic(expected = "published 3")]
#[should_panic(expected = "with 2 readable")]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// (The only test here that writes more than one chunk; not under Miri, which has no page
/// A live reader follows a writer on another thread with no refresh, and still refuses what is not published.
/// A reader probing while the writer inserts slots for entries it has NOT yet published (it
/// A size whose byte count exceeds `isize::MAX` is refused before anything is mapped: offsets
/// apart by the confirmation; and "full" comes at half capacity, not at the last slot.
/// backward, and at the end everyone sees everything.
/// before what names it — payload, then interned entries, then nodes — and a reader takes its
/// below the table length it acquired — published, final — so every hit confirms against the
/// commits the next one, from the frontier on, while readers read what is published below it.
/// confirms candidates against the table; absent keys are misses; a colliding hash is told
/// lengths in the reverse order, nodes FIRST; Release on each publication and Acquire on each
/// names an interned entry, which names a span of a payload table. The writer publishes what is named
/// offered that id — its confirmation closure is not even called with it — and mints nothing
/// One writer publishing in batches while several readers chase the published length: every
/// protections to advance and would interpret nine million pushes.)
/// publishes in batches, as antt's driver does at each settle): the reader is offered only ids
/// reached without a node (as a prober of the interner's index reaches one), to be readable.
/// snapshot make that enough for whatever a visible node names, and the span of a visible entry
/// table and no read ever reaches an unpublished slot; at the end everything is found.
/// The chain antt's arena builds across SEVERAL vectors (docs/parallelism.md, "ordering"): a node
/// The interner index: ids recorded under their keys' hashes are found again by a probe that
/// The reservation is address space, not memory: gigabytes reserve instantly on a machine that
/// The reservation is made writable a chunk (64 MiB) at a time: writing across a chunk's end
/// The writer may index an entry BEFORE publishing it (antt's driver does: it interns into its
/// unpublished tail). A prober that passes the table length it acquired as `visible` is never
/// value a reader can read is the value that was written (slot i holds f(i)), lengths never go
/// within one allocation must fit an `isize`.
/// would refuse to commit them, and only what is written is ever made writable.
/// wrong; once the entry is published and the prober refreshes, it is found.
fn a_large_reservation_costs_nothing_until_written() {
fn a_live_reader_reads_what_has_been_published_since() {
fn a_reader_that_takes_the_node_length_first_can_read_whatever_a_visible_node_names() {
fn a_reservation_above_isize_max_bytes_is_refused() {
fn a_slot_written_before_its_entry_is_published_is_invisible_until_it_is() {
fn an_index_probed_while_written_never_yields_an_unpublished_id() {
fn capacity_is_a_refusal_not_growth() {
fn push_publish_get_truncate() {
fn readers_chasing_a_publishing_writer_see_only_written_values() {
fn reading_past_the_published_length_panics() {
fn the_index_finds_what_was_inserted_and_confirms_candidates() {
fn the_writer_moves_between_threads_and_stays_the_only_one() {
fn truncating_below_the_published_length_panics() {
fn writing_across_a_chunk_boundary_commits_the_next_chunk() {
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
