













                    assert!(head == [ops[0]; 2] && words.word(first) == words.word(first + 1));
                    assert_eq!(words.word(seen as usize), seen);
                    let (head, ops) = (words.get(node, 2), words.get(node + 3, 1));
                    let first = first.unwrap_or(over) as usize;
                    let first = link.compare_exchange(0, over, AcqRel, Acquire).err();
                    let link = words.link(node + 2);
                    let node = node.unwrap_or(own.into()) as usize;
                    let node = row.compare_exchange(0, own.into(), AcqRel, Acquire).err();
                    let over = words.pushed(&mut chunk, &[k, k, 0], &[]);
                    let own = words.pushed(&mut chunk, &[k, k, 0], &[k]);
                    let place = chunk.next as u32;
                    let seen = last.swap(words.pushed(&mut chunk, &[place], &[]), AcqRel);
                for row in table.iter() {
                let mut chunk = words.chunk(false, 1).expect("room");
                while let Some(mut chunk) = words.chunk(false, 1) {
                }
                }
            .chain([99, 100, all.len() - 8, all.len() - 7])
            .step_by(61)
            draft.take_back();
            let (words, table) = (&words, &table);
            s.spawn(move || {
            s.spawn(|| {
            words.pushed(&mut draft, &[3], &[]);
            words.recycled(&mut draft);
            });
            });
        (0..all.len())
        .expect("it ends");
        .join()
        [5, 7, 6]
        [all[1023].get(), all[1022].get(), last[0xffff].get()],
        assert!(marks().all(|k| all[k].get() == 1));
        assert!(marks().all(|k| all[k].get() == u64::from(!part.contains(&k))));
        commit(&all[part.clone()]);
        drop(second);
        for _ in 0..4 {
        for k in 1..4 {
        it
        let it = m.mk(Kind::Rec, 0, [Val::nat(1), Val::nat(2)]);
        let it = second.with(made);
        m.begin(1 << 20, 1 << 20, 0);
        m.parts(it).get(1).0
        marks().for_each(|k| all[k].set(1));
        release(&all[part.clone()]);
        s.spawn(|| assert_eq!(words.get(at, 2), [1, 2]));
        s.spawn(|| {
        }
        }
        });
    );
    assert!(low.is_sorted_by(|a, b| a.end <= b.start));
    assert!(low[30].end <= CHUNK && low[31].start == CHUNK);
    assert!(words.chunk(false, 2 * CHUNK).is_some() && words.chunk(false, 1).is_none());
    assert!(words.mask() < FEW && map(words.base.addr(), page()).is_none());
    assert!(words.top() > WORDS && words.low_taken() == 32 << 10);
    assert_eq!(
    assert_eq!((last.word(usize::MAX), longest.last()), (0, Some(&0)));
    assert_eq!((longest.len(), longest.last()), (WORDS - 1, Some(&0)));
    assert_eq!((near.word(1), near.run(3, 2)), (2, &[4, 5][..]));
    assert_eq!((room.place(last), all.len()), (1023, 1024));
    assert_eq!((words.word(at), words.word(at + 2000), held[0]), (4, 5, 7));
    assert_eq!(as_words(words_as::<Tm>(words.get(at, 2))), [1, 2]);
    assert_eq!(edges.map(|at| words.word(at)), [9, 9]);
    assert_eq!(ended.join().expect("it ends"), Val::nat(2).0);
    assert_eq!(first.with(made), Val::nat(2).0);
    assert_eq!(words.get(at + 2999, 2), [2, 3]);
    assert_eq!(words.get(at, 5), [1, 2, 3, 4, 5]);
    assert_eq!(words.mask() + 1, 32 * FEW);
    assert_eq!(words.pushed(&mut draft, &[4], &[5; 2000]) as usize, at);
    assert_eq!(words.word(at + 4 + 7 * WORDS), 5);
    before.next = before.end - 1;
    Cells::new(1 << 10).expect("room").room().from(1 << 10);
    chunk.mark();
    draft.mark();
    draft.take_back();
    drop(first);
    for part in [100..all.len() - 7, 100..105, 0..0, 0..all.len()] {
    last[0].set(5);
    last[0xffff].set(6);
    let (last, all) = (room.from(1023), room.all());
    let (words, last) = (Words::begin(32 * FEW, true), AtomicU32::new(0));
    let (words, table) = (Words::new(WORDS), zeroed::<AtomicU64>(4).expect("room"));
    let [mut before, mut draft, mut after] = [(); 3].map(|()| words.chunk(false, 1).expect("room"));
    let [mut read, mut draft] = [(); 2].map(|()| words.chunk(false, 1).expect("room"));
    let all = cells.room().all();
    let at = words.pushed(&mut chunk, &[1, 2, 3], &[4, 5]) as usize;
    let at = words.pushed(&mut chunk, &[1], &[]);
    let at = words.pushed(&mut draft, &[1], &[2; 3000]) as usize;
    let at = words.pushed(&mut read, &[1, 2], &[]) as usize;
    let cells = Cells::new(1 << 10).expect("room");
    let cells = Cells::new(4 * page()).expect("room");
    let edges = [&mut before, &mut after].map(|it| words.pushed(it, &[9], &[]) as usize);
    let ended = spawn(move || {
    let g = Arc::new(Globals::new(WORDS));
    let held = words.get(kept, 1);
    let kept = words.pushed(&mut draft, &[7], &[]) as usize;
    let last = words.near(usize::MAX);
    let longest = last.run(usize::MAX, usize::MAX);
    let longest = words.get(usize::MAX, usize::MAX);
    let low = std::iter::repeat_with(|| words.chunk(true, 1).expect("room"));
    let low = Vec::from_iter(low.take(32).map(|it| it.next..it.end));
    let made = |m: &mut Machine| {
    let marks = || {
    let mut chunk = words.chunk(false, 1).expect("room");
    let mut chunk = words.chunk(false, 5).expect("room");
    let mut first = Tied::new(g, 1 << 19).expect("room");
    let mut second = first.another(1 << 19).expect("room");
    let near = words.near(at + 3 * WORDS);
    let room = cells.room();
    let words = Words::new(WORDS);
    let words = Words::new(WORDS);
    let words = Words::new(WORDS);
    let words = Words::new(WORDS);
    let words = Words::new(WORDS);
    prefetch(&longest[0]);
    read.next = read.end - 2;
    room.at(usize::MAX - 1).set(7);
    scope(|s| {
    scope(|s| {
    scope(|s| {
    second.meter().begin(1, 0);
    spawn(move || cells.room().at(0).set(1))
    words.mended(&mut chunk, at as usize, 2);
    words.mended(&mut draft, at + 3000, 3);
    words.recycled(&mut draft);
    }
    });
    });
    });
    });
    };
    };
#[cfg(all(target_os = "linux", not(miri)))]
#[should_panic]
#[should_panic]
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Small enough for Miri (miri.sh), which judges each access; those named `threads` run under many schedules.
/// (Miri maps nothing at a given address, and other systems need not.)
/// A low part and three chunks.
/// As term.rs does: a node is found by a row of the table, or by the link of a node that was found.
const WORDS: usize = 4 * CHUNK;
fn a_draft_is_mended_taken_back_and_written_again() {
fn a_machine_outlives_all_other_holders_of_its_tables() {
fn a_window_begins_in_its_room() {
fn a_window_reaches_past_the_last_cell() {
fn chunks_lie_apart_and_end() {
fn threads_find_what_others_wrote() {
fn threads_give_back_beside_readers() {
fn what_is_released_is_zero_and_no_more() {
fn what_lies_before_the_mark_is_not_mended() {
fn words_grow_in_place_under_readers() {
fn words_read_as_written_and_any_place_is_mapped() {
use crate::term::Tm;
use crate::value::{Kind, Val};
use std::sync::atomic::Ordering::{AcqRel, Acquire};
use std::thread::{scope, spawn};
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
