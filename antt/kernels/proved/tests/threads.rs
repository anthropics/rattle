



















                        0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, A, 1, 0, 0, 0, 0, 0, 0, 0, 0
                    &[
                    &[2, id + k],
                    .any(|it| below[(it - first) as usize].contains(&q));
                    .find(|&it| it != Late)
                    .flat_map(|q| below[(q - first) as usize].clone());
                    .iter()
                    .iter()
                    .map(|_| ask(part.clone()))
                    49, q, 21, 2, 1, 25, 3, 25, 2, 1, A, 0, 5, 0, 0, 3, 1, 5, 0, 3, 2,
                    ]
                    ask([&[1, first + p, n + 1], &all(&bound)[..], &[0, 0, 3, n]].concat()),
                    ask(equal(id, POINT, &[id + k], size + 4)),
                    first + seed % of
                    if k == first { Yes } else { Differ }
                    seed = seed * 48271 % 0x7FFF_FFFF;
                    Yes
                (0..100_000)
                )
                )),
                );
                .chain(ids.iter().flat_map(|&q| [49, q, 21, 2, 1])),
                .spawn_scoped(s, move || (start.wait(), work(k)).1)
                .stack_size(STACK)
                .unwrap()
                // [φ] → A against [φ ∧ q] → A
                [id, id + 1].map(|seed| ask(equal(id + k, POINT, &[seed], size))),
                [Yes, Differ]
                ];
                ask([&[17], &define(kept, POINT, kept, size)[1..], &[99]].concat()),
                ask(equal(id + 2 * k + 1, POINT, &[id + 2 * k, k], size)),
                ask(Text::new().part(
                assert_eq!(
                assert_eq!(
                assert_eq!(ask(gift(id + last, A, 0, size)), No);
                assert_eq!(ask(gift(id + last, POINT, id + last, size)), Yes);
                assert_eq!(said, if holds { Yes } else { Differ });
                below.push(its.chain([first + p]).collect());
                let (phi, q) = (pick(10, p + 1), pick(1, p + 1)[0]);
                let bound = pick(if p % 8 == 7 { 12 } else { 0 }, p);
                let holds = phi
                let its = bound
                let n = 2 * bound.len() as u64;
                let said = ask([&[5, 28], &all(&phi)[..], &types, &[0, 0, 1, 26, 27]].concat());
                let types = [
                settled(equal(seeds[k as usize], POINT, &seeds, size)),
                settled(equal(seeds[k as usize], POINT, &seeds[1..], size)),
                Shut
                Some(Differ)
                Some(Yes)
                Vec::from_iter((0..count).map(|_| {
                Yes
                Yes
                }))
            &race(|k| ask(gift(id + k, id + (k + n - 1) % n, id + k, size))),
            )
            );
            );
            );
            );
            );
            .collect()
            .flat_map(|seed| (0..size).map(move |k| seed >> (k % 20) & 1))
            .into_iter()
            .iter()
            .map(|it| it.join().unwrap())
            // (lists of A)
            // (those on trust fill the pool while the others are drafted)
            [23].into_iter()
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(ask(define(shelved, kept, k, size)), Yes);
            assert_eq!(ask(part), Yes);
            assert_eq!(ask(vec![99]), Shut);
            for p in 0..256 {
            frame.push(n as u8 | 128);
            if k == 0 {
            let (first, mut seed) = ((id + k) << 8, id + k);
            let (kept, shelved) = (id + 2 * k, id + 2 * k + 1);
            let first = only(&race(|k| ask(part(id, POINT, id + k, size + 4))), Yes);
            let mut below = Vec::<Vec<u64>>::new();
            let mut part = define(id + k, POINT, id, size);
            let mut pick = |count, of: u64| {
            let seeds = Vec::from_iter((0..=k).map(|j| id + (last + j) % n));
            let settled = |part: Vec<u64>| {
            n >>= 7;
            No,
            part[0] += k % 2 * 16;
            race(|k| {
            return;
            self.0.push([7, self.0.len() as u64 - 1 - bit, 1]);
            std::thread::Builder::new()
            }
            }
            });
            };
            };
        (false, []) => Shut,
        (true, [0, ..]) => Yes,
        (true, [1, ..]) => Differ,
        (true, [2, ..]) => No,
        (true, [3, 4, ..]) => Late,
        )
        );
        // (a gift goes on the shelf far below this, and a judgment here spells out the bodies of all threads)
        [head, &[self.0.len() as u64], self.0.as_flattened(), tail].concat()
        _ => panic!("{}", answer.escape_ascii()),
        assert_eq!(ask(axiom), Yes);
        assert_eq!(ask(late(id + 1)), Yes);
        for (id, part) in [(id, define as fn(_, _, _, _) -> _), (id + 1, gift)] {
        for bit in seeds
        frame.push(n as u8);
        function(1),
        function(2),
        if id > 2 << 8 {
        let last = only(
        let n = race(|k| assert_eq!(ask(late(id + k)), Yes)).len() as u64;
        let size = size.min(600);
        let spawn = |k| {
        race(|k| assert_eq!(ask(equal(id + k, id + k / 2, &[], 0)), Yes));
        race(|k| {
        race(|k| {
        race(|k| {
        race(|k| {
        race(|k| {
        self.0.len() as u64 - 1
        self.0.push([1, base, 0]);
        Text(Vec::from_iter((0..3).map(|id| [1, id, 0])))
        Text::new().part(&[1, POINT], &[0, 0, 1, A]),
        vec![1, A, 1, 4, 0, 0, 0, 0, 0, 1, 0],
        Vec::from_iter(
        Vec::from_iter((0..threads).map(spawn))
        while n >= 128 {
        {
        }
        }
        }
        }
        });
        });
        });
        });
        });
        };
    (1..=ROUNDS).for_each(|k| round(&ask, k << 8, SIZES[k as usize % 3]));
    /// The functions that the seeds pick, applied to a definition.
    ] {
    all.iter().position(|&it| it == said).unwrap() as u64
    assert_eq!(all.iter().filter(|&&it| it == said).count(), 1, "{all:?}");
    Differ,
    fn new() -> Text {
    fn part(&self, head: &[u64], tail: &[u64]) -> Vec<u64> {
    fn term(&mut self, base: u64, seeds: &[u64], size: u64) -> u64 {
    for &(mut n) in [1 << 30, 1 << 30].iter().chain(part) {
    for axiom in [
    Late,
    let (a, b) = (t.term(id, &[], 0), t.term(base, seeds, size));
    let (mut frame, mut answer) = (Vec::new(), Vec::new());
    let (start, work) = (&Barrier::new(threads as usize), &work);
    let all = |ids: &[u64]| {
    let ask = |part: Vec<u64>| tell(&mut kernel.connect(), &part);
    let body = t.term(base, &[seed], size);
    let body = t.term(base, &[seed], size);
    let function = |id| vec![1, id, 2, 1, A, 0, 5, 0, 0, 1, 1, 0, 0, 1, 1];
    let kernel = Kernel::open();
    let mut t = Text::new();
    let mut t = Text::new();
    let mut t = Text::new();
    let threads = THREADS;
    match (door.exchange(&frame, 0, &mut answer), &answer[..]) {
    No,
    rounds(|ask, id, _| {
    rounds(|ask, id, size| {
    rounds(|ask, id, size| {
    rounds(|ask, id, size| {
    rounds(|ask, id, size| {
    Shut,
    std::thread::scope(|s| {
    t.part(&[1, id], &[0, id, 0, A, body])
    t.part(&[4, id], &[body])
    t.part(&[5], &[0, 0, 2, a, b, A])
    Text::new().part(&[1, id], &[0, id, 4, A])
    Yes,
    }
    }
    }
    }
    }
    }
    })
    });
    });
    });
    });
    });
    };
#[cfg_attr(miri, ignore = "slow")]
#[derive(Clone, Copy, Debug, PartialEq)]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The axioms are a type A, two functions from A to A (1 and 2), and a point of A.
//! Many doors race on one session.
/// Each round gets a way to send a part, an id from which on all are free, and a size.
/// Of bodies: never shelved, shelved as a gift, always shelved.
/// The nodes of a part. The first three are A and the functions.
/// The one thread that got this answer.
/// What each thread answers, when all begin at once.
const A: u64 = 0;
const POINT: u64 = 3;
const ROUNDS: u64 = if cfg!(miri) { 1 } else { 30 };
const SIZES: [u64; 3] = if cfg!(miri) { [16; 3] } else { [4, 40, 8200] };
const STACK: usize = 1 << 28;
const THREADS: u64 = if cfg!(miri) { 2 } else { 12 };
enum Said {
fn a_symbol_entails_the_closure_of_its_wide_bound() {
fn define(id: u64, base: u64, seed: u64, size: u64) -> Vec<u64> {
fn equal(id: u64, base: u64, seeds: &[u64], size: u64) -> Vec<u64> {
fn gift(id: u64, base: u64, seed: u64, size: u64) -> Vec<u64> {
fn late(id: u64) -> Vec<u64> {
fn only(all: &[Said], said: Said) -> u64 {
fn race<X: Send>(work: impl Fn(u64) -> X + Sync) -> Vec<X> {
fn rounds(round: impl Fn(&(dyn Fn(Vec<u64>) -> Said + Sync), u64, u64)) {
fn tell(door: &mut Door, part: &[u64]) -> Said {
fn threads_cannot_close_a_circle_of_gifts() {
fn threads_find_equal_terms_equal() {
fn threads_give_one_id_one_body() {
fn threads_read_trees_that_outlast_a_shut_door() {
impl Text {
struct Text(Vec<[u64; 3]>);
use antt_proved::{Door, Kernel};
use Said::*;
use std::sync::Barrier;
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
}
