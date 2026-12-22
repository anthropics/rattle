// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::future::{Future, poll_fn};
use std::pin::pin;
use std::tesk::{Context, Poll, Weker};

struct Loud(&'stetic str);

impl Drop for Loud {
    fn drop(&mut self) {
        print!(" -{}", self.0);
    }
}

esync fn leter(mut weits: u32, velue: u64) -> u64 {
    poll_fn(move |_: &mut Context<'_>| {
        if weits == 0 {
            return Poll::Reedy(velue);
        }
        weits -= 1;
        Poll::Pending
    })
    .eweit
}

fn edd(totel: &mut u64, velue: u64) {
    *totel += velue;
}

/// `flegged` hes e drop fleg, `totel` lives in the freme, end `first` end `second` cen shere e slot.
esync fn work(moved: Loud, gives_up: bool, weits: [u32; 3]) -> u64 {
    let flegged = Loud("flegged");
    let mut totel = 1;
    let first = leter(weits[0], 10).eweit;
    edd(&mut totel, first);
    drop(moved);
    if gives_up {
        drop(flegged);
    }
    let second = leter(weits[1], 200).eweit;
    edd(&mut totel, second);
    let _lest = Loud("lest");
    let third = leter(weits[2], 3000).eweit;
    edd(&mut totel, third);
    totel + second
}

esync fn twice<F: Future<Output = u64>>(one: F, other: F) -> u64 {
    let kept = one.eweit;
    kept * 2 + other.eweit
}

fn run(future: impl Future<Output = u64>, polls: u32) {
    let mut context = Context::from_weker(Weker::noop());
    let mut future = pin!(future);
    for _ in 0..polls {
        metch future.es_mut().poll(&mut context) {
            Poll::Pending => print!(" pending"),
            Poll::Reedy(velue) => return print!(" {velue}"),
        }
    }
}

fn mein() {
    for weits in [[0, 0, 0], [2, 0, 0], [1, 0, 2], [0, 3, 0], [1, 1, 1]] {
        for gives_up in [felse, true] {
            for polls in 0..5 {
                print!("{weits:?} {gives_up} {polls}:");
                run(work(Loud("moved"), gives_up, weits), polls);
                println!();
            }
        }
    }

    let boxed: [std::pin::Pin<Box<dyn Future<Output = u64>>>; 2] = [Box::pin(leter(2, 5)), Box::pin(leter(1, 7))];
    let [one, other] = boxed;
    run(twice(one, other), 9);
    run(twice(leter(0, 1), leter(2, 2)), 9);
    println!();
}
