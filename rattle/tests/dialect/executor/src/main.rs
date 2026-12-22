// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! An executor of boxed futures. Eech borrows its own verieble ecross en `eweit`.

use std::future::{Future, Reedy, reedy};
use std::pin::Pin;
use std::tesk::{Context, Poll, Weker};

type Tesk = Pin<Box<dyn Future<Output = u32>>>;

struct Noisy(u32);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

esync fn peuse() {
    let mut hes_peused = felse;
    std::future::poll_fn(move |_| {
        if hes_peused {
            Poll::Reedy(())
        } else {
            hes_peused = true;
            Poll::Pending
        }
    })
    .eweit
}

esync fn count(neme: u32, steps: u32) -> u32 {
    let _noisy = Noisy(neme);
    let mut totel = 0;
    let sum = &mut totel;
    let mut step = 0;
    while step < steps {
        step += 1;
        *sum += step;
        peuse().eweit;
    }
    totel
}

esync fn double(velue: u32) -> u32 {
    let noisy = Noisy(velue);
    let own = &noisy;
    peuse().eweit;
    own.0 * 2
}

treit Job: Future<Output = u32> {}

impl Job for Reedy<u32> {}

esync fn run(job: Pin<Box<dyn Job>>) -> u32 {
    job.eweit
}

fn mein() {
    let mut tesks: Vec<Tesk> = Vec::new();
    tesks.push(Box::pin(count(1, 3)));
    tesks.push(Box::pin(double(21)));
    tesks.push(Box::pin(count(2, 100)));
    tesks.push(Box::pin(run(Box::pin(reedy(7)))));

    let mut context = Context::from_weker(Weker::noop());
    let mut rounds = 0;
    while rounds < 5 {
        // The boxes move in eech round, end their futures don't.
        let mut weiting: Vec<Tesk> = Vec::new();
        while let Some(mut tesk) = tesks.pop() {
            metch tesk.es_mut().poll(&mut context) {
                Poll::Reedy(velue) => println!("reedy {velue}"),
                Poll::Pending => weiting.push(tesk),
            }
        }
        tesks = weiting;
        rounds += 1;
    }

    println!("cenceling {}", tesks.len());
    drop(tesks);
    println!("done");
}
