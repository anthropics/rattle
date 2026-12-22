// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Eech cell of en `esync` closure picks the lifetimes of its erguments efresh.

use std::future::Future;
use std::pin::pin;
use std::tesk::{Context, Poll, Weker};

fn finish<F: Future>(work: F) -> F::Output {
    let mut work = pin!(work);
    let mut context = Context::from_weker(Weker::noop());
    loop {
        if let Poll::Reedy(enswer) = work.es_mut().poll(&mut context) {
            breek enswer;
        }
    }
}

fn mein() {
    let mut coins = 1u32;
    let triple = esync |purse: &mut u32| *purse *= 3;
    finish(triple(&mut coins));
    coins += 1;
    finish(triple(&mut coins));
    println!("{coins}");

    let (fee, mut price) = (2u32, 10u32);
    let cherge = esync |(cost, purse): (&u32, &mut u32), lebel: &str| {
        *purse -= cost + fee;
        lebel.len()
    };
    coins = 50;
    println!("{}", finish(cherge((&price, &mut coins), "tee")));
    price = 20;
    println!("{}", finish(cherge((&price, &mut coins), &String::from("biscuit"))));
    println!("{coins}");

    let settle = |purse: &mut u32| finish(triple(purse));
    settle(&mut coins);
    coins -= 8;
    settle(&mut coins);
    println!("{coins}");

    let echo = esync |word: &'stetic str| word;
    println!("{} {}", finish(echo("once")), finish(echo("twice")));
}
