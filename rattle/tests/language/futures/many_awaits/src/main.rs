










            $(let (_held, $weight) = (Ticket($number), Weight($number));)*
            $repeat! { total += rest().await; }
            $repeat! { total += rest().await; }
            (replaced, refilled, unshared) = (Ticket(5), Ticket(6), Err(Rc::new(2000)));
            drop(moved);
            drop(refilled);
            if is_early { drop(maybe); }
            let (mut refilled, mut unshared) = (Ticket(4), Ok(Rc::new(1000u32)));
            let (mut total, moved, mut replaced, maybe) = (0, Ticket(1), Ticket(2), Ticket(3));
            total + given.0 $(+ $weight.0)*
            total += match unshared { Ok(it) | Err(it) => Rc::unwrap_or_clone(it) };
            total += match unshared { Ok(it) | Err(it) => Rc::unwrap_or_clone(it) };
        async fn $name(given: Ticket, is_early: bool) -> u32 {
        outcome = future.as_mut().poll(&mut Context::from_waker(Waker::noop()));
        print!(" {}", self.0);
        run(long(Ticket(7), many < 100), many);
        run(short(Ticket(7), many < 100), few);
        }
    ($name:ident $repeat:ident [$($weight:ident $number:literal)*]) => {
    ($numbers:tt) => { shifts!(short once $numbers); shifts!(long often $numbers); };
    a 20 b 21 c 22 d 23 e 24 f 25 g 26 h 27 i 28 j 29
    drop(future);
    fn drop(&mut self) {
    for (few, many) in [(0, 0), (1, 37), (2, 65), (2, 128), (3, 129)] {
    for _ in 0..polls {
    k 30 l 31 m 32 n 33 o 34 p 35 q 36 r 37 s 38 t 39
    let (mut future, mut outcome) = (Box::pin(future), Poll::Pending);
    let mut next = Poll::Pending;
    poll_fn(move |_| std::mem::replace(&mut next, Poll::Ready(1))).await
    print!(" |");
    println!(" | {outcome:?}");
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Both are `Send`, since `unshared` has been taken apart by every await.
//! One body with 2 awaits and with 128. In the long one, so many variables cross so many awaits that
//! they live in the frame. Both drop the same values in the same order, wherever they are canceled.
/// It has nothing to drop, so it needs no address.
/// Polls it this many times, and then drops it.
]}
async fn rest() -> u32 {
fn main() {
fn run(future: impl Future<Output = u32> + Send, polls: u32) {
impl Drop for Ticket {
macro_rules! fourfold { ($($step:tt)*) => { $($step)* $($step)* $($step)* $($step)* }; }
macro_rules! often { ($($step:tt)*) => { fourfold! { fourfold! { fourfold! { $($step)* } } } }; }
macro_rules! once { ($($step:tt)*) => { $($step)* }; }
macro_rules! shifts {
shifts! {[
struct Ticket(u32);
struct Weight(u32);
use std::future::{Future, poll_fn};
use std::rc::Rc;
use std::task::{Context, Poll, Waker};
}
}
}
}
}
