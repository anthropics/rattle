// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One body with 2 awaits and with 128. In the long one, so many variables cross so many awaits that
//! they live in the frame. Both drop the same values in the same order, wherever they are canceled.
//! Both are `Send`, since `unshared` has been taken apart by every await.

use std::future::{Future, poll_fn};
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

struct Ticket(u32);

impl Drop for Ticket {
    fn drop(&mut self) {
        print!(" {}", self.0);
    }
}

/// It has nothing to drop, so it needs no address.
struct Weight(u32);

async fn rest() -> u32 {
    let mut next = Poll::Pending;
    poll_fn(move |_| std::mem::replace(&mut next, Poll::Ready(1))).await
}

macro_rules! once { ($($step:tt)*) => { $($step)* }; }
macro_rules! fourfold { ($($step:tt)*) => { $($step)* $($step)* $($step)* $($step)* }; }
macro_rules! often { ($($step:tt)*) => { fourfold! { fourfold! { fourfold! { $($step)* } } } }; }

macro_rules! shifts {
    ($numbers:tt) => { shifts!(short once $numbers); shifts!(long often $numbers); };
    ($name:ident $repeat:ident [$($weight:ident $number:literal)*]) => {
        async fn $name(given: Ticket, is_early: bool) -> u32 {
            let (mut total, moved, mut replaced, maybe) = (0, Ticket(1), Ticket(2), Ticket(3));
            let (mut refilled, mut unshared) = (Ticket(4), Ok(Rc::new(1000u32)));
