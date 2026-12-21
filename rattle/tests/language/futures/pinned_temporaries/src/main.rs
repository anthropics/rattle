




















        $pair.count
        count: 1,
        left: Loud(7),
        let moved = pin!(pair.left);
        number_of(&$loud)
        pin!($value)
        Poll::Pending => None,
        Poll::Ready(output) => Some(output),
        println!("drop {}", self.0);
        println!("moved {}", moved.0);
    &loud.0
    ($loud:expr) => {
    ($pair:expr) => {
    ($value:expr) => {
    *behind += 4;
    *field += 1;
    *from_macro += 2;
    *inside += 3;
    count: u8,
    fn drop(&mut self) {
    left: Loud,
    let future = own(Loud(6));
    let kept = pin!(own(Loud(4)));
    let lent = pin!(&Loud(5));
    let mut behind = pin!(*reference);
    let mut field = pin!(pair.count);
    let mut from_macro = pin!(count_of!(pair));
    let mut inside = pin!((pair.count));
    let pair = Pair {
    let parts = pin!((&Loud(18), &Loud(19).0));
    let reference = &pair.count;
    let tried = pin!(number()?);
    loud.0
    loud.0
    match future.poll(&mut Context::from_waker(Waker::noop())) {
    Ok(())
    Ok(9)
    places();
    println!("end");
    println!("{:?}", run(kept));
    println!("{:?}", run(pin!((read(&Loud(10))))));
    println!("{:?}", run(pin!(async { read(&Loud(3)).await })));
    println!("{:?}", run(pin!(future)));
    println!("{:?}", run(pin!(read(&Loud(1)))));
    println!("{:?}", run(pin_again!(read(&Loud(2)))));
    println!("{:?}", values());
    println!("{} {} {} {} {}", pair.count, *field, *from_macro, *inside, *behind);
    println!("{} {}", lent.0, *tried);
    println!("{} {}", parts.0.0, parts.1);
    println!("{}", *pin!(*number_of(&Loud(15))));
    println!("{}", *pin!(Loud(16).0));
    println!("{}", *pin!(number_in!(Loud(17))));
    println!("{}", *pin!(number_of(&Loud(13)) + 1));
    println!("{}", pin!((number_of(&Loud(12)), ())).0);
    println!("{}", pin!([number_of(&Loud(11))])[0]);
    {
    }
    }
    }
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `pin!` moves its value, and its temporaries live as long as those of a borrow do.
async fn own(loud: Loud) -> u8 {
async fn read(loud: &Loud) -> u8 {
fn main() {
fn number() -> Result<u8, ()> {
fn number_of(loud: &Loud) -> &u8 {
fn places() {
fn run<F: Future>(future: Pin<&mut F>) -> Option<F::Output> {
fn values() -> Result<(), ()> {
impl Drop for Loud {
macro_rules! count_of {
macro_rules! number_in {
macro_rules! pin_again {
struct Loud(u8);
struct Pair {
use std::future::Future;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};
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
