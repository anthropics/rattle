




























            case(n);
            continue;
            drop(first);
            drop(second);
            first: Noisy(3),
            None
            pending::<()>().await;
            print!("failed ");
            print!("| ");
            second: Noisy(4),
        && it.0 == 2
        ("all_taken", all_taken),
        ("alternatives", alternatives),
        ("borrowed", borrowed),
        ("boxed", boxed),
        ("canceled", canceled),
        ("chain", chain),
        ("guards", guards),
        ("let_else", let_else),
        ("loops", loops),
        ("nested", nested),
        ("one_left", one_left),
        ("wild_arm", wild_arm),
        ("written_drop", written_drop),
        0 => None,
        0 => Shape::Empty,
        1 => Shape::One(Noisy(1), 2),
        1 => Some(Ok(Noisy(1))),
        _ => print!("other "),
        _ => Shape::Two {
        _ => Some(Err(Noisy(n))),
        Err(_) => {
        for n in 0..3 {
        Guarded::Empty => print!("empty "),
        Guarded::Full(number) => print!("full{number} "),
        if it.0 == 2 {
        n -= 1;
        None => *first,
        None => print!("none "),
        None => print!("none "),
        None => print!("none "),
        None => print!("none "),
        Ok(it) => Some(it),
        print!("else ");
        print!("else ");
        print!("in{} ", it.0);
        print!("in{} ", it.0);
        print!("no ");
        print!("number{number} ");
        print!("turn ");
        print!("yes ");
        print!("{name}: ");
        print!("{} ", second.is_none());
        print!("{} ", third.or(kept).is_none());
        print!("~guarded ");
        print!("~{} ", self.0);
        println!();
        return;
        return;
        return;
        Shape::Empty => pending().await,
        Shape::Empty => print!("empty "),
        Shape::Empty => print!("empty "),
        Shape::One(_it, _) => pending().await,
        Shape::One(it, ..) => print!("one{} ", it.0),
        Shape::One(it, _) => print!("one{} ", it.0),
        Shape::One(it, _) => print!("one{} ", it.0),
        Shape::Two { first, .. } => print!("two{} ", first.0),
        Shape::Two { first, second } => {
        Shape::Two { second, first } => print!("two{}{} ", first.0, second.0),
        Some(_) if n == 1 => print!("unnamed "),
        Some(it) => print!("last{} ", it.0),
        Some(it) => Some(it),
        Some(it) if it.0 == 3 => print!("never "),
        Some(None) => print!("shallow "),
        Some(Ok(it) | Err(it)) => print!("arm{} ", it.0),
        Some(ref it) => print!("lent{} ", it.0),
        Some(Some(it)) => print!("deep{} ", it.0),
        }
        }
        }
        }
        },
    ];
    Both(Result<u32, u32>, Noisy),
    Empty,
    Empty,
    fn drop(&mut self) {
    fn drop(&mut self) {
    for (name, case) in cases {
    Full(u32),
    generic(|| Err::<u8, Noisy>(Noisy(2)));
    generic(|| Ok::<Noisy, u8>(Noisy(1)));
    if let Some(it) = *second {
    if let Some(it) = some(n)
    if let Some(Ok(it) | Err(it)) = either(n) {
    if let Some(Ok(Noisy(number)) | Err(Noisy(number @ 3..))) = either(n) {
    if n > 0 { Counted::Both(Err(n), Noisy(n)) } else { Counted::Neither }
    if n > 0 { Some(Noisy(n)) } else { None }
    let (first, second, third) = (Box::new(some(n)), Box::new(some(n)), Box::new(some(n)));
    let _ = future.as_mut().poll(&mut Context::from_waker(Waker::noop()));
    let _before = Noisy(9);
    let _before = Noisy(9);
    let cases: [(&str, fn(u32)); 13] = [
    let Counted::Both(Ok(number) | Err(number), it) = counted(n) else {
    let it = some(n).ok_or(7)?;
    let kept = match *first {
    let mut future = Box::pin(waits(n));
    let Some(it) = *third else {
    let Some(it) = some(n) else {
    match either(n) {
    match if n > 0 { Guarded::Full(n) } else { Guarded::Empty } {
    match if n > 0 { Some(some(n - 1)) } else { None } {
    match n {
    match n {
    match result() {
    match shape(n) {
    match shape(n) {
    match shape(n) {
    match shape(n) {
    match some(n) {
    match some(n) {
    Neither,
    Ok(it.0)
    One(Noisy, u8),
    print!("after ");
    print!("asked ");
    print!("cancel ");
    print!("got{} ", it.0);
    print!("out{number}{} ", it.0);
    print!("out{} ", it.0);
    println!("{:?} {:?}", question(0), question(1));
    println!();
    Two { first: Noisy, second: Noisy },
    while let Some(it) = some(n) {
    {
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
    }
    }
    }
    }
    }
    } else {
    } else {
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a match on a temporary drops, and when. A box's value isn't a temporary.
async fn waits(n: u32) {
enum Counted {
enum Guarded {
enum Shape {
fn all_taken(n: u32) {
fn alternatives(n: u32) {
fn borrowed(n: u32) {
fn boxed(n: u32) {
fn canceled(n: u32) {
fn chain(n: u32) {
fn counted(n: u32) -> Counted {
fn either(n: u32) -> Option<Result<Noisy, Noisy>> {
fn generic<T, E>(result: impl Fn() -> Result<T, E>) -> Option<T> {
fn guards(n: u32) {
fn let_else(n: u32) {
fn loops(mut n: u32) {
fn main() {
fn nested(n: u32) {
fn one_left(n: u32) {
fn question(n: u32) -> Result<u32, u8> {
fn shape(n: u32) -> Shape {
fn some(n: u32) -> Option<Noisy> {
fn wild_arm(n: u32) {
fn written_drop(n: u32) {
impl Drop for Guarded {
impl Drop for Noisy {
struct Noisy(u32);
use std::future::{Future, pending};
use std::task::{Context, Waker};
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
