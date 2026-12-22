
























        (first + self.len() as u8, second)
        println!("drop {}", self.0);
        println!("{sum}");
        self.0 + more + 100 * Arc::strong_count(&self) as u32
        self.len() + 100 * Rc::strong_count(&self)
    1
    downcasts();
    drop((both, shown));
    drop(both.clone() as Arc<dyn Base + Send>);
    fn add(self: Arc<Self>, more: u32) -> u32 {
    fn add(self: Arc<Self>, more: u32) -> u32;
    fn drop(&mut self) {
    fn length(self: Rc<Self>) -> usize {
    fn length(self: Rc<Self>) -> usize;
    fn pick(self: Rc<Self>, first: T, second: Self::Other) -> (T, Self::Other);
    fn pick(self: Rc<Self>, first: u8, second: char) -> (u8, char) {
    if let Poll::Ready(sum) = future.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
    let base: Arc<dyn Base> = both.clone();
    let both: Arc<dyn Both + Send + Sync> = Arc::new(Loud(3, 0));
    let Err(number) = number.downcast::<u8>() else { return };
    let length: Rc<dyn Length> = text.clone();
    let mut future = Box::pin(in_a_future(Arc::new(Loud(6, 0))));
    let number: Arc<dyn Any + Send + Sync> = Arc::new(5u32);
    let picks: Rc<dyn Picks<u8, Other = char>> = Rc::new(String::from("ab"));
    let shown: Arc<dyn Debug + Send> = both.clone();
    let text: Rc<dyn Any> = Rc::new(String::from("text"));
    let text: Rc<dyn Shown> = Rc::new(String::from("abc"));
    object.clone().add(one().await) + one().await + object.add(2)
    println!("{:?} {:?}", number.downcast::<u32>().ok(), text.downcast::<String>().ok());
    println!("{:?}", leaves_early(Arc::new(Loud(4, 0)), None));
    println!("{:?}", leaves_early(Arc::new(Loud(5, 0)), Some(1)));
    println!("{:?}", picks.pick(1, 'c'));
    println!("{} {} {:?}", base.clone().add(1), both.clone().add(2), shown);
    println!("{} {}", length.length(), text.length());
    println!("{}", base.add(3));
    Some(object.add(more?))
    type Other = char;
    type Other;
    }
    }
    }
    }
    }
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The second field moves the value away from the counts.
async fn in_a_future(object: Arc<dyn Base>) -> u32 {
async fn one() -> u32 {
fn downcasts() {
fn leaves_early(object: Arc<dyn Base>, more: Option<u32>) -> Option<u32> {
fn main() {
impl Base for Loud {
impl Both for Loud {}
impl Drop for Loud {
impl Length for String {
impl Picks<u8> for String {
impl Shown for String {}
struct Loud(u32, u128);
trait Base {
trait Both: Base + Debug {}
trait Length {
trait Picks<T> {
trait Shown: Length + Debug {}
use std::any::Any;
use std::fmt::Debug;
use std::future::Future;
use std::rc::Rc;
use std::sync::Arc;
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
