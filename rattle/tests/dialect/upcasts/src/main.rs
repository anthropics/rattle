






















        $step;
        $step;
        $step;
        $step;
        println!("drop {}", self.0);
        self.0
        self.0
        self.0 += 1;
        self.name() + extra
    ($step:expr) => {{
    /// This comes before the `Arc`'s own.
    assert!(lent(&2));
    calls();
    fn clone(self: &Arc<Self>) -> u8 {
    fn drop(&mut self) {
    fn grow(&mut self) {
    fn grow(&mut self);
    fn into_name(self: Box<Self>, extra: u8) -> u8 {
    fn name(&self) -> u8 {
    fn name(&self) -> u8;
    four_times!(four_times!(four_times!(four_times!(plant as &dyn Named))));
    growing.grow();
    let boxed: Box<dyn Named> = plant;
    let fern = Fern(5);
    let growing: &mut dyn Growing = &mut *plant;
    let is_large: Box<dyn Fn(&u8) -> bool + Send> = Box::new(|n| *n > 1);
    let lent: &dyn Fn(&u8) -> bool = &is_large;
    let mut plant: Box<dyn Plant + Send> = Box::new(Fern(1));
    let named: &dyn Named = &*plant;
    let step: Box<dyn FnOnce(u8) -> u8> = Box::new(move |n| n + fern.name());
    println!("{:?}", named_with(Box::new(Fern(4)), None));
    println!("{:?}", named_with(boxed, Some(1)));
    println!("{:?}", Some(named).map(Named::name));
    println!("{}", (0..5u8).filter(&is_large).count());
    println!("{}", Arc::new(Fern(9)).clone());
    println!("{}", once(step));
    Some(boxed.into_name(extra?))
    step(1)
    upcasts();
    }
    }
    }
    }
    }
    }};
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Upcasts, boxed receivers, and a `dyn Fn` as a closure.
/// These would be too many if each opened a scope around the rest.
fn calls() {
fn main() {
fn many_upcasts(plant: &dyn Plant) {
fn named_with(boxed: Box<dyn Named>, extra: Option<u8>) -> Option<u8> {
fn once(step: impl FnOnce(u8) -> u8) -> u8 {
fn upcasts() {
impl Drop for Fern {
impl Fern {
impl Growing for Fern {
impl Named for Fern {
impl Plant for Fern {}
macro_rules! four_times {
struct Fern(u8);
trait Growing {
trait Named {
trait Plant: Growing + Named {}
use std::sync::Arc;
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
