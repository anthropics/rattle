


























            drop(guard);
            number += 1;
        *self.0 += 1;
        0
        _ => drop(text),
        None => number += 1,
        None => number += 1,
        None => number += 1,
        None => number += 1,
        None => number += 1,
        None => number += 1,
        None => pause().await,
        None => {}
        None => {}
        Some(guard) => drop(guard),
        Some(guard) => drop(guard),
        Some(guard) => drop(guard),
        Some(guard) => drop(guard),
        Some(guard) => drop(guard),
        Some(guard) => {
        Some(it) => drop(it),
        Some(it) => drop(it),
        Some(lent) => drop(lent),
        }
    drop(text);
    Err(Guard(number))
    fn drop(&mut self) {
    fn from(_guard: Guard<'_>) -> u8 {
    fn lend(number: &'a mut u32) -> Option<Self::Lent>;
    is_send(over_an_await());
    let none: Option<Box<dyn Object + 'static>> = None;
    let none: Option<Guard<'static>> = None;
    match boxed(&mut number) {
    match hidden(&mut number) {
    match lock(&mut number) {
    match lock(&mut number) {
    match none.or(boxed(&mut number)) {
    match none.or(lock(&mut number)) {
    match shared() {
    match shared() {
    match T::lend(&mut number) {
    None
    Ok(try_lock(&mut number)? + number)
    Some(Box::new(Guard(number)))
    Some(Guard(number))
    Some(Guard(number))
    type Lent;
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A temporary that a destructor may see keeps its loans, and its place in a future, to the end of the match.
async fn over_an_await() {
async fn pause() {}
fn after_a_question(mut number: u32) -> Result<u32, u8> {
fn after_the_move(mut number: u32) {
fn beside_a_static_object(mut number: u32) {
fn beside_a_static_one(mut number: u32) {
fn boxed(number: &mut u32) -> Option<Box<dyn Object + '_>> {
fn hidden(number: &mut u32) -> Option<impl Sized + '_> {
fn in_an_arm_too_many(text: String) {
fn in_another_arm(mut number: u32) {
fn is_send<T: Future + Send>(_future: T) {}
fn lock(number: &mut u32) -> Option<Guard<'_>> {
fn main() {
fn shared() -> Option<Rc<u8>> {
fn through_a_hidden_type(mut number: u32) {
fn through_a_projection<T: for<'a> Lends<'a>>(mut number: u32) {
fn through_an_object(mut number: u32) {
fn try_lock(number: &mut u32) -> Result<u32, Guard<'_>> {
impl Drop for Guard<'_> {
impl From<Guard<'_>> for u8 {
impl Object for Guard<'_> {}
struct Guard<'a>(&'a mut u32);
trait Lends<'a> {
trait Object {}
use std::future::Future;
use std::rc::Rc;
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
