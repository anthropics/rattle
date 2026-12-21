// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A temporary that a destructor may see keeps its loans, and its place in a future, to the end of the match.

use std::future::Future;
use std::rc::Rc;

struct Guard<'a>(&'a mut u32);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

trait Object {}

impl Object for Guard<'_> {}

trait Lends<'a> {
    type Lent;

    fn lend(number: &'a mut u32) -> Option<Self::Lent>;
}

fn lock(number: &mut u32) -> Option<Guard<'_>> {
    Some(Guard(number))
}

fn boxed(number: &mut u32) -> Option<Box<dyn Object + '_>> {
    Some(Box::new(Guard(number)))
}

fn hidden(number: &mut u32) -> Option<impl Sized + '_> {
    Some(Guard(number))
}

fn in_another_arm(mut number: u32) {
    match lock(&mut number) {
        Some(guard) => drop(guard),
        None => number += 1,
    }
}

fn after_the_move(mut number: u32) {
    match lock(&mut number) {
        Some(guard) => {
            drop(guard);
            number += 1;
        }
        None => {}
    }
}

fn through_an_object(mut number: u32) {
    match boxed(&mut number) {
        Some(guard) => drop(guard),
        None => number += 1,
    }
}

fn through_a_hidden_type(mut number: u32) {
    match hidden(&mut number) {
        Some(guard) => drop(guard),
        None => number += 1,
    }
