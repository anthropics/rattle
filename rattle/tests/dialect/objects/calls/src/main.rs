// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a `dyn Fn` that binds lifetimes is a closure itself, and keeps its type.

use std::cell::RefCell;

type Step = Box<dyn Fn(&u8) -> u8>;

fn same<F: Fn(&u8) -> u8>(step: F) -> F {
    step
}

fn run_all<F: Fn(&u8) -> u8>(steps: &[F]) -> u8 {
    steps.iter().fold(1, |value, step| step(&value))
}

fn hidden(step: Step) -> impl Fn(&u8) -> u8 {
    step
}

fn kept<'a, T: 'a>(items: Vec<T>, test: &'a dyn Fn(&T) -> bool) -> impl Iterator<Item = T> + 'a {
    items.into_iter().filter(test)
}

fn count<'a, I: Iterator<Item = &'a u8>>(items: I, test: &dyn Fn(&u8) -> bool) -> usize {
    items.copied().filter(test).count()
}

fn written_twice<F: FnMut(&mut String, &str)>(mut write: F) -> String {
    let mut text = String::new();
    write(&mut text, "a");
    write(&mut text, &String::from("b"));
    text
}

