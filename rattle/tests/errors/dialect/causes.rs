// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A message names the type, the field or the variable that is at fault.

use std::cell::Cell;

struct Opaque;

#[derive(Clone)]
struct Pair {
    pub left: u8,
    right: Opaque,
    pub last: u8,
}

#[derive(PartialEq)]
enum Token {
    End,
    Word(u8, Option<Opaque>),
}

mod wire {
    pub struct Opaque;
}

fn namesakes(it: Option<wire::Opaque>) -> Option<Opaque> {
    it
}

fn associated<C: IntoIterator>(it: C::Item) -> <C::Item as Iterator>::Item
where
    C::Item: Iterator,
{
    it
}

fn wide(it: (&str,)) -> &mut [u8] {
    it
}

fn method_behind_a_bound(it: Vec<Option<Opaque>>) {
    it.clone();
}

trait Pick<T> {
    fn pick(self) -> Option<T>;
}
