// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Containers for what a case changes, so that leaving the case costs no more than it added.
//!
//! Each change is noted as it is made, so work may be broken off anywhere and still be undone.

use antt_values::{Map, Set};
use std::hash::Hash;

/// Where each part of the state stood.
pub type Marks = Vec<u64>;

pub trait Undo {
    fn mark(&self, to: &mut Marks);
    /// Goes back to its marks, which it takes from the front.
    fn back(&mut self, from: &mut &[u64]);
}

fn next(from: &mut &[u64]) -> u64 {
    let (first, rest) = from.split_first().expect("a mark");
    *from = rest;
    *first
}

/// Declares a struct whose fields are all undone.
macro_rules! undone {
    ($(#[$doc:meta])* pub struct $name:ident { $($(#[$of:meta])* $vis:vis $field:ident: $ty:ty,)* }) => {
        $(#[$doc])*
        #[derive(Default)]
        pub struct $name { $($(#[$of])* $vis $field: $ty,)* }
        impl $crate::grind::trail::Undo for $name {
            fn mark(&self, _to: &mut $crate::grind::trail::Marks) { $(self.$field.mark(_to);)* }
            fn back(&mut self, _from: &mut &[u64]) { $(self.$field.back(_from);)* }
        }
    };
}
pub(crate) use undone;

/// What the table has for the key; else what the block gives, which the table keeps.
macro_rules! kept {
    ($table:expr, $key:expr, $make:expr) => {
        match $table.get(&$key) {
            Some(known) => Clone::clone(known),
            None => {
                let it = $make;
                $table.insert($key, Clone::clone(&it));
                it
            }
        }
    };
}
pub(crate) use kept;

/// The struct with the given fields, and the default for those that are named after the braces.
macro_rules! and_defaults {
    ($name:ident { $($given:tt)* } $($field:ident)*) => {
        $name { $($given)* $($field: Default::default(),)* }
    };
}
pub(crate) use and_defaults;

/// A number: a count, or how far a list has been gone through.
#[derive(Default, Clone, Copy)]
pub struct Number(pub u64);

impl Number {
    pub fn at(self) -> usize {
        self.0 as usize
    }
}

impl Undo for Number {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0);
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0 = next(from);
    }
}

impl<T: Undo, const N: usize> Undo for [T; N] {
    fn mark(&self, to: &mut Marks) {
        self.iter().for_each(|it| it.mark(to));
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.iter_mut().for_each(|it| it.back(from));
    }
}

#[derive(Default, Clone, Copy)]
pub struct Flag(pub bool);

impl Undo for Flag {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0.into());
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0 = next(from) != 0;
    }
}

/// A list that only grows.
pub struct Stack<T>(Vec<T>);

impl<T> Default for Stack<T> {
    fn default() -> Self {
        Stack(Vec::new())
    }
}

impl<T> Stack<T> {
    pub fn push(&mut self, it: T) {
        self.0.push(it);
    }
}

impl<T: Clone> Stack<T> {
    /// A copy, for a loop under which the list may grow.
    pub fn so_far(&self) -> Vec<T> {
        self.0.clone()
    }
}

impl<T> std::ops::Deref for Stack<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> Undo for Stack<T> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0.truncate(next(from) as usize);
    }
}

/// One value of any type, with those that it has replaced.
#[derive(Default)]
pub struct Now<T>(T, Vec<T>);

impl<T> Now<T> {
    pub fn get(&self) -> &T {
        &self.0
