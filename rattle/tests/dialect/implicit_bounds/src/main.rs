// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derives and fields may use a generic impl, whose bounds include the dialect's implicit ones.

use std::iter::Peekable;

struct Handle<'a, T>(&'a T);

impl<T> Clone for Handle<'_, T> {
    fn clone(&self) -> Self {
        Handle(self.0)
    }
}

#[derive(Clone)]
struct Owner<'a, T>(Handle<'a, T>);

#[derive(Eq)]
struct Key<T>(T);

impl<T: PartialEq> PartialEq for Key<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

trait Label {}

impl<T> Label for Key<T> {}

struct Pair<L: Label>(L, L);

struct Keys<T>(Pair<Key<T>>);

/// This derive needs none, so it also holds where an `I::Item` can't be dropped.
#[derive(PartialEq)]
struct Window<T: 'static>(&'static [T]);

trait Compares<I: Iterator> {
    fn same(window: &Window<I::Item>) -> bool
    where
        I::Item: PartialEq + 'static,
    {
        window == window
    }
