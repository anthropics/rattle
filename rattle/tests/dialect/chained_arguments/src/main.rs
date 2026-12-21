// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's argument that only a returned `impl Trait` tells is known to a later closure or coercion.

trait Source<T> {
    fn get(&self) -> T;

    fn map<U, F: Fn(T) -> U>(self, f: F) -> impl Source<U>
    where
        Self: Sized,
    {
        move || f(self.get())
    }

    fn then<U>(self, next: impl Source<U>) -> impl Source<(T, U)>
    where
        Self: Sized,
    {
        move || (self.get(), next.get())
    }
}

