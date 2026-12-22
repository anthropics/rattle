








        move || (self.get(), next.get())
        move || f(self.get())
        self()
        Self: Sized,
        Self: Sized,
    all.len()
    fn get(&self) -> T {
    fn get(&self) -> T;
    fn map<U, F: Fn(T) -> U>(self, f: F) -> impl Source<U>
    fn then<U>(self, next: impl Source<U>) -> impl Source<(T, U)>
    let total = number().then(twice(number())).map(|(first, rest)| first + rest.iter().sum::<u32>());
    move || vec![source.get(), source.get()]
    println!("{}", count(&twice(number()).map(|all| all).get()));
    println!("{}", total.get());
    where
    where
    {
    {
    || 2
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A trait's argument that only a returned `impl Trait` tells is known to a later closure or coercion.
fn count(all: &[u32]) -> usize {
fn main() {
fn number() -> impl Source<u32> {
fn twice<T>(source: impl Source<T>) -> impl Source<Vec<T>> {
impl<T, F: Fn() -> T> Source<T> for F {
trait Source<T> {
}
}
}
}
}
}
