





            _ = Builder::new().spawn_scoped(scope, work_off);
            work(item);
        for _ in 1..threads {
        items.iter().zip(results).for_each(|(item, to)| *to = work(item));
        while let Some(item) = next() {
        work_off();
        }
        }
    for_each(shares, threads.min(items.len() / SHARE), |(items, results)| {
    items: &'a [T],
    items: impl Iterator<Item = T> + Send,
    let items = Mutex::new(items);
    let mut results = Vec::from_iter(items.iter().map(|_| R::default()));
    let next = || items.lock().unwrap_or_else(PoisonError::into_inner).next();
    let shares = items.chunks(SHARE).zip(results.chunks_mut(SHARE));
    let work_off = || {
    results
    std::thread::scope(|scope| {
    threads: usize,
    threads: usize,
    work: impl Fn(&'a T) -> R + Sync,
    work: impl Fn(T) + Sync,
    });
    });
    };
) -> Vec<R> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Shares work that needs little stack among threads.
/// How many small items a thread takes at a time.
/// The results are in the items' order.
/// This thread works too, and does it all if no other can be started.
const SHARE: usize = 512;
pub(crate) fn for_each<T>(
pub(crate) fn map<'a, T: Sync, R: Default + Send>(
use std::sync::Mutex;
use std::sync::PoisonError;
use std::thread::Builder;
}
}
