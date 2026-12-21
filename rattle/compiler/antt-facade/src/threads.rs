// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shares work that needs little stack among threads.

use std::sync::Mutex;
use std::sync::PoisonError;
use std::thread::Builder;

/// How many small items a thread takes at a time.
const SHARE: usize = 512;

/// The results are in the items' order.
pub(crate) fn map<'a, T: Sync, R: Default + Send>(
    items: &'a [T],
    threads: usize,
    work: impl Fn(&'a T) -> R + Sync,
) -> Vec<R> {
    let mut results = Vec::from_iter(items.iter().map(|_| R::default()));
    let shares = items.chunks(SHARE).zip(results.chunks_mut(SHARE));
    for_each(shares, threads.min(items.len() / SHARE), |(items, results)| {
        items.iter().zip(results).for_each(|(item, to)| *to = work(item));
    });
    results
