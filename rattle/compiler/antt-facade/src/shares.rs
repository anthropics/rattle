




    let helpers = HELPERS.min(shares.len() / 4);
    threads::for_each(shares, 1 + helpers, work);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Divides work on many bytes among threads.
/// A thread takes this many bytes at a time.
/// At most this many threads help the calling one.
/// Does the work for each share, in any order.
const HELPERS: usize = 7;
pub(crate) const SHARE: usize = 1 << 20;
pub(crate) fn for_each<T>(shares: impl ExactSizeIterator<Item = T> + Send, work: impl Fn(T) + Sync) {
use crate::threads;
}
