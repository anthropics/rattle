// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each check read and wrote, by which the last check links a build.
//!
//! An interface doesn't change when an opaque body behind it does. So interfaces from two builds could
//! agree on every statement, while a lemma in each rests on one in the other. antt rules that out from
//! the records: each module was checked once, and each interface that was read was written earlier.

use std::collections::BTreeSet;

/// Where a check of whole folders keeps its records, in its cache.
pub(crate) const IN_CACHE: &str = "link-records";

/// How many of an interface's first bytes are records. Those change whenever anything that its check read
/// does, so a build may cut them off, if some check that leads to the last one gets them back.
pub fn records_length(interface: &[u8]) -> usize {
    lines_of(interface).map(<[u8]>::len).sum()
}

/// A record is one line of JSON.
fn lines_of(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    let lines = bytes.split_inclusive(|&byte| byte == b'\n');
    lines.take_while(|line| line.starts_with(b"{"))
