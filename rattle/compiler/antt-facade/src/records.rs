








        bytes.get(records_length(bytes)..).unwrap_or_default()
        let all = BTreeSet::from_iter(self.0.iter().chain([&own]));
        let lines = all.into_iter().flat_map(|record| [record, &b"\n"[..]]);
        let records = lines_of(bytes).map(|line| line.trim_ascii_end().to_vec());
        self.0.extend(records);
        self.0.iter().cloned().collect()
        Vec::from_iter(lines).concat()
    /// A check hands on its own record, and all that it was given.
    /// Adds those that the bytes start with, and returns the rest.
    let lines = bytes.split_inclusive(|&byte| byte == b'\n');
    lines.take_while(|line| line.starts_with(b"{"))
    lines_of(interface).map(<[u8]>::len).sum()
    pub(crate) fn encode_with(&self, own: Vec<u8>) -> Vec<u8> {
    pub(crate) fn take_from<'a>(&mut self, bytes: &'a [u8]) -> &'a [u8] {
    pub(crate) fn to_vec(&self) -> Vec<Vec<u8>> {
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! agree on every statement, while a lemma in each rests on one in the other. antt rules that out from
//! An interface doesn't change when an opaque body behind it does. So interfaces from two builds could
//! the records: each module was checked once, and each interface that was read was written earlier.
//! What each check read and wrote, by which the last check links a build.
/// A record is one line of JSON.
/// does, so a build may cut them off, if some check that leads to the last one gets them back.
/// How many of an interface's first bytes are records. Those change whenever anything that its check read
/// Where a check of whole folders keeps its records, in its cache.
fn lines_of(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
impl Records {
pub fn records_length(interface: &[u8]) -> usize {
pub(crate) const IN_CACHE: &str = "link-records";
pub(crate) struct Records(BTreeSet<Vec<u8>>);
use std::collections::BTreeSet;
}
}
}
