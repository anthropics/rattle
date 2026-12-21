







        self.size() == other.size()
        self.size().cmp(&other.size())
        Some(self.cmp(other))
    fn cmp(&self, other: &Self) -> Ordering {
    fn eq(&self, other: &Self) -> bool {
    fn max(&self, other: &dyn Part) -> u8;
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    fn size(&self) -> u8;
    let _ = <dyn Part>::max(one, other);
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A path from a `dyn` doesn't pick an order's method over its trait's.
impl Eq for &dyn Part {}
impl Ord for &dyn Part {
impl PartialEq for &dyn Part {
impl PartialOrd for &dyn Part {
pub fn larger(one: &dyn Part, other: &dyn Part) {
trait Part {
use std::cmp::Ordering;
}
}
}
}
}
