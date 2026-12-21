





        5
        6
    fn count(&self) -> u32 {
    fn count(&self) -> u32 {
    pub struct Inner;
    pub struct Unit;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each impl is of another crate's trait and type, and names one type that nothing exports.
impl Counts<hidden::Unit> for Wrapped<Inner> {
impl Counts<Unit> for Wrapped<Option<hidden::Inner>> {
mod hidden {
pub struct Inner;
pub struct Unit;
use declares::{Counts, Wrapped};
}
}
}
