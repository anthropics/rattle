// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each impl is of another crate's trait and type, and names one type that nothing exports.

use declares::{Counts, Wrapped};

mod hidden {
    pub struct Unit;
    pub struct Inner;
}

pub struct Inner;
