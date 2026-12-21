// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where conversion answered "different", as a refusal shows it.

use crate::message::Part;

/// What the second telling leaves of a mismatch: the judgment at which conversion answered "different".
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pointed {
    /// the two sides, expected and found, if both can be read: neither is too long, or holds what no author writes
    /// ([`super::shows::Elab::could_be_written`])
    pub pair: Option<(Part, Part)>,
