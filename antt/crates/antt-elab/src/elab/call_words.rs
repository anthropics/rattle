// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is said of any call of a tactic.

/// The remark on what the set `set` stands for in a list of a tactic's call ([`crate::matter::Added::WhatTheSetStandsFor`]): `members`, and more if `and_more`.
pub(crate) fn what_the_set_stands_for(
    set: &str,
    mut members: Vec<String>,
    and_more: bool,
