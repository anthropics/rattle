// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that look at what the crate keeps to itself. No kernel is behind these sessions: the doors are tested in antt-text's `tests/doors`.

mod a_draft_names_older_things;
mod derivation;
mod ids_end;
mod walks;

use crate::globals::{Globals, PreparedItem};
use crate::level::Level;
use crate::syntax::{ConRef, Terms, Tm, TmId};

struct B {
    g: Globals,
}

const LIMITS: crate::store::Limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED);

impl B {
    fn new() -> B {
