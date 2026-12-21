// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small questions about universes and references.

use crate::globals::DefId;
use crate::machine::Machine;
use crate::term::Level;
use crate::value::*;

impl Val {
    pub fn as_universe(self) -> Option<Level> {
