// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A query of the program's own type.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::lang::rust::collections::LooseEquivalent;

trait Shows<Q> {
    fn shown(&self) -> &Q;
}

impl Shows<u8> for u8 {
    fn shown(&self) -> &u8 {
        self
    }
}

struct By<'a, Q>(&'a Q);

impl<Q> Clone for By<'_, Q> {
    fn clone(&self) -> Self {
        *self
    }
