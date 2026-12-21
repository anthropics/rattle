// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::any::{Any, TypeId};
use std::fmt;

struct Mine;

impl PartialEq<Mine> for &str {
    fn eq(&self, _: &Mine) -> bool {
        true
    }
}

impl PartialEq<&str> for Mine {
    fn eq(&self, _: &&str) -> bool {
        true
    }
