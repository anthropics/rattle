// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names that get a verdict.

use std::any::{Any, type_name, type_name_of_val};

mod shapes {
    pub struct Point;
    pub struct main;

    pub enum AVeryLongNameThatTakesMoreThanTwoPiecesToSpell {
        One,
    }
}
