// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `mem::discriminant` as a closure, where the numbers aren't the variants' places.

use std::mem::discriminant;

enum Written {
    Five = 5,
    Seven = 7,
