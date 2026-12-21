// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant is still checked after it drops a type whose fields it can't see.

use std::ops::RangeInclusive;

const DIGITS: RangeInclusive<u8> = 0..=9;
