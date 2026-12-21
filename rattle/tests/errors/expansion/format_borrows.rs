// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fmt::Write;

fn bump(x: &mut u32) -> u32 {
    *x += 1;
    *x
