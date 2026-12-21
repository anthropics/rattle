// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Debug assertions are on here, and off in the crate below.

fn count() -> u32 {
    let mut calls = 0;
    debug_assert!({ calls += 1; true });
    debug_assert_eq!({ calls += 10; 1 }, 1, "a message with {}", calls);
    debug_assert_ne!({ calls += 100; 1 }, 2);
