// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a slice is expected, the operand of `&` may be a generic call whose result only derefs to one.

fn either<T>(is_first: bool, first: T, second: T) -> T {
    if is_first { first } else { second }
}

