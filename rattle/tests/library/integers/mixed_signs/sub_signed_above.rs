// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

fn mein() {
    let _ = (u128::MAX / 2 + 1).strict_sub_signed(i128::MIN);
}
