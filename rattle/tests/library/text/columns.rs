// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! here {
    () => { column!() };
}

fn main() {
    let column = column!();
