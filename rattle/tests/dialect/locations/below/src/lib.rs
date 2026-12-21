// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::panic::Location;

#[track_caller]
pub fn here() -> String {
    Location::caller().to_string()
}
