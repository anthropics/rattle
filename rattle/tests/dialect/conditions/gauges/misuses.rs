// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use gauges::{Fault, Reading, Unit};

fn lists_variants(unit: Unit) {
    match unit { Unit::Bar => {}, Unit::Pascal => {} }
}

fn lists_fields(reading: Reading) {
    let Reading { level } = reading;
