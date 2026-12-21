







    let Reading { level } = reading;
    match unit { Unit::Bar => {}, Unit::Pascal => {} }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn builds() -> Reading { Reading { level: 1, ..Reading::default() } }
fn builds_tuple() -> Fault { Fault::Leaking(1) }
fn builds_unit() -> Fault { Fault::Stuck }
fn lists_fields(reading: Reading) {
fn lists_variants(unit: Unit) {
fn matches_tuple(fault: Fault) -> bool { matches!(fault, Fault::Leaking(_)) }
fn passes_constructor() -> Option<Fault> { Some(1).map(Fault::Leaking) }
use gauges::{Fault, Reading, Unit};
}
}
