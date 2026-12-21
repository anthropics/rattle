// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An initializer may run code that names an associated type of the crate's own impl, and nothing else of it.

trait Gauge {
    type Reading;
}

struct Barometer;

struct Thermometer;

impl Gauge for Barometer {
    type Reading = u16;
}
