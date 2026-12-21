// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says why a scene was refused.

use optics::{Point, Shape};
use ordinary::Flaw;

pub fn explain(flaw: Flaw) -> String {
    match flaw {
        Flaw::ZFighting(a, b) => format!("z-fighting between {} and {}", name(a), name(b)),
        Flaw::TooWhite(it) => format!("{} has a color of 255, and the limit is 254", name(it)),
        Flaw::HoldsTheEye(it) => format!("the camera is in or on {}", name(it)),
