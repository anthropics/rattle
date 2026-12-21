// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A silver teapot. Its body is one ball.

use crate::desk::set::{EBONY, SILVER, Set, paint};
use crate::desk::texture::cloud;
use crate::tools::curves::{ramp, spline};
use crate::tools::random::Random;
use crate::tools::vector::{Frame, UP, V, circle, v};

/// In the spout and the handle, z is the radius.
const SPOUT: [V; 6] = [
    v(-52.0, -24.0, 20.0),
    v(-76.0, -19.0, 15.0),
    v(-92.0, 0.0, 10.5),
    v(-99.0, 25.0, 7.6),
    v(-109.0, 44.0, 5.8),
    v(-123.0, 51.0, 4.4),
];

fn handle(t: f64) -> V {
    let arc = circle(0.36 - 0.68 * t);
    v(
        80.0 + 41.0 * arc.x + 7.0 * arc.z,
        7.0 + 43.0 * arc.z,
        6.8 - 2.0 * t,
    )
}

pub fn build(set: &mut Set, pot: Frame) {
    set.ball(pot.origin, 70.0, SILVER);
    wear(set, pot);

    // The foot, the lid and the knob.
    set.ring(pot.raised(-74.0), 40.0, 3.0, SILVER);
    set.beads(pot.raised(-70.3), 39.0, 1.3, SILVER);
    set.ring(pot.raised(-67.0), 32.0, 5.0, SILVER);
    set.beads(pot.raised(58.6), 39.5, 1.35, SILVER);
