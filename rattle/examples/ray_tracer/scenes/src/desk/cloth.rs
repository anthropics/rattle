// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A linen napkin and a leather purse.

use crate::desk::set::{BRASS, Set, paint};
use crate::desk::texture::{cloud, crease, noise};
use crate::tools::curves::{bump, ramp, spline, wrap};
use crate::tools::random::hash;
use crate::tools::vector::{Frame, UP, V, circle, v};
use std::f64::consts::PI;

/// It lies flat where a weight stands on it.
pub fn napkin(set: &mut Set, napkin: Frame, weight: V) {
    set.skin(0.33, 0.5, |a, b| {
        let (x, z) = (330.0 * a, 210.0 * b);
        let drift = z + 26.0 * noise(v(x / 120.0, 4.0, z / 110.0)) + 0.0022 * (z - 90.0) * x;
        let lean = 8.0 * fold(x, drift) - 4.5 * (fold(x, drift + 4.0) - fold(x, drift - 4.0));
        let wander = 7.0 * noise(v(0.0, 9.0, z / 35.0));
        let flat = napkin.at(v(x + wander, 0.0, lean - 0.55 * z - 0.25 * drift));
        let inset = z.min(210.0 - z);
        let loose = ramp(33.0, 78.0, (flat - weight).length()) * ramp(-4.0, 30.0, inset);
        let folds = 23.0 * fold(x, drift) * loose * ramp(365.0, 270.0, x);
        let dents = 2.0 * crease(v(x / 50.0, 1.0, drift / 24.0));
        let wrinkles = 0.7 * crease(v(x / 13.0, 5.0, z / 22.0));
        let hem = 0.8 * ramp(7.5, 6.0, inset.min(x).min(330.0 - x));
        let (relief, color) = weave(x, z);
        let p = flat + UP * (2.6 + folds - dents - wrinkles + hem + relief);
        (p, paint(color))
    });
}

fn fold(x: f64, z: f64) -> f64 {
    let phase = (z + 0.3 * x * (1.0 - z / 150.0)) / 39.0 + 0.45 * noise(v(x / 95.0, 2.0, z / 45.0));
    bump(wrap(phase, 1.0) - 0.5, 0.48) * ramp(-1.0, 0.8, noise(v(x / 75.0, phase.floor(), 0.0)))
}

/// The height and color of the thread that is on top.
fn weave(x: f64, z: f64) -> (f64, V) {
    let i = x / 0.95 + 0.5 * noise(v(x / 5.0, 0.0, z / 9.0));
    let j = z / 0.95 + 0.5 * noise(v(x / 9.0, 3.0, z / 5.0));
    let warp = (i as i64 + j as i64) % 2 == 0;
    let (thread, along) = if warp {
        (j.floor(), x)
    } else {
        (i.floor() + 500.0, z)
    };
    let slub = noise(v(thread * 3.0, along / 11.0, 0.0)) + hash(thread as i64) - 0.5;
    let stripe = ((z - 105.0).abs() - 82.0).abs();
    let dyed = stripe < 4.5 || (stripe - 9.0).abs() < 1.0;
    let dye = if !dyed {
        0.0
    } else if warp {
        1.0
    } else {
        0.8
    };
    let color = v(0.39, 0.36, 0.325).mix(v(0.04, 0.06, 0.1), dye) * (1.0 + 0.18 * slub);
    let height = (0.08 + 0.04 * noise(v(x / 2.0, 0.0, z / 2.0))) * (PI * i).sin() * (PI * j).sin();
    (height, color)
}

/// The purse's outline from the top. z is the depth of its pleats.
const PURSE: [V; 9] = [
    v(18.0, 69.0, 5.0),
