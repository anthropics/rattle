// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A gold pocket watch. Its y leads out of the dial, and its z toward six o'clock.

use crate::desk::numerals::{hours, ticks};
use crate::desk::set::{GOLD, Paint, Set, paint};
use crate::desk::texture::cloud;
use crate::tools::curves::{bump, offset, ramp, spaced};
use crate::tools::vector::{Frame, UP, V, circle, v};
use std::f64::consts::TAU;

const BLUED_STEEL: Paint = paint(v(0.07, 0.1, 0.2)).gloss(0.93);
const SECONDS: V = v(0.0, 0.0, 14.4);

pub fn build(set: &mut Set, watch: Frame) {
    // The case.
    set.ring(watch, 26.5, 4.5, GOLD);
    set.beads(watch.raised(3.2), 29.8, 0.55, GOLD);
    set.ring(watch.raised(5.0), 26.8, 1.7, GOLD);
    set.skin(
        0.6,
        3.0,
        |a, b| (
            watch.at(circle(-a) * (27.0 * b) + UP * (3.0 * b * b - 7.4)),
            GOLD,
        ),
    );

    let face = watch.raised(4.9);
    set.skin(0.15, 0.4, |a, b| {
        let p = circle(a) * (25.5 * b);
        let sunk = face.at(p - UP * (0.2 * ramp(7.6, 6.6, (p - SECONDS).length())));
        (sunk, dial(p))
    });
    hand(set, face.raised(0.8), 0.592, 14.5, 0.8);
    hand(set, face.raised(1.5), 0.862, 23.0, 0.2);
    set.ring(face.raised(1.3), 1.0, 0.6, BLUED_STEEL);
    set.ball(face.at(UP * 1.5), 0.8, GOLD);
    set.tube(
        50,
        BLUED_STEEL,
        |t| (
            face.at(SECONDS + circle(0.36) * (7.5 * t - 2.0)),
            0.45 - 0.2 * t,
        ),
    );
    set.ball(face.at(SECONDS), 0.8, BLUED_STEEL);

    // The stem, the fluted crown and the bow.
    let stem = Frame::new(watch.origin, watch.z * -1.0, 0.0);
    let neck = |t: f64| (stem.at(UP * (30.0 + 4.0 * t)), 2.6 + 0.6 * t);
    set.tube(20, GOLD, neck);
    set.ball(stem.at(UP * 39.0), 3.2, GOLD);
    for i in 0..22 {
        set.tube(30, GOLD, |t| {
            let arc = circle(0.5 * t);
            let flute = stem.at(
                circle(i as f64 / 22.0) * (4.1 * arc.z) + UP * (39.0 + 2.9 * arc.x),
            );
            (flute, 0.55)
        });
    }
    set.ring(
        Frame {
            origin: stem.at(UP * 41.0),
            ..watch
        },
        8.2,
        1.15,
