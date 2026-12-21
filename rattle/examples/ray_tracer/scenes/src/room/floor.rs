// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Herringbone parquet, and a rug.

use crate::room::set::{Set, matte, shiny};
use crate::room::texture::{grain, mottle, noise};
use crate::tools::curves::{ramp, steps, wrap, zigzag};
use crate::tools::vector::{UP, V, v};

const RED: V = v(76.0, 20.0, 16.0);
const NAVY: V = v(13.0, 16.0, 24.0);
const CREAM: V = v(124.0, 102.0, 76.0);
const OCHER: V = v(96.0, 56.0, 28.0);
const TEAL: V = v(36.0, 48.0, 50.0);

pub fn parquet(set: &mut Set) {
    for row in steps(-10.0, 90.0, 1.0) {
        for band in steps(-9.0, 9.0, 1.0) {
            let start = v(80.0 * row + 960.0 * band, -10.0, 80.0 * row);
            board(set, start, v(1.0, 0.0, 0.0), v(0.0, 0.0, 1.0));
            let next = start + v(0.0, 0.0, 80.0);
            board(set, next, v(0.0, 0.0, 1.0), v(1.0, 0.0, 0.0));
        }
    }
}

fn board(set: &mut Set, start: V, along: V, across: V) {
    if start.x < -680.0 || start.x > 5000.0 || start.z < -500.0 || start.z > 6000.0 {
        return;
    }
    let oak = v(84.0, 47.0, 26.0).fade(v(100.0, 64.0, 37.0), set.pick(0.0, 1.0))
        * set.pick(0.55, 1.05);
    let (seed, gap, polish) = (
        set.pick(0.0, 900.0),
        set.pick(0.8, 2.4),
        set.pick(0.8, 1.15),
    );
    let (rows, columns) = if start.z < 3000.0 && start.x < 3900.0 {
        (48.0, 48.0)
    } else {
        (2.0, 1.0)
    };
    let (long, wide) = ((480.0 - gap) / rows, (80.0 - gap) / columns);
    for a in steps(0.0, 479.9 - gap, long) {
        for b in steps(0.0, 79.9 - gap, wide) {
            let p = start + along * a + across * b;
            let rim = if columns > 1.0 && (b < 1.0 || b > 75.0) {
                0.55
            } else {
                1.0
            };
            let pores = 1.0 - 0.5 * ramp(0.2, 0.8, mottle(v(a / 9.0, b, 40.0 * seed), 11.0));
            let (figure, wear) = (grain(a, b, seed) * pores * rim, mottle(p, 420.0));
            let gloss = 0.27 * polish * figure * (1.0 - 0.5 * wear);
            if p.x > -200.0 {
                let size = along * long + across * wide + UP * 10.0;
                set.block(
                    p,
                    size,
