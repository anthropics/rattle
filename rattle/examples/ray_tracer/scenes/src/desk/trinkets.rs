// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Coins, a key and an inkpot.

use crate::desk::set::{BRASS, EBONY, GOLD, Paint, SILVER, Set, paint};
use crate::desk::texture::{cloud, noise};
use crate::tools::curves::{bump, ramp, spline};
use crate::tools::random::Random;
use crate::tools::vector::{Frame, UP, V, circle, v};

pub fn coins(set: &mut Set) {
    set.random = Random(3000);
    let (gold, silver) = (GOLD.gloss(0.93), SILVER.gloss(0.95));

    // The watch leans on the first two.
    let stacks = [
        (36.0, 107.0, 14, gold),
        (68.0, 117.5, 14, silver),
        (96.0, 150.0, 5, gold),
        (140.0, 184.0, 1, silver),
        (186.0, 196.0, 1, gold),
        (218.0, 160.0, 2, gold),
    ];
    for (x, z, count, metal) in stacks {
        for i in 0..count {
            let place = v(
                x + set.pick(-1.3, 1.3),
                2.3 * i as f64,
                z + set.pick(-1.3, 1.3),
            );
            let turns = set.pick(0.0, 1.0);
            coin(set, Frame::new(place, UP, turns), metal);
        }
    }
    let leaning = Frame::new(v(125.0, 2.1, 194.0), v(-0.14, 1.0, 0.09), 0.1);
    coin(set, leaning, gold);
}

/// It bears a cross in a wreath, and has a milled edge.
fn coin(set: &mut Set, coin: Frame, metal: Paint) {
    set.skin(0.2, 0.6, |a, b| {
        let r = 12.2 * b;
        let cross = ramp(-0.3, 0.3, circle(4.0 * a).x - 0.7 + 0.12 * r) * ramp(7.0, 6.4, r);
        let leaves = ramp(-0.7, 0.4, circle(22.0 * a + 0.4 * (r - 9.6).abs()).x);
        let relief = cross.max(bump(r, 2.5)) + 0.7 * leaves * bump(r - 9.6, 1.7);
        let p = coin.at(circle(a) * r + UP * (1.8 + 0.4 * relief));
        (p, metal.tarnished(p))
    });
    set.ring(coin.raised(1.65), 12.3, 0.65, metal);
    for i in 0..84 {
        let edge = circle(i as f64 / 84.0) * 12.6;
        let ridge = |t: f64| (coin.at(edge + UP * (0.6 + 1.1 * t)), 0.5);
        set.tube(5, metal.tarnished(coin.at(edge)), ridge);
    }
}

/// The origin is in the middle of its bow.
pub fn key(set: &mut Set, key: Frame) {
    let steel = paint(v(0.55, 0.53, 0.5)).gloss(0.94);
    for turns in [0.22, 0.5, 0.78] {
        set.ring(
            Frame {
                origin: key.at(circle(turns) * 8.5),
                ..key
