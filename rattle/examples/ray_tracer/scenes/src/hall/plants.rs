// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The garden, and what has crept or blown in from it.

use crate::hall::building::BAY;
use crate::hall::grains::{View, away, ball, block, slope};
use crate::hall::texture::{jitter, noise, wobble};
use crate::tools::vector::{UP, V, v};
use optics::Thing;

fn leaf(things: &mut Vec<Thing>, at: V, normal: V, size: f64, color: V, seed: i64) {
    let length = normal.cross(jitter(seed)).unit();
    let width = normal.cross(length).unit();
    for i in -7..8 {
        for j in -5..6 {
            let (a, b) = (i as f64 / 7.0, j as f64 / 7.0);
            if b.abs() <= 0.68 * (1.0 - a * a) * (1.0 - 0.4 * a) {
                let curl = 0.3 * b * b + 0.25 * wobble(seed).abs() * a * a;
                let spot = at + (length * a + width * b + normal * curl) * size;
                let shade = color * (1.0 + 0.3 * noise(spot * 60.0));
                things.push(ball(spot, 0.115 * size, shade, 0.01));
            }
        }
    }
}

fn ivy(things: &mut Vec<Thing>, mut p: V, seed: i64) {
    let mut heading = UP;
    for n in 1000 * seed..1000 * seed + 260 + (170.0 * wobble(seed)) as i64 {
        let normal = slope(p, 0.02).unit();
        heading = (heading + jitter(n) * 0.25 + v(0.0, 0.04, 0.0)).unit();
        p = p + heading * 0.008 - normal * (0.5 * (away(p) - 0.005));
        things.push(ball(p, 0.005, v(0.16, 0.13, 0.1), 0.0));
        if n % 5 == 0 {
            let green = v(0.13, 0.2, 0.11).mix(v(0.3, 0.4, 0.18), wobble(n).abs());
            let facing = (normal + jitter(n + 1) * 0.6 + v(0.0, 0.5, 0.0)).unit();
            let at = p + normal * 0.05 + jitter(n + 2) * 0.06;
            leaf(things, at, facing, 0.036 + 0.013 * wobble(n + 3), green, n);
        }
    }
}

fn bough(things: &mut Vec<Thing>, view: View, from: V, reach: V, forks: i64, green: V, seed: i64) {
    let (tip, radius) = (from + reach, 0.004 + 0.03 * reach.dot(reach));
    if tip.z < 28.5 && (forks > 2 || view.sees(tip) || view.sees(tip.by(1.0, -1.0, 1.0))) {
        let bark = v(0.14, 0.12, 0.1);
        things.extend((0..30).map(|i| ball(from.mix(tip, i as f64 / 30.0), radius, bark, 0.0)));
