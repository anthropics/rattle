







                circle(twists * t + strand as f64 / 3.0),
                way.cross(UP).unit(),
            (center, 0.6)
            );
            0.9 * p.z,
            1.08 * p.x + 15.0 * droop,
            let (side, turn) = (
            let center = path(t) + (side * turn.x + side.cross(way) * turn.z) * 0.7;
            let outline = spline(&PURSE, 0.25 + length * t);
            let way = (path(t + 1e-4) - path(t)).unit();
            p.y - 0.45 * droop * p.x,
            slumped(circle(0.24 + turns * t) * (outline.x + 4.0 + 2.0 * t) + UP * outline.y)
        (i.floor() + 500.0, z)
        (j.floor(), x)
        (p, paint(color))
        (p, paint(red.mix(v(0.16, 0.04, 0.034), scuff)).gloss(0.2))
        ))
        0.0
        0.8
        1.0
        cord(set, 25.0 * length, tail);
        let (outline, way) = (spline(&PURSE, b), circle(a));
        let (relief, color) = weave(x, z);
        let (x, z) = (330.0 * a, 210.0 * b);
        let dents = 2.0 * crease(v(x / 50.0, 1.0, drift / 24.0));
        let dents = 3.0 * noise(p * 0.07) + 3.0 * crease(v(p.x / 24.0, p.y / 11.0, p.z / 24.0));
        let depth = outline.z * (0.8 + 0.5 * noise(way * 2.6 + UP * (3.0 * b + 5.0)));
        let drift = z + 26.0 * noise(v(x / 120.0, 4.0, z / 110.0)) + 0.0022 * (z - 90.0) * x;
        let droop = ramp(10.0, 85.0, p.y);
        let flat = napkin.at(v(x + wander, 0.0, lean - 0.55 * z - 0.25 * drift));
        let folds = 23.0 * fold(x, drift) * loose * ramp(365.0, 270.0, x);
        let frill = 3.5 * noise(way * 2.5) * ramp(0.25, 0.0, b);
        let grain = 0.8 * crease(p * 0.14) + 0.16 * crease(p * 0.6);
        let hem = 0.8 * ramp(7.5, 6.0, inset.min(x).min(330.0 - x));
        let inset = z.min(210.0 - z);
        let lean = 8.0 * fold(x, drift) - 4.5 * (fold(x, drift + 4.0) - fold(x, drift - 4.0));
        let loose = ramp(33.0, 78.0, (flat - weight).length()) * ramp(-4.0, 30.0, inset);
        let p = flat + UP * (2.6 + folds - dents - wrinkles + hem + relief);
        let p = hide(a, b);
        let p = way * (outline.x + depth * pleat) + UP * outline.y;
        let phase = 11.0 * a + 0.9 * noise(way * 1.8 + UP * (2.2 * b));
        let pleat = 2.0 * (circle(0.5 * phase).x.powi(2) + 0.03).sqrt() - 1.3;
        let red = v(0.115, 0.018, 0.018) * (1.0 + 0.35 * cloud(p * 0.15, 5));
        let scuff = ramp(0.2, 1.3, cloud(p * 0.09, 3) + 0.7 * cloud(p * 0.9, 2));
        let silk = paint(v(0.3, 0.2, 0.1) * set.pick(0.7, 1.2)).gloss(0.6);
        let tail = |t: f64| {
        let wander = 7.0 * noise(v(0.0, 9.0, z / 35.0));
        let wrinkles = 0.7 * crease(v(x / 13.0, 5.0, z / 22.0));
        purse.at(v(
        set.ball(tail(1.0), 2.8, BRASS);
        set.tube((20.0 * twists) as u32, silk, |t| {
        slumped(p + way * ((dents + grain) * ramp(0.25, 0.65, b)) + UP * frill)
        });
        };
    (height, color)
    // It slumps to one side.
    bump(wrap(phase, 1.0) - 0.5, 0.48) * ramp(-1.0, 0.8, noise(v(x / 75.0, phase.floor(), 0.0)))
    cord(set, 28.0, tie);
    for (turns, length) in [(-0.02, 0.36), (-0.1, 0.46)] {
    for strand in 0..3 {
    let (thread, along) = if warp {
    let color = v(0.39, 0.36, 0.325).mix(v(0.04, 0.06, 0.1), dye) * (1.0 + 0.18 * slub);
    let dye = if !dyed {
    let dyed = stripe < 4.5 || (stripe - 9.0).abs() < 1.0;
    let height = (0.08 + 0.04 * noise(v(x / 2.0, 0.0, z / 2.0))) * (PI * i).sin() * (PI * j).sin();
    let hide = |a: f64, b: f64| {
    let i = x / 0.95 + 0.5 * noise(v(x / 5.0, 0.0, z / 9.0));
    let j = z / 0.95 + 0.5 * noise(v(x / 9.0, 3.0, z / 5.0));
    let phase = (z + 0.3 * x * (1.0 - z / 150.0)) / 39.0 + 0.45 * noise(v(x / 95.0, 2.0, z / 45.0));
    let slub = noise(v(thread * 3.0, along / 11.0, 0.0)) + hash(thread as i64) - 0.5;
    let slumped = |p: V| {
    let stripe = ((z - 105.0).abs() - 82.0).abs();
    let tie = |t: f64| slumped(circle(2.0 * t) * 9.6 + UP * (51.5 + 5.0 * t));
    let warp = (i as i64 + j as i64) % 2 == 0;
    set.skin(0.3, 0.6, |a, b| {
    set.skin(0.33, 0.5, |a, b| {
    set.tube(3000, paint(v(0.12, 0.032, 0.026)), |t| (hide(t, 0.0), 1.05));
    v(13.0, 46.0, 4.0),
    v(13.0, 62.0, 4.0),
    v(18.0, 69.0, 5.0),
    v(22.0, 0.0, 0.0),
    v(24.0, 36.0, 5.0),
    v(33.0, 24.0, 3.5),
    v(35.0, 3.0, 1.0),
    v(38.0, 12.0, 1.8),
    v(7.5, 54.0, 1.6),
    }
    }
    } else if warp {
    } else {
    } else {
    });
    });
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A linen napkin and a leather purse.
/// It lies flat where a weight stands on it.
/// The height and color of the thread that is on top.
/// The purse's outline from the top. z is the depth of its pleats.
/// Three strands, twisted round a path.
];
const PURSE: [V; 9] = [
fn cord(set: &mut Set, twists: f64, path: impl Fn(f64) -> V) {
fn fold(x: f64, z: f64) -> f64 {
fn weave(x: f64, z: f64) -> (f64, V) {
pub fn napkin(set: &mut Set, napkin: Frame, weight: V) {
pub fn purse(set: &mut Set, purse: Frame) {
use crate::desk::set::{BRASS, Set, paint};
use crate::desk::texture::{cloud, crease, noise};
use crate::tools::curves::{bump, ramp, spline, wrap};
use crate::tools::random::hash;
use crate::tools::vector::{Frame, UP, V, circle, v};
use std::f64::consts::PI;
}
}
}
}
}
