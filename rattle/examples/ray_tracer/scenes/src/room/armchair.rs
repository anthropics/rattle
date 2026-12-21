// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A leather armchair. The function for each part says how far a point is from it.

use crate::room::books::WALNUT;
use crate::room::set::{BRASS, Coat, Set, fillet, matte, pad, shiny};
use crate::room::texture::{mottle, noise};
use crate::tools::curves::{hypot, ramp, steps, wrap, zigzag};
use crate::tools::vector::{UP, V, v};
use std::f64::consts::PI;

const SEAT: V = v(1480.0, 0.0, 960.0);
const FACING: f64 = -0.05;

fn arms(p: V) -> f64 {
    let q = v(p.x.abs(), p.y, p.z);
    let roll = hypot(q.x - 385.0, q.y - 545.0 + 0.04 * q.z) - 102.0;
    let outline = fillet(
        roll,
        pad(q - v(360.0, 320.0, 0.0), v(72.0, 230.0, 900.0), 20.0),
        30.0,
    );
    let piping = hypot(outline + 14.0, q.z - 398.0) - 6.5;
    (-fillet(-outline, 400.0 - q.z.abs(), 34.0)).min(piping)
}

/// How far the buttons pull the back in.
fn tufts(p: V) -> f64 {
    let (a, b) = (
        zigzag(p.x + 0.75 * p.y, 160.0),
        zigzag(p.x - 0.75 * p.y, 160.0),
    );
    let dimple = ramp(58.0, -25.0, hypot(a, b).max(13.0));
    let crease = 1.0 - (a * (160.0 - a) * b * (160.0 - b) + 4e5).sqrt().sqrt() / 80.0;
    let pleat = 7.0 * ramp(14.0, -6.0, zigzag(p.x, 160.0));
    let below = ramp(890.0, 850.0, p.y);
    ((20.0 * dimple + 19.0 * crease) * below + pleat * (1.0 - below))
        * ramp(370.0, 310.0, p.x.abs())
}

fn back(p: V) -> f64 {
    let q = v(
        p.x,
        p.y + p.x * p.x / 3600.0,
        p.z + 0.2 * (p.y - 450.0) - p.x * p.x / 2400.0,
    );
    pad(q - v(0.0, 570.0, -310.0), v(410.0, 400.0, 110.0), 95.0) + tufts(p)
}

fn cushion(p: V) -> f64 {
    let q = p - v(0.0, 378.0, 95.0);
    let puff = 26.0 * ramp(330.0, 60.0, q.x.abs()) * ramp(400.0, 180.0, q.z.abs());
    let outline = pad(q, v(284.0, 900.0, 335.0), 50.0);
    let height = q.y.abs() - 56.0 - puff + 4.0 * noise(p * 0.008);
    let wrinkles = 3.0 * noise(v(p.x / 24.0 + p.y / 60.0, p.y / 120.0, p.z / 130.0)).abs();
    (-fillet(-outline, -height, 30.0) - wrinkles).min(hypot(outline + 3.0, height + 5.0) - 6.0)
}

fn body(p: V) -> f64 {
    let base = pad(p - UP * 200.0, v(330.0, 110.0, 390.0), 24.0);
    let new = arms(p).min(back(p)).min(cushion(p)).min(base);
    new + 3.4 * noise(p * 0.011) + noise(v(p.x / 50.0, p.y / 40.0, p.z / 14.0))
}

fn pillow(p: V) -> f64 {
    let (x, y) = (0.98 * p.x + 0.17 * p.y, 0.9 * p.y - 0.16 * p.x - 0.4 * p.z);
    let z = 0.91 * p.z + 0.4 * p.y + 7.0 * noise(v(x / 38.0, y / 80.0, 0.0));
    let a = x.abs() / (178.0 + y * y / 1800.0);
    let b = y.abs() / (165.0 + x * x / 1500.0);
    let full = ((1.0 - a * a).max(0.0) * (1.0 - b * b).max(0.0) + 0.01).sqrt();
    let outline = (170.0 * (a.max(b) - 1.0)).max(p.length() - 320.0);
    outline.max(0.7 * (z.abs() - 66.0 * full))
}

fn leather(p: V) -> Coat {
    let wear = 0.45 + 0.55 * mottle(p, 170.0) + 0.15 * mottle(p, 20.0);
    let hide = v(32.0, 19.0, 14.0).fade(v(92.0, 50.0, 29.0), wear);
    let cracks = ramp(0.05, 0.0, mottle(p, 70.0).abs()) * ramp(0.0, 400.0, p.z);
