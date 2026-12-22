















                385.0 - radius * angle.cos(),
                545.0 - 0.04 * z + radius * angle.sin() - drop,
                z,
            (16.0, 4.0),
            (24.0, 25.0),
            (24.0, 76.0),
            (34.0, 68.0),
            (36.0, 55.0),
            (36.0, 92.0),
            );
            0.0
            let (angle, drop) = ((s / 110.0).clamp(0.0, PI), (s - 345.6).max(-s).max(0.0));
            let (shade, stray) = (set.pick(0.75, 1.25), set.stray(0.9));
            let p = v(
            let phase = w / 15.0 + s / 170.0 + 2.6 * noise(v(w / 80.0, s / 330.0, 4.0));
            let radius = 109.0 + (7.0 + drop / 22.0) * (1.0 + phase.sin());
            let wool = matte(yarn(1.3 * w).mix(yarn(s), 0.5) * shade);
            let z = -70.0 + w * (0.95 - drop / 2600.0) + 7.0 * phase.cos() + 0.06 * s;
            set.ball(SEAT + p.turn(FACING) + stray, 2.0, wool);
            set.pick(45.0, 70.0)
        (-360.0, -330.0),
        (-360.0, 330.0),
        (360.0, -330.0),
        (360.0, 330.0),
        * ramp(370.0, 310.0, p.x.abs())
        1.0
        1.1 - tufts(p) / 42.0
        30.0,
        ];
        _ => v(112.0, 120.0, 106.0),
        for s in steps(-110.0, hem + tassel, 2.0) {
        let foot = SEAT + v(x, 0.0, z).turn(FACING);
        let hem = 560.0 + 0.28 * w;
        let outline = [
        let tassel = if wrap(w, 12.0) < 3.0 {
        let z = if x.abs() < 292.0 { 388.0 } else { 398.0 };
        off if off < 38.0 => v(44.0, 58.0, 56.0),
        off if off < 4.0 => v(190.0, 176.0, 146.0),
        p.x,
        p.y + p.x * p.x / 3600.0,
        p.z + 0.2 * (p.y - 450.0) - p.x * p.x / 2400.0,
        pad(q - v(360.0, 320.0, 0.0), v(72.0, 230.0, 900.0), 20.0),
        roll,
        set.ball(SEAT + v(x, 122.0, z).turn(FACING), 7.0, BRASS);
        set.lathe(foot, &outline, 5.0, |_| shiny(WALNUT * 0.5, 0.3));
        zigzag(p.x + 0.75 * p.y, 160.0),
        zigzag(p.x - 0.75 * p.y, 160.0),
        }
        } else {
        };
    ((20.0 * dimple + 19.0 * crease) * below + pleat * (1.0 - below))
    (-fillet(-outline, -height, 30.0) - wrinkles).min(hypot(outline + 3.0, height + 5.0) - 6.0)
    (-fillet(-outline, 400.0 - q.z.abs(), 34.0)).min(piping)
    );
    );
    );
    // The studs and the feet.
    ] {
    blanket(set);
    for (x, z) in [
    for w in steps(0.0, 400.0, 1.1) {
    for x in steps(-418.0, 420.0, 19.0) {
    let (a, b) = (
    let (x, y) = (0.98 * p.x + 0.17 * p.y, 0.9 * p.y - 0.16 * p.x - 0.4 * p.z);
    let a = x.abs() / (178.0 + y * y / 1800.0);
    let b = y.abs() / (165.0 + x * x / 1500.0);
    let base = pad(p - UP * 200.0, v(330.0, 110.0, 390.0), 24.0);
    let below = ramp(890.0, 850.0, p.y);
    let color = hide.fade(v(140.0, 100.0, 66.0), 0.25 * cracks) * grime;
    let cracks = ramp(0.05, 0.0, mottle(p, 70.0).abs()) * ramp(0.0, 400.0, p.z);
    let crease = 1.0 - (a * (160.0 - a) * b * (160.0 - b) + 4e5).sqrt().sqrt() / 80.0;
    let dimple = ramp(58.0, -25.0, hypot(a, b).max(13.0));
    let dye = v(140.0, 128.0, 108.0).fade(v(30.0, 34.0, 40.0), 0.8 * stripe);
    let full = ((1.0 - a * a).max(0.0) * (1.0 - b * b).max(0.0) + 0.01).sqrt();
    let grime = if back(p) < 5.0 {
    let height = q.y.abs() - 56.0 - puff + 4.0 * noise(p * 0.008);
    let hide = v(32.0, 19.0, 14.0).fade(v(92.0, 50.0, 29.0), wear);
    let new = arms(p).min(back(p)).min(cushion(p)).min(base);
    let nook = SEAT + v(-110.0, 605.0, -50.0).turn(FACING);
    let outline = (170.0 * (a.max(b) - 1.0)).max(p.length() - 320.0);
    let outline = fillet(
    let outline = pad(q, v(284.0, 900.0, 335.0), 50.0);
    let piping = hypot(outline + 14.0, q.z - 398.0) - 6.5;
    let pleat = 7.0 * ramp(14.0, -6.0, zigzag(p.x, 160.0));
    let puff = 26.0 * ramp(330.0, 60.0, q.x.abs()) * ramp(400.0, 180.0, q.z.abs());
    let q = p - v(0.0, 378.0, 95.0);
    let q = v(
    let q = v(p.x.abs(), p.y, p.z);
    let roll = hypot(q.x - 385.0, q.y - 545.0 + 0.04 * q.z) - 102.0;
    let stripe = ramp(4.0, 2.0, zigzag(0.98 * p.x + 0.17 * p.y, 24.0));
    let wear = 0.45 + 0.55 * mottle(p, 170.0) + 0.15 * mottle(p, 20.0);
    let wrinkles = 3.0 * noise(v(p.x / 24.0 + p.y / 60.0, p.y / 120.0, p.z / 130.0)).abs();
    let z = 0.91 * p.z + 0.4 * p.y + 7.0 * noise(v(x / 38.0, y / 80.0, 0.0));
    match zigzag(at, 130.0) {
    matte(dye * (1.0 + 0.2 * noise(p * 0.4)))
    new + 3.4 * noise(p * 0.011) + noise(v(p.x / 50.0, p.y / 40.0, p.z / 14.0))
    outline.max(0.7 * (z.abs() - 66.0 * full))
    pad(q - v(0.0, 570.0, -310.0), v(410.0, 400.0, 110.0), 95.0) + tufts(p)
    set.mold(nook, FACING + 0.45, 1.8, pillow, ticking);
    set.mold(SEAT, FACING, 2.2, body, leather);
    shiny(color, 0.48)
    }
    }
    }
    }
    } else {
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A leather armchair. The function for each part says how far a point is from it.
/// How far the buttons pull the back in.
/// It goes up from the seat, over the arm and down.
const FACING: f64 = -0.05;
const SEAT: V = v(1480.0, 0.0, 960.0);
fn arms(p: V) -> f64 {
fn back(p: V) -> f64 {
fn blanket(set: &mut Set) {
fn body(p: V) -> f64 {
fn cushion(p: V) -> f64 {
fn leather(p: V) -> Coat {
fn pillow(p: V) -> f64 {
fn ticking(p: V) -> Coat {
fn tufts(p: V) -> f64 {
fn yarn(at: f64) -> V {
pub fn build(set: &mut Set) {
use crate::room::books::WALNUT;
use crate::room::set::{BRASS, Coat, Set, fillet, matte, pad, shiny};
use crate::room::texture::{mottle, noise};
use crate::tools::curves::{hypot, ramp, steps, wrap, zigzag};
use crate::tools::vector::{UP, V, v};
use std::f64::consts::PI;
}
}
}
}
}
}
}
}
}
}
}
