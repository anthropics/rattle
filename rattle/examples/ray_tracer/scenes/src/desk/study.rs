// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table, the wall behind it, and the room that only the metal sees.

use crate::desk::SUN;
use crate::desk::set::{Set, paint};
use crate::desk::texture::{cloud, noise};
use crate::tools::curves::{bump, ramp, wrap};
use crate::tools::random::{Random, hash};
use crate::tools::vector::{V, circle, v};

const PLASTER: V = v(0.072, 0.075, 0.076);

pub fn build(set: &mut Set) {
    table(set);
    plaster(set);
    walls(set);
    garden(set);
}

/// The height and color of old oak planks.
fn oak(x: f64, z: f64) -> (f64, V) {
    let plank = ((z + 230.0) / 172.0).floor();
    let (across, own) = (z + 144.0 - 172.0 * plank, 17.0 * plank);
    let knot = 1.0
        / (1.0
            + v((x - 60.0) / 42.0, 0.0, (z - 178.0) / 17.0)
                .length()
                .powi(2));
    let wave = 7.0 * noise(v(x / 170.0, own, z / 60.0)) + 0.7 * noise(v(x / 21.0, own, z / 9.0));
    let w = across + wave - knot * (z - 178.0);
    let depth = 38.0 + 0.045 * x + 9.0 * cloud(v(x / 260.0, own, z / 55.0), 4) + 16.0 * knot;
    let age = v(w + 50.0 * hash(plank as i64 + 5) - 25.0, depth, 0.0).length() / 3.3;
    let year = wrap(age + 0.9 * noise(v(age * 0.4, own, 0.0)), 1.0);
    let spring = ramp(0.0, 0.08, year) * ramp(0.6, 0.1, year);
    let pore = ramp(0.5, 0.95, noise(v(x / 4.5, own, w / 0.45)) + 0.65 * spring);
    let stain = cloud(v(x / 120.0, 3.0, z / 75.0), 6) + 0.7 * cloud(v(x / 130.0, own, w / 7.0), 5);
    let dry = ramp(0.15, 0.6, noise(v(x / 110.0, 7.0, z / 30.0)));
    let split = dry * bump(noise(v(x / 700.0, own, w / 24.0)), 0.045);
    let seam = ramp(
        82.5,
        85.6,
        across.abs() + 0.9 * cloud(v(x / 14.0, own, 0.0), 3),
    );
    let color = v(0.066, 0.046, 0.035).mix(v(0.19, 0.138, 0.103), ramp(-0.7, 0.8, stain));
    let figure = (1.0 - 0.24 * spring) * (1.0 - 0.5 * pore) * (1.0 - 0.55 * knot.powi(3));
    let height = -0.05 * pore - 0.06 * spring - 0.08 * split - 2.5 * seam * seam;
    let dirt = 0.8 * split.max(seam);
    (height, color * (figure * (1.0 - dirt)))
}

fn table(set: &mut Set) {
    // Scratches, on a grid of half millimeters.
    let mut wear = vec![0.0f64; 1640 * 1080];
    let cell = |x: f64, z: f64| (2.0 * z) as usize % 1080 * 1640 + (2.0 * x) as usize % 1640;
    for _ in 0..2600 {
        let (mut p, way) = (
            v(set.pick(0.0, 820.0), 0.0, set.pick(0.0, 540.0)),
            set.pick(0.0, 1.0),
        );
        let length = 4.0 + 200.0 * set.pick(0.0, 1.0).powi(5);
        let (bend, strength) = (set.pick(-2e-4, 2e-4), set.pick(-0.8, 0.9));
        for i in 0..length as i32 {
            p = p + circle(way + bend * i as f64) * 0.4;
            wear[cell(p.x, p.z)] = strength * set.pick(0.3, 1.0);
        }
    }
    set.skin(0.46, 0.85, |a, b| {
        let (x, z) = (720.0 * a - 360.0, 270.0 - 500.0 * b);
        let (y, color) = oak(x, z);
        let polish = (0.36 + 0.2 * noise(v(x / 40.0, 0.0, z / 15.0)) + 2.0 * y).max(0.0);
        let wood = paint(color * (1.0 + wear[cell(x + 361.0, z + 231.0)])).gloss(polish);
        (v(x, y, z), wood)
    });

    // Out of the frame, bigger pieces will do.
    for i in 0..60 * 350 {
        let (x, z) = (
            20.0 * (i % 60) as f64 - 620.0,
            2.0 * (i / 60) as f64 - 230.0,
        );
        if x < -360.0 || x >= 360.0 || z >= 270.0 {
