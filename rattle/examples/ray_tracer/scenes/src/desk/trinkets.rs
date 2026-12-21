








                ..key
                2.3 * i as f64,
                origin: key.at(circle(turns) * 8.5),
                x + set.pick(-1.3, 1.3),
                z + set.pick(-1.3, 1.3),
            );
            1.7,
            2.4 + bump(t - 0.13, 0.1),
            6.5,
            coin(set, Frame::new(place, UP, turns), metal);
            Frame {
            key.at(v(5.0 + 72.0 * t, 0.0, 0.0)),
            let p = key.at(v(66.0 + x, -0.14 * z, z));
            let place = v(
            let turns = set.pick(0.0, 1.0);
            set.inlay(p + UP, v(0.0, 1.0, 0.14).unit(), 1.1, steel.tarnished(p));
            steel,
            },
        (140.0, 184.0, 1, silver),
        (186.0, 196.0, 1, gold),
        (218.0, 160.0, 2, gold),
        (36.0, 107.0, 14, gold),
        (68.0, 117.5, 14, silver),
        (96.0, 150.0, 5, gold),
        (p, metal.tarnished(p))
        (pot.at(p), coat)
        ),
        );
        240,
        for i in 0..count {
        if !(x.abs() < 2.2 && z > 10.0 || x.abs() > 2.8 && (z - 7.0).abs() < 2.6) {
        let (outline, way) = (spline(&POT, b), circle(a));
        let (x, z) = (0.4 * (i % 36) as f64 - 7.0, 0.4 * (i / 36) as f64);
        let bare = ramp(0.5, 0.72, cloud(p * 0.8, 2)).max(ramp(6.0, 5.0, p.y + 3.0 * run));
        let coat = paint(glaze.mix(v(0.008, 0.011, 0.024), stain.sqrt())).gloss(0.25);
        let collar = Frame::new(key.at(v(x, 0.0, 0.0)), key.x, 0.0);
        let cross = ramp(-0.3, 0.3, circle(4.0 * a).x - 0.7 + 0.12 * r) * ramp(7.0, 6.4, r);
        let edge = circle(i as f64 / 84.0) * 12.6;
        let glaze = (v(0.27, 0.25, 0.2) * (1.0 + 0.35 * run)).mix(v(0.1, 0.068, 0.048), bare);
        let leaves = ramp(-0.7, 0.4, circle(22.0 * a + 0.4 * (r - 9.6).abs()).x);
        let p = coin.at(circle(a) * r + UP * (1.8 + 0.4 * relief));
        let p = way * (outline.x + thrown) + UP * outline.y;
        let r = 12.2 * b;
        let relief = cross.max(bump(r, 2.5)) + 0.7 * leaves * bump(r - 9.6, 1.7);
        let ridge = |t: f64| (coin.at(edge + UP * (0.6 + 1.1 * t)), 0.5);
        let run = cloud(v(p.x / 7.0, p.y / 25.0, p.z / 7.0), 4);
        let stain = ramp(0.27, 0.14, b + 0.2 * cloud(p * 0.2, 4));
        let thrown = 0.2 * noise(way * 0.5 + UP * (0.35 * outline.y)) + 0.5 * noise(way);
        set.ring(
        set.ring(collar, 2.5, 1.1, steel);
        set.tube(5, metal.tarnished(coin.at(edge)), ridge);
        steel,
        |t| (
        }
        }
    );
    // The bit, less its wards.
    // The watch leans on the first two.
    ];
    coin(set, leaning, gold);
    for (x, z, count, metal) in stacks {
    for i in 0..36 * 40 {
    for i in 0..84 {
    for turns in [0.22, 0.5, 0.78] {
    for x in [8.0, 21.0, 23.5, 56.0] {
    let (gold, silver) = (GOLD.gloss(0.93), SILVER.gloss(0.95));
    let girth = |t: f64| 2.9 - 1.7 * t + 1.2 * bump(t - 0.2, 0.45);
    let leaning = Frame::new(v(125.0, 2.1, 194.0), v(-0.14, 1.0, 0.09), 0.1);
    let pen = |height: f64| pot.at(v(0.4 * height - 12.5, height, 0.0));
    let stacks = [
    let steel = paint(v(0.55, 0.53, 0.5)).gloss(0.94);
    set.random = Random(3000);
    set.ring(coin.raised(1.65), 12.3, 0.65, metal);
    set.skin(0.2, 0.6, |a, b| {
    set.skin(0.3, 0.8, |a, b| {
    set.tube(
    set.tube(300, EBONY.gloss(0.88), |t| (pen(52.0 + 68.0 * t), girth(t)));
    set.tube(70, BRASS, |t| (pen(30.0 + 22.0 * t), 2.9));
    v(10.6, 36.5, 0.0),
    v(11.5, 32.5, 0.0),
    v(12.5, 40.0, 0.0),
    v(19.0, 29.5, 0.0),
    v(20.0, 0.0, 0.0),
    v(22.0, 27.0, 0.0),
    v(22.2, 14.0, 0.0),
    v(22.3, 23.0, 0.0),
    v(22.4, 1.5, 0.0),
    v(22.6, 5.0, 0.0),
    v(7.5, 38.0, 0.0),
    v(8.0, 28.0, 0.0),
    v(9.5, 42.0, 0.0),
    }
    }
    }
    }
    }
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Coins, a key and an inkpot.
/// It bears a cross in a wreath, and has a milled edge.
/// It is of speckled stoneware, and a pen stands in it.
/// The inkpot's outline, from inside its neck.
/// The origin is in the middle of its bow.
];
const POT: [V; 13] = [
fn coin(set: &mut Set, coin: Frame, metal: Paint) {
pub fn coins(set: &mut Set) {
pub fn inkpot(set: &mut Set, pot: Frame) {
pub fn key(set: &mut Set, key: Frame) {
use crate::desk::set::{BRASS, EBONY, GOLD, Paint, SILVER, Set, paint};
use crate::desk::texture::{cloud, noise};
use crate::tools::curves::{bump, ramp, spline};
use crate::tools::random::Random;
use crate::tools::vector::{Frame, UP, V, circle, v};
}
}
}
}
