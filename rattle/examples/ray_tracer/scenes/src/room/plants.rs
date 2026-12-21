// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A weeping fig, a trailing vine and the trees outside.

use crate::room::set::{Coat, Set, heading, lit, matte, shiny};
use crate::room::texture::mottle;
use crate::tools::curves::{hypot, ramp, steps};
use crate::tools::random::Random;
use crate::tools::vector::{UP, V, v};
use std::f64::consts::TAU;

const BARK: Coat = matte(v(54.0, 44.0, 32.0));

pub fn build(set: &mut Set) {
    set.random = Random(127);
    fig(set, v(400.0, 0.0, 400.0));
    vine(set, v(2080.0, 2080.0, 300.0));
    trees(set);
}

fn fig(set: &mut Set, foot: V) {
    let pot = [
        (150.0, 28.0),
        (138.0, 5.0),
        (118.0, 8.0),
        (168.0, 290.0),
        (180.0, 294.0),
        (184.0, 340.0),
        (168.0, 340.0),
        (160.0, 305.0),
        (0.0, 310.0),
    ];
    set.lathe(foot, &pot, 6.0, |p| {
        let clay = v(76.0, 34.0, 20.0).fade(
            v(100.0, 82.0, 66.0),
            0.15 + 0.5 * mottle(v(p.x, 2.5 * p.y, p.z), 130.0),
        );
        matte(if p.y > 300.0 && hypot(p.x, p.z) < 160.0 {
            v(28.0, 22.0, 17.0)
        } else {
            clay
        })
    });
    branch(set, foot + UP * 300.0, v(0.0, 1.0, 0.06), 0);
    branch(set, foot + v(20.0, 200.0, 20.0), v(0.1, 1.0, 0.1), 0);
}

fn vine(set: &mut Set, crown: V) {
    let pot = &[(0.0, -96.0), (45.0, -96.0), (60.0, 0.0)];
    set.lathe(crown, pot, 4.0, |_| matte(v(170.0, 160.0, 140.0)));
    for _ in 0..11 {
        let (mut p, mut way) = (crown, v(set.pick(-1.2, 1.2), 0.9, 0.5));
        for _ in 0..set.pick(5.0, 22.0) as i32 {
            way = heading(way + v(0.0, -0.5, 0.0) + set.stray(0.25));
            set.rod(p, p + way * 38.0, 1.6, matte(v(70.0, 88.0, 36.0)));
            p = p + way * 38.0;
            let out = v(0.0, -0.3, 0.5) + set.stray(1.0);
