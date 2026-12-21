// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walls and the windows.

use crate::room::set::{BRASS, Coat, Set, lit, matte, pad, shiny};
use crate::room::texture::{mottle, noise, speck};
use crate::tools::curves::{ramp, steps, wrap};
use crate::tools::vector::{V, v};
use std::f64::consts::TAU;

const PLASTER: V = v(200.0, 195.0, 182.0);
const ENAMEL: Coat = shiny(v(188.0, 185.0, 174.0), 0.04);

pub fn build(set: &mut Set) {
    // Out of sight, a faint glow stands in for the bounces after the fourth.
    let unseen = lit(PLASTER, v(3.0, 3.0, 3.0));
    set.block(v(-250.0, 3100.0, -200.0), v(5600.0, 100.0, 6400.0), unseen);
    set.block(v(5000.0, 0.0, -200.0), v(100.0, 3100.0, 6400.0), unseen);
    set.block(v(-250.0, 0.0, 6000.0), v(5600.0, 3100.0, 100.0), unseen);
    let brick = matte(v(110.0, 80.0, 62.0));
    set.block(v(-250.0, 0.0, -200.0), v(5600.0, 3100.0, 180.0), brick);
    let dark = matte(v(16.0, 11.0, 8.0));
    set.block(v(-250.0, -100.0, -200.0), v(5600.0, 96.0, 6400.0), dark);
    let lintel = v(200.0, 200.0, 6000.0);
    set.block(v(-200.0, 2900.0, 0.0), lintel, matte(PLASTER));
    for (z, length) in [(-20.0, 640.0), (1920.0, 620.0), (3840.0, 2160.0)] {
        let plaster = |p: V| matte(PLASTER * (0.95 + 0.06 * mottle(p, 260.0)));
        let size = v(200.0, 2900.0, length);
        set.tiled(v(-200.0, 0.0, z), size, v(200.0, 14.0, 14.0), plaster);
        for (jut, height) in [(30.0, 18.0), (20.0, 130.0), (14.0, 150.0), (7.0, 168.0)] {
            set.block(v(0.0, 1.0, z), v(jut, height, length), ENAMEL);
        }
    }
    window(set, 620.0);
    window(set, 2540.0);
    curtain(set, 1900.0);
}

fn window(set: &mut Set, z: f64) {
    // The casing.
    for (jut, from, width) in [
        (14.0, 0.0, 90.0),
        (22.0, 4.0, 12.0),
        (24.0, 62.0, 30.0),
        (33.0, 76.0, 20.0),
    ] {
        set.block(v(0.0, 0.0, z - from - width), v(jut, 2950.0, width), ENAMEL);
        let beyond = v(0.0, 0.0, z + 1300.0 + from);
        set.block(beyond, v(jut, 2950.0, width), ENAMEL);
    }

    // The frames and the bars.
    for (depth, flare) in [(22.0, 0.0), (15.0, 4.0), (7.0, 8.0)] {
        for (middle, reach) in [
            (20.0, 55.0),
            (340.0, 4.0),
            (650.0, 42.0),
            (960.0, 4.0),
            (1280.0, 55.0),
        ] {
            let half: f64 = reach + flare;
            let low = v(-150.0 - depth, 0.0, z + middle - half);
            set.block(low, v(2.0 * depth, 2900.0, 2.0 * half), ENAMEL);
        }
        for (middle, reach) in [
            (110.0, 110.0),
            (730.0, 4.0),
            (1240.0, 4.0),
            (1750.0, 4.0),
            (2300.0, 45.0),
        ] {
            let half: f64 = reach + flare;
            let low = v(-151.0 - depth, middle - half, z);
            set.block(low, v(2.0 * depth, 2.0 * half, 1300.0), ENAMEL);
        }
    }

    // The sill and the bolt.
    let oak = matte(v(90.0, 62.0, 40.0));
    set.block(v(-200.0, 0.0, z), v(110.0, 28.0, 1300.0), oak);
    let bolt = |x: f64, y: f64| v(x, y, z + 650.0);
    set.rod(bolt(-120.0, 30.0), bolt(-120.0, 2300.0), 6.0, BRASS);
    set.rod(bolt(-118.0, 1000.0), bolt(-118.0, 1120.0), 14.0, BRASS);
