


        // Out of sight, these cut the sunlight to a shaft.
        // The wall around the door, the landing, and what lies beyond.
        brass.ball(at(3300, 480, 2300), 480),
        camera,
        center: at(-30000, 15000, 7000),
        chalk.block(2900..4900, 4690..4800, -100..1000),
        clay.block(-9000..9000, 0..14000, -9000..-8000),
        color: rgb(255, 150, 56),
        corner: at(-3900, 7000, -21500),
        down: at(0, -9900, 0),
        eye: at(-3500, 1400, 19000),
        height,
        let (x, y) = (540 * step - 5740, 300 * step);
        noise: Random(0).throws(),
        pearl.ball(at(5900, 1150, 1500), 1150),
        plaster.block(-20000..-19500, 0..10400, -300..14000),
        plaster.block(-20000..-19500, 15050..30000, -300..14000),
        plaster.block(-20000..3200, 0..14000, -300..0),
        plaster.block(3100..4500, 0..4790, -300..0),
        plaster.block(3100..4500, 7300..14000, -300..0),
        plaster.block(4400..20000, 0..14000, -300..0),
        radius: 220,
        right: at(17120, 0, 4100),
        sky: rgb(1, 5, 12),
        slate.block(-20000..20000, -800..0, -600..2900),
        sun,
        things,
        things.push(chalk.block(x..x + 440, y - 110..y, -100..1000));
        water.block(-32000..32000, -900..-140, -32000..32000),
        width,
    ];
    for step in 1..16 {
    let (chalk, slate) = (paint(120, 140, 175), paint(50, 54, 60));
    let (plaster, clay) = (paint(150, 80, 52), paint(220, 24, 10));
    let brass = paint(250, 205, 130).gloss(255);
    let camera = Camera {
    let mut things = vec![
    let pearl = paint(130, 125, 140).gloss(135).glow(2, 1, 1);
    let sun = Sun {
    let water = paint(80, 100, 115).gloss(255);
    Scene {
    }
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A staircase in a shaft of evening sun.
pub fn scene(width: u16, height: u16) -> Scene {
use crate::tools::props::{at, paint, rgb};
use crate::tools::random::Random;
use optics::{Camera, Scene, Sun};
}
