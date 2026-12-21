// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last train reaches an island town at sunset. Its steam is made of pearls.

use crate::tools::props::{Material, around, at, paint, polar, rgb};
use crate::tools::random::Random;
use crate::tools::ties::untie;
use optics::{Camera, Scene, Sun, Thing};

const PEARL: Material = paint(245, 228, 220).gloss(135).glow(3, 2, 1);
const SOOT: Material = paint(14, 16, 22);
const LAMP: Material = SOOT.glow(100, 26, 4);

pub fn scene(width: u16, height: u16) -> Scene {
    let sea = paint(80, 110, 130).gloss(255).pillar(0, -900..0, 0, 32000);
    // Out of sight, a ridge shades the water and the moon gives each pearl its glint.
    let ridge = SOOT.block(-16000..-15000, 0..2300, 4000..32000);
    let moon = SOOT.glow(110, 90, 76).ball(at(0, 4600, 18200), 900);
    let mut things = vec![sea, ridge, moon];
    // The dusk is painted on a wall.
    for band in 0..200 {
        let fade = |start: f64, rate: f64| (start * rate.powi(band as i32)) as u8;
        let dusk = paint(fade(140.0, 0.964), fade(88.0, 0.983), fade(110.0, 0.993));
        things.push(dusk.block(-32000..32000, around(80 * band, 40), -13000..-12000));
    }
    island(&mut things, Random(2000));
    railway(&mut things, Random(227));
    let sun = Sun {
        center: at(-30000, 3400, 5000),
        radius: 1000,
        color: rgb(255, 116, 40),
    };
    let camera = Camera {
        eye: at(5600, 560, 23000),
        corner: at(-13900, 6000, -15900),
        right: at(15130, 0, -5200),
        down: at(0, -9000, 0),
    };
    Scene {
        things: untie(things),
        sun,
        sky: rgb(1, 4, 9),
        camera,
        width,
        height,
        noise: Random(0).throws(),
    }
}

fn island(things: &mut Vec<Thing>, mut random: Random) {
    let walls = [
        paint(205, 195, 190),
        paint(205, 145, 105),
        paint(190, 90, 72),
    ];
    let (rock, tile, leaf) = (paint(120, 95, 80), paint(120, 46, 30), paint(16, 30, 22));
    let gold = paint(250, 140, 60).gloss(180).glow(1, 0, 0);
    // A temple crowns the hill,
    things.push(LAMP.pillar(1500, 3000..5100, 0, 400));
    things.push(PEARL.glow(1, 0, 0).ball(at(1500, 5500, 0), 780));
    things.extend((1..6).map(|i| gold.ball(at(1500, 6850 - 20 * i * i, 0), 20 * i)));
    for degrees in (0..360).step_by(15) {
        let (x, z) = polar(740.0, (degrees as f64).to_radians());
        things.push(rock.pillar(1500 + x, 0..5050, z, 36));
        things.push(rock.pillar(1500 + x, 5000..5090, z, 85));
        things.push(gold.ball(at(1500 + x, 5175, z), 90));
    }
    // and trees, towers and houses fan out down its near side, like a sunflower's seeds.
    for lot in 10..240 {
