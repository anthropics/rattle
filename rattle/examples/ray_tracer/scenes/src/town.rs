





                    LAMP
                    SOOT
                14
                let pane = if y < random.among(-4000..5000) {
                random.among(0..5)
                things.push(pane.block(around(x + side, 24), around(y, 48), around(z, reach + 4)));
                things.push(pane.block(around(x, reach + 4), around(y, 47), around(z + side, 24)));
                } else {
                };
            130
            continue;
            for side in [-reach / 2, reach / 2] {
            let jut = if y == 768 || y == 1224 {
            let reach = 400 - (330.0 * 330.0 - rise * rise).sqrt() as i16;
            let rise = (y - 790).clamp(0, 330) as f64;
            let span = around(z, (reach + jut).min(400));
            let stone = paint(210 + 3 * jut as u8, 125 + 5 * jut as u8, 85 + 5 * jut as u8);
            random.among(160..270)
            things.extend((1..20).map(|i| leaf.ball(at(x, ground + 1150 - 3 * i * i, z), 7 * i)));
            things.push(stone.block(around(0, 110 + jut), y..y + 24, span));
            }
            } else {
            };
        camera,
        center: at(-30000, 3400, 5000),
        color: rgb(255, 116, 40),
        corner: at(-13900, 6000, -15900),
        down: at(0, -9000, 0),
        eye: at(5600, 560, 23000),
        for y in (0..1240).step_by(24) {
        for y in (ground + 110..top).step_by(230) {
        height,
        if kind < 3 {
        let (radius, angle) = (305.0 * (lot as f64).sqrt(), 2.4 * lot as f64 % 3.883 - 0.7);
        let (x, ground) = (1500 + x, (hill as i16 - random.among(0..300)).max(50));
        let (x, y) = polar(age * random.among(200..560) as f64, 2.4 * puff as f64);
        let (x, z) = polar(740.0, (degrees as f64).to_radians());
        let (x, z) = polar(radius, angle);
        let age = 0.992f64.powi(puff);
        let center = at(x, y + lift as i16, 10800 + (6000.0 * age) as i16);
        let dusk = paint(fade(140.0, 0.964), fade(88.0, 0.983), fade(110.0, 0.993));
        let fade = |start: f64, rate: f64| (start * rate.powi(band as i32)) as u8;
        let hill = 4900.0 - 1.05 * radius + 250.0 * (radius / 330.0 + 2.0 * angle).sin();
        let kind = random.among(0..20);
        let lift = 2610.0 + 315.0 * age.ln() + 130.0 * age * (7.0 * age.ln()).sin();
        let reach = if kind == 3 {
        let top = ground + 230 * if kind == 3 { 6 } else { random.among(2..4) };
        noise: Random(0).throws(),
        paint(190, 90, 72),
        paint(205, 145, 105),
        paint(205, 195, 190),
        radius: 1000,
        right: at(15130, 0, -5200),
        sky: rgb(1, 4, 9),
        sun,
        things.extend((-2..3).map(|i| LAMP.block(-88..88, 1390..1460, around(z + 105 * i, 30))));
        things.extend((1..7).map(|i| tile.pillar(x, top..top + 165 - 24 * i, z, reach * i / 5)));
        things.push(dusk.block(-32000..32000, around(80 * band, 40), -13000..-12000));
        things.push(gold.ball(at(1500 + x, 5175, z), 90));
        things.push(LAMP.block(-25..25, 1390..1460, around(z, 293)));
        things.push(paint(130, 20, 16).block(-85..85, 1305..1490, around(z, 290)));
        things.push(PEARL.ball(center, 8 + (2400.0 * age) as i16 / random.among(10..80)));
        things.push(rock.pillar(1500 + x, 0..5050, z, 36));
        things.push(rock.pillar(1500 + x, 5000..5090, z, 85));
        things.push(rock.pillar(x, 0..ground, z, 330));
        things.push(SOOT.block(-60..60, 1505..1535, around(z, 290)));
        things.push(SOOT.block(-95..95, 1490..1505, around(z, 305)));
        things.push(walls[reach as usize % 3].pillar(x, ground..top, z, reach));
        things: untie(things),
        width,
        }
        }
        }
        } else {
        };
    // A temple crowns the hill,
    // and trees, towers and houses fan out down its near side, like a sunflower's seeds.
    // Each pier widens, course by course, until it meets the next.
    // Out of sight, a ridge shades the water and the moon gives each pearl its glint.
    // The dusk is painted on a wall.
    // The steam swells as it ages.
    // The track, the funnel, the boiler, the wheels and the cars.
    ];
    for band in 0..200 {
    for degrees in (0..360).step_by(15) {
    for lot in 10..240 {
    for puff in 0..420 {
    for z in (11900..15000).step_by(660) {
    for z in (3000..19000).step_by(800) {
    island(&mut things, Random(2000));
    let (rock, tile, leaf) = (paint(120, 95, 80), paint(120, 46, 30), paint(16, 30, 22));
    let camera = Camera {
    let gold = paint(250, 140, 60).gloss(180).glow(1, 0, 0);
    let moon = SOOT.glow(110, 90, 76).ball(at(0, 4600, 18200), 900);
    let mut things = vec![sea, ridge, moon];
    let ridge = SOOT.block(-16000..-15000, 0..2300, 4000..32000);
    let sea = paint(80, 110, 130).gloss(255).pillar(0, -900..0, 0, 32000);
    let sun = Sun {
    let walls = [
    railway(&mut things, Random(227));
    Scene {
    things.extend((0..20).map(|i| SOOT.ball(at(0, 1365, 11000 + 30 * i), 75)));
    things.extend((0..24).map(|i| SOOT.ball(at(45, 1290, 11000 + 165 * i), 38)));
    things.extend((1..6).map(|i| gold.ball(at(1500, 6850 - 20 * i * i, 0), 20 * i)));
    things.push(LAMP.pillar(1500, 3000..5100, 0, 400));
    things.push(PEARL.glow(1, 0, 0).ball(at(1500, 5500, 0), 780));
    things.push(SOOT.block(-120..120, 1240..1260, 3000..19000));
    things.push(SOOT.pillar(0, 1400..1540, 11000, 20));
    }
    }
    }
    }
    }
    }
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The last train reaches an island town at sunset. Its steam is made of pearls.
const LAMP: Material = SOOT.glow(100, 26, 4);
const PEARL: Material = paint(245, 228, 220).gloss(135).glow(3, 2, 1);
const SOOT: Material = paint(14, 16, 22);
fn island(things: &mut Vec<Thing>, mut random: Random) {
fn railway(things: &mut Vec<Thing>, mut random: Random) {
pub fn scene(width: u16, height: u16) -> Scene {
use crate::tools::props::{Material, around, at, paint, polar, rgb};
use crate::tools::random::Random;
use crate::tools::ties::untie;
use optics::{Camera, Scene, Sun, Thing};
}
}
}
