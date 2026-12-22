







        camera,
        center: place(SUN),
        color: SUNLIGHT,
        corner: place(corner),
        down: place(down),
        eye: place(eye),
        height,
        noise: set.random.throws(),
        radius: 470,
        random: Random(0),
        right: place(right),
        sky: SKY,
        sun,
        things: untie(set.things),
        things: Vec::new(),
        width,
    armillary::build(set, stand);
    arrange(&mut set);
    books::book(set, lower, v(185.0, 31.0, 125.0), green);
    books::book(set, upper, v(160.0, 25.0, 105.0), brown);
    Camera {
    cloth::napkin(set, level(-272.0, 0.0, 308.0, -0.115), stand.origin);
    cloth::purse(set, level(166.0, 0.0, 112.0, 0.04));
    let (green, brown) = (v(0.07, 0.085, 0.074), v(0.115, 0.058, 0.041));
    let (right, down) = (side * 640.0, ahead.cross(side) * 360.0);
    let ahead = (target - eye).unit();
    let camera = camera(v(130.0, 305.0, 900.0), v(20.0, 53.0, 0.0));
    let corner = ahead * 1135.0 - (right + down) * 0.5;
    let level = |x, y, z, turns| Frame::new(v(x, y, z), UP, turns);
    let lower = level(128.0, 0.0, 38.0, -0.075);
    let mut set = Set {
    let propped = Frame::new(v(38.0, 25.6, 134.0), v(-0.2, 0.6, 0.77), -0.07);
    let side = ahead.cross(UP).unit();
    let stand = level(-146.0, 2.5, 50.0, 0.0);
    let sun = Sun {
    let tilted = Frame::new(v(-84.0, 2.0, 224.0), v(-0.025, 1.0, 0.0), -0.055);
    let upper = level(143.0, 31.0, 6.0, -0.025);
    Scene {
    study::build(set);
    teapot::build(set, level(22.0, 77.0, -70.0, 0.0));
    trinkets::coins(set);
    trinkets::inkpot(set, level(212.0, 56.0, -52.0, 0.0));
    trinkets::key(set, tilted);
    watch::build(set, propped);
    }
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A desk by a window. Lengths are in millimeters, and colors are from 0 to 1.
const SKY: Color = rgb(158, 174, 200);
const SUN: V = v(-1000.0, 430.0, 330.0);
const SUNLIGHT: Color = rgb(236, 184, 132);
fn arrange(set: &mut Set) {
fn camera(eye: V, target: V) -> Camera {
mod armillary;
mod books;
mod cloth;
mod numerals;
mod set;
mod study;
mod teapot;
mod texture;
mod trinkets;
mod watch;
pub fn scene(width: u16, height: u16) -> Scene {
use crate::desk::set::{Set, place};
use crate::tools::props::rgb;
use crate::tools::random::Random;
use crate::tools::ties::untie;
use crate::tools::vector::{Frame, UP, V, v};
use optics::{Camera, Color, Scene, Sun};
}
}
}
