// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A desk by a window. Lengths are in millimeters, and colors are from 0 to 1.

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

use crate::desk::set::{Set, place};
use crate::tools::props::rgb;
use crate::tools::random::Random;
use crate::tools::ties::untie;
use crate::tools::vector::{Frame, UP, V, v};
use optics::{Camera, Color, Scene, Sun};

const SUN: V = v(-1000.0, 430.0, 330.0);
const SUNLIGHT: Color = rgb(236, 184, 132);
const SKY: Color = rgb(158, 174, 200);

pub fn scene(width: u16, height: u16) -> Scene {
    let mut set = Set {
        things: Vec::new(),
        random: Random(0),
    };
    arrange(&mut set);

    let camera = camera(v(130.0, 305.0, 900.0), v(20.0, 53.0, 0.0));
    let sun = Sun {
        center: place(SUN),
        radius: 470,
        color: SUNLIGHT,
    };
    Scene {
        things: untie(set.things),
