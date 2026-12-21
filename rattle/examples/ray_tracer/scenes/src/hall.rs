// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A flooded undercroft in the evening sun. Lengths are in meters, and colors are from 0 to 1.

mod building;
mod grains;
mod plants;
mod stone;
mod texture;

use crate::hall::building::{LENGTH, WIDTH};
use crate::hall::grains::{View, block, color};
use crate::tools::random::Random;
use crate::tools::ties::untie;
use crate::tools::vector::{point, v};
use optics::{Scene, Sun, Thing};

pub fn scene(width: u16, height: u16) -> Scene {
    let (eye, ahead) = (v(5.45, 1.0, 2.7), v(-0.22, 0.0, 1.0).unit());
    let view = View {
        eye,
        ahead,
        half: 0.64,
        top: 0.38,
    };
    let masons: Vec<_> = (0..32)
        .map(|i| std::thread::spawn(move || slice(view, i)))
        .collect();
    let mut things = cover();
    plants::plant(&mut things, view);
    for mason in masons {
        things.append(&mut mason.join().unwrap());
    }

    let center = point(v(-1.0, 0.29, -0.57) * 25000.0);
    let sun = Sun {
        center,
        radius: 170,
        color: color(v(1.0, 0.72, 0.4)),
