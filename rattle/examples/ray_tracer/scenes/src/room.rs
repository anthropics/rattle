




        camera,
        center: at(-26000, 12500, 11000),
        color: rgb(255, 200, 138),
        corner: point(v(-11200.0, 4700.0, -20000.0).turn(0.44)),
        down: at(0, -12600, 0),
        eye: place(v(3350.0, 1080.0, 4650.0)),
        height,
        noise: set.random.throws(),
        radius: 200,
        random: Random(77),
        right: point(v(22400.0, 0.0, 0.0).turn(0.44)),
        sky: rgb(112, 124, 142),
        sun,
        things: untie(set.things),
        things: Vec::new(),
        width,
    armchair::build(&mut set);
    books::build(&mut set);
    floor::parquet(&mut set);
    floor::rug(&mut set);
    furniture::build(&mut set);
    let camera = Camera {
    let mut set = Set {
    let sun = Sun {
    plants::build(&mut set);
    Scene {
    walls::bricks(&mut set);
    walls::build(&mut set);
    }
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A reading corner in the afternoon. Lengths are in millimeters, and colors are from 0 to 255.
mod armchair;
mod books;
mod floor;
mod furniture;
mod plants;
mod set;
mod texture;
mod walls;
pub fn scene(width: u16, height: u16) -> Scene {
use crate::room::set::{Set, place};
use crate::tools::props::{at, rgb};
use crate::tools::random::Random;
use crate::tools::ties::untie;
use crate::tools::vector::{point, v};
use optics::{Camera, Scene, Sun};
}
