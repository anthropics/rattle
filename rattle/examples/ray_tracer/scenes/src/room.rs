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

use crate::room::set::{Set, place};
use crate::tools::props::{at, rgb};
use crate::tools::random::Random;
use crate::tools::ties::untie;
use crate::tools::vector::{point, v};
use optics::{Camera, Scene, Sun};

pub fn scene(width: u16, height: u16) -> Scene {
    let mut set = Set {
        things: Vec::new(),
        random: Random(77),
    };
    walls::build(&mut set);
    floor::parquet(&mut set);
