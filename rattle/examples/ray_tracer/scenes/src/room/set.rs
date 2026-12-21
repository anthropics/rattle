// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds any shape from balls and blocks.

use crate::room::texture::speck;
use crate::tools::curves::{hypot, steps};
use crate::tools::random::Random;
use crate::tools::vector::{V, bytes, octant, point, v};
use optics::{Point, Shape, Thing};
use std::f64::consts::TAU;

const UNITS_PER_MM: f64 = 5.0;

pub fn place(p: V) -> Point {
    point((p - v(0.0, 0.0, 1000.0)) * UNITS_PER_MM)
}

#[derive(Clone, Copy)]
pub struct Coat {
    color: V,
    gloss: f64,
    glow: V,
}

pub const fn shiny(color: V, gloss: f64) -> Coat {
    Coat {
        color,
        gloss,
        glow: v(0.0, 0.0, 0.0),
    }
}

pub const fn matte(color: V) -> Coat {
    shiny(color, 0.0)
}

pub const fn lit(color: V, glow: V) -> Coat {
    Coat {
        color,
        gloss: 0.0,
        glow,
    }
}

pub const BRASS: Coat = shiny(v(150.0, 112.0, 64.0), 0.88);

/// The things so far.
pub struct Set {
    pub things: Vec<Thing>,
    pub random: Random,
}

impl Set {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
        self.random.pick(from, to)
    }

    pub fn stray(&mut self, reach: f64) -> V {
        v(
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
        ) * reach
    }

    fn add(&mut self, shape: Shape, coat: Coat) {
        let dither = v(1.0, 1.0, 1.0) * speck(self.things.len() as f64, 5.0);
        let (gloss, glow) = ((255.0 * coat.gloss) as u8, bytes(coat.glow + dither));
        self.things.push(Thing {
            shape,
            color: bytes(coat.color + dither),
            gloss,
            glow,
        });
    }

    pub fn ball(&mut self, center: V, radius: f64, coat: Coat) {
        let (center, radius) = (place(center), (radius * UNITS_PER_MM) as i16);
        self.add(Shape::Ball { center, radius }, coat);
    }

    pub fn block(&mut self, low: V, size: V, coat: Coat) {
        let (low, high) = (place(low), place(low + size));
        self.add(Shape::Block { low, high }, coat);
    }

    /// A block cut into cells, each with its own coat.
    pub fn tiled(&mut self, low: V, size: V, cell: V, coat: impl Fn(V) -> Coat) {
        for x in steps(0.0, size.x, cell.x) {
            for y in steps(0.0, size.y, cell.y) {
                for z in steps(0.0, size.z, cell.z) {
                    let part = v(
                        cell.x.min(size.x - x),
                        cell.y.min(size.y - y),
                        cell.z.min(size.z - z),
                    );
                    self.block(low + v(x, y, z), part, coat(low + v(x, y, z)));
