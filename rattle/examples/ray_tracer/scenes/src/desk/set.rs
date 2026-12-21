// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Curved things, out of balls.

use crate::desk::texture::cloud;
use crate::tools::curves::{offset, ramp, wrap};
use crate::tools::props::rgb;
use crate::tools::random::{Random, hash};
use crate::tools::vector::{Frame, UP, V, circle, point, v};
use optics::{Point, Shape, Thing};

const UNITS_PER_MM: f64 = 24.0;

fn units(length: f64) -> i16 {
    (length * UNITS_PER_MM).round() as i16
}

pub fn place(p: V) -> Point {
    point(p * UNITS_PER_MM)
}

/// How far a place is from the grid, in units.
fn rounding(p: V) -> V {
    let p = p * UNITS_PER_MM;
    v(offset(p.x, 1.0), offset(p.y, 1.0), offset(p.z, 1.0))
}

#[derive(Clone, Copy)]
pub struct Paint {
    color: V,
    gloss: f64,
    glow: V,
}

pub const fn paint(color: V) -> Paint {
    Paint {
        color,
        gloss: 0.0,
        glow: v(0.0, 0.0, 0.0),
    }
}

pub const SILVER: Paint = paint(v(0.9, 0.87, 0.82)).gloss(0.982);
pub const GOLD: Paint = paint(v(0.95, 0.64, 0.3)).gloss(0.975);
pub const BRASS: Paint = paint(v(0.76, 0.54, 0.29)).gloss(0.965);
pub const EBONY: Paint = paint(v(0.085, 0.068, 0.06)).gloss(0.6);
pub const INK: Paint = paint(v(0.007, 0.007, 0.008));

impl Paint {
    pub const fn gloss(self, gloss: f64) -> Paint {
        Paint { gloss, ..self }
    }

    pub const fn glow(self, glow: V) -> Paint {
        Paint { glow, ..self }
    }

    pub fn tarnished(self, at: V) -> Paint {
        let film = ramp(-0.4, 0.8, cloud(at * 0.13, 5));
        paint(self.color.mix(v(0.2, 0.13, 0.07), 0.8 * film)).gloss(self.gloss - 0.03 * film)
    }
}

/// The things so far.
pub struct Set {
    pub things: Vec<Thing>,
    pub random: Random,
}

impl Set {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
        self.random.pick(from, to)
    }

    pub fn direction(&mut self) -> V {
        let y = self.pick(-1.0, 1.0);
        circle(self.pick(0.0, 1.0)) * (1.0 - y * y).sqrt() + UP * y
    }

    fn add(&mut self, shape: Shape, paint: Paint) {
        let dither = wrap(self.things.len() as f64 * 0.754877666, 1.0);
        let byte = |x: f64| (255.0 * x + dither) as u8;
        let bytes = |c: V| rgb(byte(c.x), byte(c.y), byte(c.z));
        let (color, gloss, glow) = (bytes(paint.color), byte(paint.gloss), bytes(paint.glow));
        self.things.push(Thing {
            shape,
            color,
            gloss,
            glow,
