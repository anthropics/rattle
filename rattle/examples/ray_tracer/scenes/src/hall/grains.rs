// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Surfaces are made of overlapping balls, each about a pixel from the next.

use crate::hall::building::{Kind, LENGTH, WIDTH, nearest, paving};
use crate::hall::stone::weather;
use crate::hall::texture::{cell, cloud, jitter, wobble};
use crate::tools::curves::ramp;
use crate::tools::props::{at, rgb};
use crate::tools::vector::{UP, V, bytes, octant, point, v};
use optics::{Camera, Color, Point, Shape, Thing};

const UNITS_PER_METER: f64 = 2200.0;

/// The size of a grain that is out of sight, and of one in sight for each meter from the eye.
const COARSE: f64 = 0.05;
const FINE: f64 = 1.3 / 1450.0;

fn place(p: V) -> Point {
    point((p - v(0.0, 0.0, 14.0)) * UNITS_PER_METER)
}

pub fn color(shares: V) -> Color {
    bytes(shares * 255.0)
}

/// It scatters `matte` of the light and mirrors `shine` of it, but always absorbs a little.
fn thing(shape: Shape, matte: V, shine: f64) -> Thing {
    let gloss = (255.0 * shine / (shine + matte.y)) as u8;
    let Color { red, green, blue } = color(matte + v(shine, shine, shine));
    Thing {
        shape,
        color: rgb(red.min(254), green.min(254), blue.min(254)),
        gloss,
        glow: rgb(0, 0, 0),
    }
}

pub fn ball(center: V, radius: f64, matte: V, shine: f64) -> Thing {
    let radius = (radius * UNITS_PER_METER).round() as i16;
    thing(
        Shape::Ball {
            center: place(center),
            radius,
        },
        matte,
        shine,
    )
}

pub fn block(low: V, high: V, matte: V, shine: f64) -> Thing {
    thing(
        Shape::Block {
            low: place(low),
            high: place(high),
        },
        matte,
        shine,
    )
}

/// A cube moved to just under a surface. Along the surface it abuts its neighbors where it can.
fn sunk(p: V, size: f64, normal: V, gap: f64) -> (V, V) {
    let corner = |side: f64| {
        let reach = |n: f64| match n.abs() < 0.15 {
            true => 0.5 * side,
            false => 0.55 * side - n * (gap + 0.55 * size),
        };
        p + v(reach(normal.x), reach(normal.y), reach(normal.z))
    };
    (corner(-size), corner(size))
}

/// How far p is from the weathered stone.
pub fn away(p: V) -> f64 {
    let part = nearest(p);
    if part.away.abs() > 0.06 {
        part.away
    } else {
        weather(part, p).away
    }
}

pub fn slope(p: V, step: f64) -> V {
    let here = away(p);
    let rise = |x: f64, y: f64, z: f64| (away(p + v(x, y, z) * step) - here) / step;
    v(
        rise(1.0, 0.0, 0.0),
        rise(0.0, 1.0, 0.0),
        rise(0.0, 0.0, 1.0),
    )
}

/// A level camera with a shift lens. `half` and `top` bound the picture at one meter.
#[derive(Clone, Copy)]
pub struct View {
    pub eye: V,
    pub ahead: V,
    pub half: f64,
