


















                0.0
                0.04 + 0.1 * wet
                1.6 * pixel
                ball(spot - normal * radius, radius, matte, polish)
                block(low, high, matte, polish)
                COARSE
                let (low, high) = sunk(p, size, normal, gap);
                self.carve(things, p + octant(i) * size, size / 2.0, fine);
            (clear, t) = (room > 0.0, t + room.max(0.04));
            .max(-0.7 - p.x)
            .max(p.x - WIDTH)
            .max(p.z - LENGTH - 0.7);
            // Blocks are quicker to trace, and will do where it is flat or out of sight.
            0.88 * ramp(-0.01, 0.03, bed.away),
            center: place(center),
            corner: point(corner * (12800.0 / self.half)),
            down: at(0, -14400, 0),
            eye: place(self.eye),
            false => 0.55 * side - n * (gap + 0.55 * size),
            fine = if self.sees(p) { pixel } else { mirrored() };
            for i in 0..8 {
            high: place(high),
            let matte = stone.color(spot) * (1.0 - 0.65 * wet);
            let mirrored = || if self.sees(p.by(1.0, -1.0, 1.0)) {
            let pixel = FINE * (p - self.eye).dot(self.ahead).max(3.0);
            let polish = if stone.kind == Kind::Paving {
            let q = p - ray.unit() * t;
            let radius = (1.25 * size).min(0.045);
            let room = nearest(v(q.x, q.y.abs(), q.z)).away + 0.09;
            let stone = weather(nearest(spot), spot);
            let wet = ramp(0.012, 0.004, spot.y + 0.007 * cloud(spot * 3.0, 5));
            low: place(low),
            radius,
            return;
            return;
            right: point(self.right() * 25600.0),
            things.push(if normal.y > 0.99 || (fine == COARSE && p.x > 0.2) {
            things.push(self.water(p.by(1.0, 0.0, 1.0), size / 2.0));
            true => 0.5 * side,
            v(0.002, 0.022, 0.014),
            }
            } else {
            } else {
            } else {
            });
            };
            };
        );
        block(low, high, matte * (1.0 - shine), shine)
        Camera {
        clear
        color: rgb(red.min(254), green.min(254), blue.min(254)),
        gloss,
        glow: rgb(0, 0, 0),
        if 0.0 < p.y && p.y < size && away(p.by(1.0, 0.0, 1.0)) > -0.001 {
        if gap.abs() < 0.58 * size && spot.y > -0.002 {
        if outside > size || (size < 0.5 && solid.min(p.y).abs() > 1.2 * size) {
        if size == COARSE {
        if size > COARSE || size > fine * (1.2 + 0.15 * wobble(seed)) {
        let (depth, tall) = (ray.dot(self.ahead), 0.5625 * self.half);
        let (mut clear, mut t) = (wide_by.max(high_by) < 0.15, 0.1);
        let (normal, gap) = (slope.unit(), solid / slope.length().max(0.6));
        let bed = weather(paving(p), p);
        let corner = self.ahead - self.right() * self.half + UP * self.top;
        let high = p + v(half, 0.0, half);
        let high_by = (ray.y - depth * (self.top - tall)).abs() - depth * tall;
        let low = p - v(half, 0.003, half);
        let matte = (bed.color(p) * 0.2).mix(
        let outside = (p.y - 4.3)
        let ray = p - self.eye;
        let reach = |n: f64| match n.abs() < 0.15 {
        let seed = cell(p * 2000.0);
        let shine = 0.27 + 0.73 * (1.0 - (self.eye - p).unit().y).powi(5);
        let slope = slope(p, 0.4 * size);
        let solid = away(p);
        let spot = p - normal * gap + normal.cross(jitter(seed)) * (0.3 * size);
        let wide_by = ray.dot(self.right()).abs() - depth * self.half;
        matte,
        matte,
        p + v(reach(normal.x), reach(normal.y), reach(normal.z))
        part.away
        rise(0.0, 0.0, 1.0),
        rise(0.0, 1.0, 0.0),
        rise(1.0, 0.0, 0.0),
        shape,
        Shape::Ball {
        Shape::Block {
        shine,
        shine,
        v(self.ahead.z, 0.0, -self.ahead.x)
        weather(part, p).away
        while clear && t < ray.length() {
        }
        }
        }
        }
        }
        }
        }
        },
        },
        };
    (corner(-size), corner(size))
    )
    )
    )
    /// Each tile of water has the color of its bed, and mirrors more at a grazing angle.
    /// Halves a cube until it is no larger than `fine`, wherever a surface crosses it.
    /// Whether anything near p is in sight. Below the water is the hall's reflection.
    bytes(shares * 255.0)
    fn right(self) -> V {
    fn water(self, p: V, half: f64) -> Thing {
    if part.away.abs() > 0.06 {
    let Color { red, green, blue } = color(matte + v(shine, shine, shine));
    let corner = |side: f64| {
    let gloss = (255.0 * shine / (shine + matte.y)) as u8;
    let here = away(p);
    let part = nearest(p);
    let radius = (radius * UNITS_PER_METER).round() as i16;
    let rise = |x: f64, y: f64, z: f64| (away(p + v(x, y, z) * step) - here) / step;
    point((p - v(0.0, 0.0, 14.0)) * UNITS_PER_METER)
    pub ahead: V,
    pub eye: V,
    pub fn camera(self) -> Camera {
    pub fn carve(self, things: &mut Vec<Thing>, p: V, size: f64, mut fine: f64) {
    pub fn sees(self, p: V) -> bool {
    pub half: f64,
    pub top: f64,
    Thing {
    thing(
    thing(
    v(
    }
    }
    }
    }
    }
    }
    }
    } else {
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Surfaces are made of overlapping balls, each about a pixel from the next.
/// A cube moved to just under a surface. Along the surface it abuts its neighbors where it can.
/// A level camera with a shift lens. `half` and `top` bound the picture at one meter.
/// How far p is from the weathered stone.
/// It scatters `matte` of the light and mirrors `shine` of it, but always absorbs a little.
/// The size of a grain that is out of sight, and of one in sight for each meter from the eye.
const COARSE: f64 = 0.05;
const FINE: f64 = 1.3 / 1450.0;
const UNITS_PER_METER: f64 = 2200.0;
fn place(p: V) -> Point {
fn sunk(p: V, size: f64, normal: V, gap: f64) -> (V, V) {
fn thing(shape: Shape, matte: V, shine: f64) -> Thing {
impl View {
pub fn away(p: V) -> f64 {
pub fn ball(center: V, radius: f64, matte: V, shine: f64) -> Thing {
pub fn block(low: V, high: V, matte: V, shine: f64) -> Thing {
pub fn color(shares: V) -> Color {
pub fn slope(p: V, step: f64) -> V {
pub struct View {
use crate::hall::building::{Kind, LENGTH, WIDTH, nearest, paving};
use crate::hall::stone::weather;
use crate::hall::texture::{cell, cloud, jitter, wobble};
use crate::tools::curves::ramp;
use crate::tools::props::{at, rgb};
use crate::tools::vector::{UP, V, bytes, octant, point, v};
use optics::{Camera, Color, Point, Shape, Thing};
}
}
}
}
}
}
}
}
}
}
