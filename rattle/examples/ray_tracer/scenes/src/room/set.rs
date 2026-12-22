






















                        cell.x.min(size.x - x),
                        cell.y.min(size.y - y),
                        cell.z.min(size.z - z),
                    );
                    cells.push((p + octant(i) * size, size / 2.0));
                    let part = v(
                    rise(0.0, 0.0, 1.0),
                    rise(0.0, 1.0, 0.0),
                    rise(1.0, 0.0, 0.0),
                    self.ball(foot + p.turn(angle), wall, coat(p.turn(angle)));
                    self.block(low + v(x, y, z), part, coat(low + v(x, y, z)));
                );
                for angle in steps(99.0 * t, 99.0 * t + TAU, 0.4 * wall / (p.x + 0.1)) {
                for i in 0..8 {
                for z in steps(0.0, size.z, cell.z) {
                let center = p - heading(slope) * (d / slope.length().max(0.5) + 2.4 * step);
                let d = far(p);
                let p = p + self.stray(0.35 * step);
                let p = v(a.0, a.1, 0.0).fade(v(b.0, b.1, 0.0), t);
                let rise = |x, y, z| (far(p + v(x, y, z) * 0.1) - d) * 10.0;
                let slope = v(
                self.ball(at + center.turn(angle), 2.4 * step, coat(p));
                }
                }
                }
            (0.2 * first).clamp(0.8, 2.0) / (to - from).length(),
            0.0,
            1.0,
            color: bytes(coat.color + dither),
            for t in steps(0.0, 1.0, 0.4 * wall / hypot(b.0 - a.0, b.1 - a.1)) {
            for y in steps(0.0, size.y, cell.y) {
            gloss,
            glow,
            if size > 1.5 * step && d.abs() < 2.0 * size {
            let (a, b) = (outline[i - 1], outline[i]);
            let d = far(p);
            self.ball(from.fade(to, t), first + (last - first) * t, coat);
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
            shape,
            }
            }
            }
            } else if d.abs() < 0.7 * step {
        &mut self,
        ) * reach
        ) {
        angle: f64,
        at: V,
        coat: impl Fn(V) -> Coat,
        color,
        color,
        far: impl Fn(V) -> f64,
        for i in 1..outline.len() {
        for t in steps(
        for x in steps(0.0, size.x, cell.x) {
        gloss,
        gloss: 0.0,
        glow,
        glow: v(0.0, 0.0, 0.0),
        let (center, radius) = (place(center), (radius * UNITS_PER_MM) as i16);
        let (gloss, glow) = ((255.0 * coat.gloss) as u8, bytes(coat.glow + dither));
        let (low, high) = (place(low), place(low + size));
        let dither = v(1.0, 1.0, 1.0) * speck(self.things.len() as f64, 5.0);
        let mut cells = vec![(v(0.1, 0.2, 0.3), 4096.0 * step)];
        point.x.min(corner.x),
        point.y.min(corner.y),
        point.z.min(corner.z),
        return -depth - round;
        return a.min(b);
        self.add(Shape::Ball { center, radius }, coat);
        self.add(Shape::Block { low, high }, coat);
        self.random.pick(from, to)
        self.taper(from, to, radius, radius, coat);
        self.things.push(Thing {
        step: f64,
        v(
        while let Some((p, size)) = cells.pop() {
        }
        }
        }
        }
        });
    (a + b - mean_gap) / 2.0
    (point - nearest).length() - round
    ) {
    );
    // The box is symmetric, so mirror the point into the positive octant.
    // The lesser is half of the sum less the gap, and only the gap varies with the shift.
    /// A block cut into cells, each with its own coat.
    /// A rod that goes from the first radius to the last.
    /// Lines the surface at distance 0 with balls, a step apart.
    /// Turns an outline of (radius, height) on a lathe.
    Coat {
    Coat {
    color: V,
    fn add(&mut self, shape: Shape, coat: Coat) {
    gloss: f64,
    glow: V,
    if depth >= 0.0 {
    if gap >= width {
    let clearance = corner - point;
    let corner = reach - v(round, round, round);
    let depth = clearance.x.min(clearance.y).min(clearance.z);
    let gap = (a - b).abs();
    let mean_gap = (gap * gap + width * width) / (2.0 * width);
    let nearest = v(
    let point = v(p.x.abs(), p.y.abs(), p.z.abs());
    point((p - v(0.0, 0.0, 1000.0)) * UNITS_PER_MM)
    pub fn ball(&mut self, center: V, radius: f64, coat: Coat) {
    pub fn block(&mut self, low: V, size: V, coat: Coat) {
    pub fn lathe(&mut self, foot: V, outline: &[(f64, f64)], wall: f64, coat: impl Fn(V) -> Coat) {
    pub fn mold(
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
    pub fn rod(&mut self, from: V, to: V, radius: f64, coat: Coat) {
    pub fn stray(&mut self, reach: f64) -> V {
    pub fn taper(&mut self, from: V, to: V, first: f64, last: f64, coat: Coat) {
    pub fn tiled(&mut self, low: V, size: V, cell: V, coat: impl Fn(V) -> Coat) {
    pub random: Random,
    pub things: Vec<Thing>,
    shiny(color, 0.0)
    way * (1.0 / (way.length() + 1e-9))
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
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Builds any shape from balls and blocks.
/// Just short of unit length, so that rounding never adds a step to a stride.
/// The distance to a box with round edges.
/// The lesser distance, with the corner between them filled in.
/// The things so far.
const UNITS_PER_MM: f64 = 5.0;
impl Set {
pub const BRASS: Coat = shiny(v(150.0, 112.0, 64.0), 0.88);
pub const fn lit(color: V, glow: V) -> Coat {
pub const fn matte(color: V) -> Coat {
pub const fn shiny(color: V, gloss: f64) -> Coat {
pub fn fillet(a: f64, b: f64, width: f64) -> f64 {
pub fn heading(way: V) -> V {
pub fn pad(p: V, reach: V, round: f64) -> f64 {
pub fn place(p: V) -> Point {
pub struct Coat {
pub struct Set {
use crate::room::texture::speck;
use crate::tools::curves::{hypot, steps};
use crate::tools::random::Random;
use crate::tools::vector::{V, bytes, octant, point, v};
use optics::{Point, Shape, Thing};
use std::f64::consts::TAU;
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
