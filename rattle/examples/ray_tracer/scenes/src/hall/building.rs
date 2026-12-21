// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hall as its masons drew it: how far each point is from the nearest part.

use crate::hall::texture::{cell, cloud, noise};
use crate::tools::curves::{floor, hypot, offset, ramp};
use crate::tools::vector::{V, v};

pub const BAY: f64 = 3.4;
pub const WIDTH: f64 = 3.0 * BAY;
pub const LENGTH: f64 = 7.0 * BAY;
/// The height at which the arches start.
const SPRING: f64 = 2.2;

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Paving,
    Wall,
    Dressed,
    Brick,
    Clay,
}

/// Its courses of stones run `along`, and are stacked `across`.
#[derive(Clone, Copy)]
pub struct Part {
    pub away: f64,
    pub kind: Kind,
    pub along: f64,
    pub across: f64,
    pub seed: i64,
}

impl Part {
    fn or(self, other: Part) -> Part {
        if self.away < other.away { self } else { other }
    }
}

fn dressed(away: f64, across: f64, seed: i64) -> Part {
    Part {
        away,
        kind: Kind::Dressed,
        along: 0.0,
        across,
        seed,
    }
}

/// What two solids share, with the edge worn round.
fn both(a: f64, b: f64, wear: f64) -> f64 {
    if a > -wear && b > -wear {
        hypot(a + wear, b + wear) - wear
    } else {
        a.max(b)
    }
}

/// How far inside an arch a point is, and how far around it.
fn arch(side: f64, up: f64, radius: f64) -> (f64, f64) {
    if up < 0.0 {
        return (radius - side, up);
    }
    let reach = hypot(side, up);
    (radius - reach, radius * 3.0 * up / (2.0 * reach + side))
}

pub fn nearest(p: V) -> Part {
    let wear = 0.008 + (0.05 + 0.08 * ramp(0.5, 0.2, p.y)) * ramp(-0.2, 0.8, cloud(p * 6.0, 3));
    let post = v(offset(p.x, BAY), p.y, offset(p.z, BAY));
    let seed = cell((p - post) * 3.0 + v(0.5, 0.5, 0.5)) % 9973;
    let rest = if p.y > 1.2 {
        vault(p, post, seed, wear)
    } else {
        paving(p).or(jars(p))
    };
    rest.or(walls(p, wear))
        .or(column(post, SPRING, seed, wear))
        .or(stair(p, wear))
}

/// The floor has sagged, and there is water wherever it is below zero.
pub fn paving(p: V) -> Part {
    let shore = hypot((p.x - 5.7) / 3.1, (p.z - 8.0) / 8.5) + 0.22 * noise(p.by(0.7, 0.0, 0.6));
    let height = 0.05 * (shore.min(1.6) - 1.0);
    Part {
        away: p.y - height,
        kind: Kind::Paving,
        along: p.x,
        across: p.z,
        seed: 0,
    }
}

fn column(p: V, top: f64, seed: i64, wear: f64) -> Part {
    let (x, z, r, down) = (p.x.abs(), p.z.abs(), hypot(p.x, p.z), top - p.y);
    let slab = |reach: f64, y: f64, half: f64| {
        let square = both(x - reach, z - reach, wear);
        both(square, (p.y - y).abs() - half, wear)
    };
    let ring = |reach: f64, y: f64, half: f64| hypot((r - reach).max(0.0), p.y - y) - half;
    let shaft = dressed((r - 0.235 + 0.008 * p.y).max(-down), 0.7 * p.y, seed);
    if down > 1.0 {
        let rolls = ring(0.28, 0.27, 0.055)
            .min(ring(0.24, 0.39, 0.034))
            .min(ring(0.22, 0.33, 0.04));
        return shaft.or(dressed(slab(0.35, 0.0, 0.22).min(rolls), 0.0, seed + 1));
    }
    // The capital is a bell, in two tiers of leaves that curl out at their tips.
    let angle = arch(x.max(z), x.min(z), 1.0).1;
    let flare = ((0.54 - down) / 0.4).clamp(0.0, 1.0);
    let bell = r + (x.max(z) - r) * 0.7 * flare * flare - 0.21 - 0.05 * flare * flare;
    let leaves = |turn: f64, tip: f64| {
        let side = 0.26 * offset(angle + turn, 0.785).abs();
        let outline = -arch(side + 0.06, tip + 0.14 - down, 0.152).0;
        let curl = 0.02 + 0.055 * ramp(tip + 0.17, tip - 0.02, down)
            - 0.012 * ramp(0.02, 0.0, side);
        both(bell - curl, outline, 0.008)
    };
    let carved = bell
        .min(leaves(0.0, 0.13))
        .min(leaves(0.393, 0.31))
