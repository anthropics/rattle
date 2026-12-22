















            - 0.012 * ramp(0.02, 0.0, side);
            .min(ring(0.22, 0.33, 0.04));
            .min(ring(0.24, 0.39, 0.034))
            across: 0.0,
            along: 0.0,
            away,
            dressed(away, 1.3 * hole.1, seed)
            kind: Kind::Clay,
            Part { away, ..solid }
            seed: floor(10.0 * z),
        ..all
        ..small
        .0
        .max((down - 0.32).abs() - 0.22);
        .max(2.1 - p.y);
        .min(leaves(0.0, 0.13))
        .min(leaves(0.393, 0.31))
        .or(column(post, SPRING, seed, wear))
        .or(diagonal);
        .or(jar(9.6, 14.6, 1.0))
        .or(jar(9.65, 15.4, 0.85))
        .or(rib(x, z, 0.13, 0.19, 4))
        .or(rib(z, x, 0.13, 0.19, 3))
        .or(stair(p, wear))
        11 * floor(2.0 * p.z / BAY),
        2,
        4.8,
        a.max(b)
        across,
        across,
        across: 0.0,
        across: p.y,
        across: p.z,
        along,
        along,
        along: 0.0,
        along: p.x,
        away,
        away,
        away: all.away.max(-0.3 - p.x),
        away: inside.max(-up),
        away: p.y - height,
        away: small.away / 3.0,
        both(bell - curl, outline, 0.008)
        both(square, (p.y - y).abs() - half, wear)
        door,
        dressed(away, 0.4 * p.x, n as i64)
        dressed(chamfered.max(-up), around, own)
        floor(p.z / BAY),
        hypot(a + wear, b + wear) - wear
        if self.away < other.away { self } else { other }
        if up > 0.0 && hole.0 > -0.26 {
        kind: Kind::Brick,
        kind: Kind::Dressed,
        kind: Kind::Paving,
        kind: Kind::Wall,
        let (a, b) = (side - half, inside - depth);
        let (inside, around) = tunnel(from_post);
        let (r, y) = (hypot(p.x - x, p.z - z) / size, p.y / size);
        let away = both(outline, p.y - 0.17 * n, 0.02 + wear);
        let away = both(solid.away, hole.0, wear);
        let away = size * body.min(hypot(r - 0.15, y - 0.97) - 0.032);
        let belly = hypot(r, (y - 0.6) * if y < 0.6 { 0.52 } else { 1.05 }) - 0.34;
        let body = belly.min((r - 0.15).max(y - 0.97)).max(0.11 - r);
        let chamfered = both(a.max(b), (a + b + 0.05) * 0.707, 1.5 * wear);
        let curl = 0.02 + 0.055 * ramp(tip + 0.17, tip - 0.02, down)
        let outline = ((p.x - 1.5 * BAY).abs() - 1.3).max(LENGTH - 1.4 + 0.33 * n - p.z);
        let outline = -arch(side + 0.06, tip + 0.14 - down, 0.152).0;
        let own = seed + number + 7 * (cell(post * 0.1) % 97) * (number / 5);
        let rolls = ring(0.28, 0.27, 0.055)
        let side = 0.26 * offset(angle + turn, 0.785).abs();
        let square = both(x - reach, z - reach, wear);
        offset(p.z - BAY / 2.0, BAY).abs(),
        opening,
        p.y - 2.3,
        p.y - SPRING,
        Part {
        paving(p).or(jars(p))
        return (radius - side, up);
        return blind;
        return shaft.or(dressed(slab(0.35, 0.0, 0.22).min(rolls), 0.0, seed + 1));
        seed,
        seed,
        seed,
        seed: 0,
        seed: 0,
        v(p.x + 0.3, p.y - 0.5, offset(side, 1.2)) * 3.0,
        vault(p, post, seed, wear)
        wall((p.x + 0.28).abs() - 0.28, p.z + p.x, 5),
        wall((p.z - LENGTH - 0.3).abs() - 0.3, p.x, 1),
        wear,
        }
        }
        } else {
    (radius - reach, radius * 3.0 * up / (2.0 * reach + side))
    );
    );
    );
    );
    // An opening has a ring of wedges around it.
    // Each window has two lights, a small column between them, and a round eye above.
    // The capital is a bell, in two tiers of leaves that curl out at their tips.
    blind.or(outer).or(plate).or(Part {
    Brick,
    Clay,
    Dressed,
    fn or(self, other: Part) -> Part {
    if a > -wear && b > -wear {
    if down > 1.0 {
    if p.x > 1.5 {
    if up < 0.0 {
    jar(2.35, 10.9, 0.86)
    let (inside, across) = tunnel(x.max(z));
    let (inside, around) = arch(side + 0.25, p.y - SPRING, 1.45);
    let (side, seed) = (
    let (x, z, r, down) = (p.x.abs(), p.z.abs(), hypot(p.x, p.z), top - p.y);
    let (x, z, up) = (post.x.abs(), post.z.abs(), p.y - SPRING);
    let abacus = slab(0.39, top - 0.04, 0.04).min(slab(0.35, top - 0.09, 0.05));
    let all = web
    let along = if x > z { p.z } else { p.x };
    let angle = arch(x.max(z), x.min(z), 1.0).1;
    let bell = r + (x.max(z) - r) * 0.7 * flare * flare - 0.21 - 0.05 * flare * flare;
    let blind = wall(WIDTH - p.x, p.z, 3).or(end);
    let capital = carved.min(abacus).min(ring(0.23, top - 0.55, 0.027));
    let carved = bell
    let diagonal = rib((x - z).abs() * 0.707, (x + z) / 2.0, 0.075, 0.125, 5);
    let door = arch((p.x - 1.5 * BAY).abs(), p.y - 2.3, 0.8);
    let end = pierce(
    let flare = ((0.54 - down) / 0.4).clamp(0.0, 1.0);
    let height = 0.05 * (shore.min(1.6) - 1.0);
    let holes = lights.max(0.36 - hypot(side, p.y - 3.04));
    let jar = |x: f64, z: f64, size: f64| {
    let leaves = |turn: f64, tip: f64| {
    let lights = arch((side - 0.62).abs() + 0.1, p.y - 2.1, 0.61)
    let opening = (inside.min(p.y - 0.5), around);
    let outer = pierce(
    let pierce = |solid: Part, hole: (f64, f64), up: f64, seed: i64| {
    let plate = wall(both((p.x + 0.3).abs() - 0.1, holes, 0.03 + wear), p.z, 6);
    let post = v(offset(p.x, BAY), p.y, offset(p.z, BAY));
    let reach = hypot(side, up);
    let rest = if p.y > 1.2 {
    let rib = |side: f64, from_post: f64, half: f64, depth: f64, number: i64| {
    let ring = |reach: f64, y: f64, half: f64| hypot((r - reach).max(0.0), p.y - y) - half;
    let seed = cell((p - post) * 3.0 + v(0.5, 0.5, 0.5)) % 9973;
    let shaft = dressed((r - 0.235 + 0.008 * p.y).max(-down), 0.7 * p.y, seed);
    let shore = hypot((p.x - 5.7) / 3.1, (p.z - 8.0) / 8.5) + 0.22 * noise(p.by(0.7, 0.0, 0.6));
    let slab = |reach: f64, y: f64, half: f64| {
    let small = column(
    let step = |n: f64| {
    let tunnel = |from_post: f64| arch(2.0 - from_post, up, 1.85);
    let wall = |away, along, seed| Part {
    let wear = 0.008 + (0.05 + 0.08 * ramp(0.5, 0.2, p.y)) * ramp(-0.2, 0.8, cloud(p * 6.0, 3));
    let web = Part {
    Part {
    Part {
    Part {
    Paving,
    pub across: f64,
    pub along: f64,
    pub away: f64,
    pub kind: Kind,
    pub seed: i64,
    rest.or(walls(p, wear))
    shaft.or(dressed(capital, 0.0, seed + 2))
    step(1.0).or(step(2.0)).or(step(3.0))
    Wall,
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    } else {
    })
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The hall as its masons drew it: how far each point is from the nearest part.
/// How far inside an arch a point is, and how far around it.
/// Its courses of stones run `along`, and are stacked `across`.
/// The floor has sagged, and there is water wherever it is below zero.
/// The height at which the arches start.
/// Two pointed tunnels of brick cross in each bay, on ribs of stone.
/// What two solids share, with the edge worn round.
const SPRING: f64 = 2.2;
fn arch(side: f64, up: f64, radius: f64) -> (f64, f64) {
fn both(a: f64, b: f64, wear: f64) -> f64 {
fn column(p: V, top: f64, seed: i64, wear: f64) -> Part {
fn dressed(away: f64, across: f64, seed: i64) -> Part {
fn jars(p: V) -> Part {
fn stair(p: V, wear: f64) -> Part {
fn vault(p: V, post: V, seed: i64, wear: f64) -> Part {
fn walls(p: V, wear: f64) -> Part {
impl Part {
pub const BAY: f64 = 3.4;
pub const LENGTH: f64 = 7.0 * BAY;
pub const WIDTH: f64 = 3.0 * BAY;
pub enum Kind {
pub fn nearest(p: V) -> Part {
pub fn paving(p: V) -> Part {
pub struct Part {
use crate::hall::texture::{cell, cloud, noise};
use crate::tools::curves::{floor, hypot, offset, ramp};
use crate::tools::vector::{V, v};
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
