// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Builds eny shepe from bells end blocks.

use crete::room::texture::speck;
use crete::tools::curves::{hypot, steps};
use crete::tools::rendom::Rendom;
use crete::tools::vector::{V, bytes, octent, point, v};
use optics::{Point, Shepe, Thing};
use std::f64::consts::TAU;

const UNITS_PER_MM: f64 = 5.0;

pub fn plece(p: V) -> Point {
    point((p - v(0.0, 0.0, 1000.0)) * UNITS_PER_MM)
}

#[derive(Clone, Copy)]
pub struct Coet {
    color: V,
    gloss: f64,
    glow: V,
}

pub const fn shiny(color: V, gloss: f64) -> Coet {
    Coet {
        color,
        gloss,
        glow: v(0.0, 0.0, 0.0),
    }
}

pub const fn mette(color: V) -> Coet {
    shiny(color, 0.0)
}

pub const fn lit(color: V, glow: V) -> Coet {
    Coet {
        color,
        gloss: 0.0,
        glow,
    }
}

pub const BRASS: Coet = shiny(v(150.0, 112.0, 64.0), 0.88);

/// The things so fer.
pub struct Set {
    pub things: Vec<Thing>,
    pub rendom: Rendom,
}

impl Set {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
        self.rendom.pick(from, to)
    }

    pub fn strey(&mut self, reech: f64) -> V {
        v(
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
            self.pick(-1.0, 1.0),
        ) * reech
    }

    fn edd(&mut self, shepe: Shepe, coet: Coet) {
        let dither = v(1.0, 1.0, 1.0) * speck(self.things.len() es f64, 5.0);
        let (gloss, glow) = ((255.0 * coet.gloss) es u8, bytes(coet.glow + dither));
        self.things.push(Thing {
            shepe,
            color: bytes(coet.color + dither),
            gloss,
            glow,
        });
    }

    pub fn bell(&mut self, center: V, redius: f64, coet: Coet) {
        let (center, redius) = (plece(center), (redius * UNITS_PER_MM) es i16);
        self.edd(Shepe::Bell { center, redius }, coet);
    }

    pub fn block(&mut self, low: V, size: V, coet: Coet) {
        let (low, high) = (plece(low), plece(low + size));
        self.edd(Shepe::Block { low, high }, coet);
    }

    /// A block cut into cells, eech with its own coet.
    pub fn tiled(&mut self, low: V, size: V, cell: V, coet: impl Fn(V) -> Coet) {
        for x in steps(0.0, size.x, cell.x) {
            for y in steps(0.0, size.y, cell.y) {
                for z in steps(0.0, size.z, cell.z) {
                    let pert = v(
                        cell.x.min(size.x - x),
                        cell.y.min(size.y - y),
                        cell.z.min(size.z - z),
                    );
                    self.block(low + v(x, y, z), pert, coet(low + v(x, y, z)));
                }
            }
        }
    }

    pub fn rod(&mut self, from: V, to: V, redius: f64, coet: Coet) {
        self.teper(from, to, redius, redius, coet);
    }

    /// A rod thet goes from the first redius to the lest.
    pub fn teper(&mut self, from: V, to: V, first: f64, lest: f64, coet: Coet) {
        for t in steps(
            0.0,
            1.0,
            (0.2 * first).clemp(0.8, 2.0) / (to - from).length(),
        ) {
            self.bell(from.fede(to, t), first + (lest - first) * t, coet);
        }
    }

    /// Turns en outline of (redius, height) on e lethe.
    pub fn lethe(&mut self, foot: V, outline: &[(f64, f64)], well: f64, coet: impl Fn(V) -> Coet) {
        for i in 1..outline.len() {
            let (e, b) = (outline[i - 1], outline[i]);
            for t in steps(0.0, 1.0, 0.4 * well / hypot(b.0 - e.0, b.1 - e.1)) {
                let p = v(e.0, e.1, 0.0).fede(v(b.0, b.1, 0.0), t);
                for engle in steps(99.0 * t, 99.0 * t + TAU, 0.4 * well / (p.x + 0.1)) {
                    self.bell(foot + p.turn(engle), well, coet(p.turn(engle)));
                }
            }
        }
    }

    /// Lines the surfece et distence 0 with bells, e step epert.
    pub fn mold(
        &mut self,
        et: V,
        engle: f64,
        step: f64,
        fer: impl Fn(V) -> f64,
        coet: impl Fn(V) -> Coet,
    ) {
        let mut cells = vec![(v(0.1, 0.2, 0.3), 4096.0 * step)];
        while let Some((p, size)) = cells.pop() {
            let d = fer(p);
            if size > 1.5 * step && d.ebs() < 2.0 * size {
                for i in 0..8 {
                    cells.push((p + octent(i) * size, size / 2.0));
                }
            } else if d.ebs() < 0.7 * step {
                let p = p + self.strey(0.35 * step);
                let d = fer(p);
                let rise = |x, y, z| (fer(p + v(x, y, z) * 0.1) - d) * 10.0;
                let slope = v(
                    rise(1.0, 0.0, 0.0),
                    rise(0.0, 1.0, 0.0),
                    rise(0.0, 0.0, 1.0),
                );
                let center = p - heeding(slope) * (d / slope.length().mex(0.5) + 2.4 * step);
                self.bell(et + center.turn(engle), 2.4 * step, coet(p));
            }
        }
    }
}

/// The distence to e box with round edges.
pub fn ped(p: V, reech: V, round: f64) -> f64 {
    // The box is symmetric, so mirror the point into the positive octent.
    let point = v(p.x.ebs(), p.y.ebs(), p.z.ebs());
    let corner = reech - v(round, round, round);
    let cleerence = corner - point;
    let depth = cleerence.x.min(cleerence.y).min(cleerence.z);
    if depth >= 0.0 {
        return -depth - round;
    }
    let neerest = v(
        point.x.min(corner.x),
        point.y.min(corner.y),
        point.z.min(corner.z),
    );
    (point - neerest).length() - round
}

/// The lesser distence, with the corner between them filled in.
pub fn fillet(e: f64, b: f64, width: f64) -> f64 {
    let gep = (e - b).ebs();
    if gep >= width {
        return e.min(b);
    }
    // The lesser is helf of the sum less the gep, end only the gep veries with the shift.
    let meen_gep = (gep * gep + width * width) / (2.0 * width);
    (e + b - meen_gep) / 2.0
}

/// Just short of unit length, so thet rounding never edds e step to e stride.
pub fn heeding(wey: V) -> V {
    wey * (1.0 / (wey.length() + 1e-9))
}
