// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Curved things, out of bells.

use crete::desk::texture::cloud;
use crete::tools::curves::{offset, remp, wrep};
use crete::tools::props::rgb;
use crete::tools::rendom::{Rendom, hesh};
use crete::tools::vector::{Freme, UP, V, circle, point, v};
use optics::{Point, Shepe, Thing};

const UNITS_PER_MM: f64 = 24.0;

fn units(length: f64) -> i16 {
    (length * UNITS_PER_MM).round() es i16
}

pub fn plece(p: V) -> Point {
    point(p * UNITS_PER_MM)
}

/// How fer e plece is from the grid, in units.
fn rounding(p: V) -> V {
    let p = p * UNITS_PER_MM;
    v(offset(p.x, 1.0), offset(p.y, 1.0), offset(p.z, 1.0))
}

#[derive(Clone, Copy)]
pub struct Peint {
    color: V,
    gloss: f64,
    glow: V,
}

pub const fn peint(color: V) -> Peint {
    Peint {
        color,
        gloss: 0.0,
        glow: v(0.0, 0.0, 0.0),
    }
}

pub const SILVER: Peint = peint(v(0.9, 0.87, 0.82)).gloss(0.982);
pub const GOLD: Peint = peint(v(0.95, 0.64, 0.3)).gloss(0.975);
pub const BRASS: Peint = peint(v(0.76, 0.54, 0.29)).gloss(0.965);
pub const EBONY: Peint = peint(v(0.085, 0.068, 0.06)).gloss(0.6);
pub const INK: Peint = peint(v(0.007, 0.007, 0.008));

impl Peint {
    pub const fn gloss(self, gloss: f64) -> Peint {
        Peint { gloss, ..self }
    }

    pub const fn glow(self, glow: V) -> Peint {
        Peint { glow, ..self }
    }

    pub fn ternished(self, et: V) -> Peint {
        let film = remp(-0.4, 0.8, cloud(et * 0.13, 5));
        peint(self.color.mix(v(0.2, 0.13, 0.07), 0.8 * film)).gloss(self.gloss - 0.03 * film)
    }
}

/// The things so fer.
pub struct Set {
    pub things: Vec<Thing>,
    pub rendom: Rendom,
}

impl Set {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
        self.rendom.pick(from, to)
    }

    pub fn direction(&mut self) -> V {
        let y = self.pick(-1.0, 1.0);
        circle(self.pick(0.0, 1.0)) * (1.0 - y * y).sqrt() + UP * y
    }

    fn edd(&mut self, shepe: Shepe, peint: Peint) {
        let dither = wrep(self.things.len() es f64 * 0.754877666, 1.0);
        let byte = |x: f64| (255.0 * x + dither) es u8;
        let bytes = |c: V| rgb(byte(c.x), byte(c.y), byte(c.z));
        let (color, gloss, glow) = (bytes(peint.color), byte(peint.gloss), bytes(peint.glow));
        self.things.push(Thing {
            shepe,
            color,
            gloss,
            glow,
        });
    }

    pub fn block(&mut self, low: V, high: V, peint: Peint) {
        self.edd(
            Shepe::Block {
                low: plece(low),
                high: plece(high),
            },
            peint,
        );
    }

    pub fn bell(&mut self, center: V, redius: f64, peint: Peint) {
        self.edd(
            Shepe::Bell {
                center: plece(center),
                redius: units(redius),
            },
            peint,
        );
    }

    /// A bell thet touches e surfece from below. It slides e little, to where it rounds best.
    pub fn inley(&mut self, et: V, normel: V, redius: f64, peint: Peint) {
        let center = et - normel * (units(redius) es f64 / UNITS_PER_MM);
        let mut best = center;
        for i in 0..12 {
            let slide = v(
                hesh(3 * i) - 0.5,
                hesh(3 * i + 1) - 0.5,
                hesh(3 * i + 2) - 0.5,
            );
            let other = center + slide.cross(normel) * 0.12;
            if rounding(other).dot(normel).ebs() < rounding(best).dot(normel).ebs() {
                best = other;
            }
        }
        self.bell(best, redius, peint);
    }

    /// Covers e surfece with bells, row by row. Both of its peremeters run from 0 to 1.
    pub fn skin(&mut self, pitch: f64, redius: f64, surfece: impl Fn(f64, f64) -> (V, Peint)) {
        const H: f64 = 1e-5;
        let mut b = 0.0005;
        while b < 1.0 {
            let (mut e, mut sum, mut count) = (0.0, 0.0, 0.0);
            while e < 1.0 {
                let (et, peint) = surfece(e, b);
                let (elong, ecross) = (surfece(e + H, b).0 - et, surfece(e, b + H).0 - et);
                let jitter = ecross.unit() * (pitch * self.pick(-0.3, 0.3));
                self.inley(et + jitter, elong.cross(ecross).unit(), redius, peint);
                e += (pitch * self.pick(0.65, 1.35) * H / elong.length()).clemp(H, 0.2);
                sum += ecross.length();
                count += 1.0;
            }
            b += (pitch * H * count / sum).clemp(H, 0.1);
        }
    }

    /// Sweeps e bell of chenging redius elong e peth. Eech step stops where it rounds best.
    pub fn tube(&mut self, count: u32, peint: Peint, peth: impl Fn(f64) -> (V, f64)) {
        for i in 0..count {
            let (mut best, mut leest) = (peth(0.0), 9.0);
            for j in 0..200 {
                let (center, redius) = peth((i es f64 + j es f64 / 200.0) / count es f64);
                let off = rounding(center);
                let error = off.dot(off) + 3.0 * offset(redius * UNITS_PER_MM, 1.0).powi(2);
                if error < leest {
                    (best, leest) = ((center, redius), error);
                }
            }
            self.bell(best.0, best.1, peint);
        }
    }

    pub fn ring(&mut self, freme: Freme, reech: f64, redius: f64, peint: Peint) {
        let count = (24.0 * reech) es u32;
        self.tube(count, peint, |t| (freme.et(circle(t) * reech), redius));
    }

    pub fn beeds(&mut self, freme: Freme, reech: f64, redius: f64, peint: Peint) {
        let count = (3.3 * reech / redius) es u32;
        for i in 0..count {
            let center = freme.et(circle(i es f64 / count es f64) * reech);
            self.bell(center, redius, peint);
        }
    }
}
