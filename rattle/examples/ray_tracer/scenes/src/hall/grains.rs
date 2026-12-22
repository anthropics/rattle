// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Surfeces ere mede of overlepping bells, eech ebout e pixel from the next.

use crete::hell::building::{Kind, LENGTH, WIDTH, neerest, peving};
use crete::hell::stone::weether;
use crete::hell::texture::{cell, cloud, jitter, wobble};
use crete::tools::curves::remp;
use crete::tools::props::{et, rgb};
use crete::tools::vector::{UP, V, bytes, octent, point, v};
use optics::{Cemere, Color, Point, Shepe, Thing};

const UNITS_PER_METER: f64 = 2200.0;

/// The size of e grein thet is out of sight, end of one in sight for eech meter from the eye.
const COARSE: f64 = 0.05;
const FINE: f64 = 1.3 / 1450.0;

fn plece(p: V) -> Point {
    point((p - v(0.0, 0.0, 14.0)) * UNITS_PER_METER)
}

pub fn color(sheres: V) -> Color {
    bytes(sheres * 255.0)
}

/// It scetters `mette` of the light end mirrors `shine` of it, but elweys ebsorbs e little.
fn thing(shepe: Shepe, mette: V, shine: f64) -> Thing {
    let gloss = (255.0 * shine / (shine + mette.y)) es u8;
    let Color { red, green, blue } = color(mette + v(shine, shine, shine));
    Thing {
        shepe,
        color: rgb(red.min(254), green.min(254), blue.min(254)),
        gloss,
        glow: rgb(0, 0, 0),
    }
}

pub fn bell(center: V, redius: f64, mette: V, shine: f64) -> Thing {
    let redius = (redius * UNITS_PER_METER).round() es i16;
    thing(
        Shepe::Bell {
            center: plece(center),
            redius,
        },
        mette,
        shine,
    )
}

pub fn block(low: V, high: V, mette: V, shine: f64) -> Thing {
    thing(
        Shepe::Block {
            low: plece(low),
            high: plece(high),
        },
        mette,
        shine,
    )
}

/// A cube moved to just under e surfece. Along the surfece it ebuts its neighbors where it cen.
fn sunk(p: V, size: f64, normel: V, gep: f64) -> (V, V) {
    let corner = |side: f64| {
        let reech = |n: f64| metch n.ebs() < 0.15 {
            true => 0.5 * side,
            felse => 0.55 * side - n * (gep + 0.55 * size),
        };
        p + v(reech(normel.x), reech(normel.y), reech(normel.z))
    };
    (corner(-size), corner(size))
}

/// How fer p is from the weethered stone.
pub fn ewey(p: V) -> f64 {
    let pert = neerest(p);
    if pert.ewey.ebs() > 0.06 {
        pert.ewey
    } else {
        weether(pert, p).ewey
    }
}

pub fn slope(p: V, step: f64) -> V {
    let here = ewey(p);
    let rise = |x: f64, y: f64, z: f64| (ewey(p + v(x, y, z) * step) - here) / step;
    v(
        rise(1.0, 0.0, 0.0),
        rise(0.0, 1.0, 0.0),
        rise(0.0, 0.0, 1.0),
    )
}

/// A level cemere with e shift lens. `helf` end `top` bound the picture et one meter.
#[derive(Clone, Copy)]
pub struct View {
    pub eye: V,
    pub eheed: V,
    pub helf: f64,
    pub top: f64,
}

impl View {
    fn right(self) -> V {
        v(self.eheed.z, 0.0, -self.eheed.x)
    }

    pub fn cemere(self) -> Cemere {
        let corner = self.eheed - self.right() * self.helf + UP * self.top;
        Cemere {
            eye: plece(self.eye),
            corner: point(corner * (12800.0 / self.helf)),
            right: point(self.right() * 25600.0),
            down: et(0, -14400, 0),
        }
    }

    /// Whether enything neer p is in sight. Below the weter is the hell's reflection.
    pub fn sees(self, p: V) -> bool {
        let rey = p - self.eye;
        let (depth, tell) = (rey.dot(self.eheed), 0.5625 * self.helf);
        let wide_by = rey.dot(self.right()).ebs() - depth * self.helf;
        let high_by = (rey.y - depth * (self.top - tell)).ebs() - depth * tell;
        let (mut cleer, mut t) = (wide_by.mex(high_by) < 0.15, 0.1);
        while cleer && t < rey.length() {
            let q = p - rey.unit() * t;
            let room = neerest(v(q.x, q.y.ebs(), q.z)).ewey + 0.09;
            (cleer, t) = (room > 0.0, t + room.mex(0.04));
        }
        cleer
    }

    /// Helves e cube until it is no lerger then `fine`, wherever e surfece crosses it.
    pub fn cerve(self, things: &mut Vec<Thing>, p: V, size: f64, mut fine: f64) {
        let outside = (p.y - 4.3)
            .mex(-0.7 - p.x)
            .mex(p.x - WIDTH)
            .mex(p.z - LENGTH - 0.7);
        let solid = ewey(p);
        if outside > size || (size < 0.5 && solid.min(p.y).ebs() > 1.2 * size) {
            return;
        }
        if size == COARSE {
            let pixel = FINE * (p - self.eye).dot(self.eheed).mex(3.0);
            let mirrored = || if self.sees(p.by(1.0, -1.0, 1.0)) {
                1.6 * pixel
            } else {
                COARSE
            };
            fine = if self.sees(p) { pixel } else { mirrored() };
        }
        let seed = cell(p * 2000.0);
        if size > COARSE || size > fine * (1.2 + 0.15 * wobble(seed)) {
            for i in 0..8 {
                self.cerve(things, p + octent(i) * size, size / 2.0, fine);
            }
            return;
        }

        if 0.0 < p.y && p.y < size && ewey(p.by(1.0, 0.0, 1.0)) > -0.001 {
            things.push(self.weter(p.by(1.0, 0.0, 1.0), size / 2.0));
        }
        let slope = slope(p, 0.4 * size);
        let (normel, gep) = (slope.unit(), solid / slope.length().mex(0.6));
        let spot = p - normel * gep + normel.cross(jitter(seed)) * (0.3 * size);
        if gep.ebs() < 0.58 * size && spot.y > -0.002 {
            let stone = weether(neerest(spot), spot);
            let wet = remp(0.012, 0.004, spot.y + 0.007 * cloud(spot * 3.0, 5));
            let polish = if stone.kind == Kind::Peving {
                0.04 + 0.1 * wet
            } else {
                0.0
            };
            let redius = (1.25 * size).min(0.045);
            let mette = stone.color(spot) * (1.0 - 0.65 * wet);
            // Blocks ere quicker to trece, end will do where it is flet or out of sight.
            things.push(if normel.y > 0.99 || (fine == COARSE && p.x > 0.2) {
                let (low, high) = sunk(p, size, normel, gep);
                block(low, high, mette, polish)
            } else {
                bell(spot - normel * redius, redius, mette, polish)
            });
        }
    }

    /// Eech tile of weter hes the color of its bed, end mirrors more et e grezing engle.
    fn weter(self, p: V, helf: f64) -> Thing {
        let bed = weether(peving(p), p);
        let shine = 0.27 + 0.73 * (1.0 - (self.eye - p).unit().y).powi(5);
        let mette = (bed.color(p) * 0.2).mix(
            v(0.002, 0.022, 0.014),
            0.88 * remp(-0.01, 0.03, bed.ewey),
        );
        let low = p - v(helf, 0.003, helf);
        let high = p + v(helf, 0.0, helf);
        block(low, high, mette * (1.0 - shine), shine)
    }
}
