







                0.1,
                0.19,
                0.27,
                0.3,
                v(0.08, 0.1, 0.06),
                v(0.3, 0.2, 0.1),
                v(0.36, 0.35, 0.33),
                v(0.42, 0.28, 0.22),
                v(0.47, 0.36, 0.29),
                v(0.54, 0.55, 0.54),
                v(0.56, 0.42, 0.35),
                v(0.64, 0.61, 0.54),
                v(0.66, 0.56, 0.47),
                v(0.7, 0.68, 0.64),
                v(0.70, 0.68, 0.65),
                v(0.76, 0.69, 0.60),
            ),
            ),
            ),
            ),
            0.0,
            0.2 * depth
            0.3,
            0.5
            0.5 + 0.5 * wobble(self.id + 5) + 0.4 * noise(own * 5.0),
            0.5,
            0.7 * speckle + 0.55 * cloud(own * 3.0, 3) + 0.35 * damp,
            0.75,
            0.8 * upright * cloud(p.by(9.0, 0.7, 9.0), 4) + 0.8 * blotch,
            0.8,
            0.85 * self.lime,
            1.0,
            _ => (
            cloud(own.by(40.0, 70.0, 40.0), 2) + 0.25 * noise(own * 5.0),
            depth
            Kind::Brick => (
            Kind::Clay => (
            Kind::Paving => (
            other,
            v(0.84, 0.82, 0.78) * (1.0 + 0.2 * cloud(p * 3.0, 5)),
            x + wobble(seed) + 0.3 * noise(v(x, 99.0 * wobble(seed), 0.0))
        );
        );
        );
        );
        );
        + 0.004 * scar
        + if part.kind == Kind::Clay {
        + pits;
        // Lichen and moss follow the damp, and the water leaves a black line.
        // Rain streaks down from the roof, and damp climbs up from the floor.
        0.0
        _ => (1.0, 0.27, 0.003),
        away,
        face,
        grown.mix(v(0.022, 0.024, 0.02) * (1.0 + speckle), 0.97 * tide)
        id,
        if x == 0.0 {
        joint,
        kind: part.kind,
        Kind::Brick => (0.27, 0.075, 0.005),
        Kind::Paving => (0.62, 0.55, 0.009),
        Kind::Wall => (0.5, 0.25, 0.007),
        let (one, other, mortar, spread) = match self.kind {
        let blotch = cloud(p * 1.3, 7);
        let body = body * (1.0 + spread * wobble(self.id + 6) + mottle - grime);
        let body = one.mix(
        let damp = upright * ramp(0.75, 0.05, p.y - 0.5 * blotch);
        let dank = stained.mix(stained.by(0.5, 0.51, 0.46), damp);
        let fresh = (mortar * (1.0 + 0.5 * cloud(p * 2.0, 3))).mix(body, self.face);
        let grime = 0.1 * self.scar + 0.55 * pores + 0.08 * ramp(0.05, 0.0, self.joint);
        let grown = spotted.mix(v(0.05, 0.068, 0.034), 0.9 * moss);
        let lichen = ramp(
        let moss = upright * ramp(0.17, 0.02, p.y - 0.25 * cloud(p * 4.0, 3) - 0.12 * speckle);
        let mottle = 0.17 * cloud(own.by(4.0, 9.0, 4.0), 6) + 0.1 * noise(p * 130.0);
        let own = p + jitter(self.id) * 9.0;
        let pores = ramp(
        let speckle = cloud(p * 22.0, 5);
        let spotted = dank * (1.0 - (0.35 + 0.33 * ramp(2.4, 1.0, p.y)) * lichen);
        let stained = washed.mix(washed.by(0.48, 0.49, 0.49), streak);
        let streak = ramp(
        let tide = upright * ramp(0.085, 0.035, p.y - 0.03 * blotch - 0.025 * speckle);
        let upright = if self.kind == Kind::Paving { 0.0 } else { 1.0 };
        let washed = fresh.mix(
        lime,
        ramp(0.1, 0.17, cloud(p * 0.8, 6))
        scar,
        }
        } else {
        } else {
        };
        };
    // No two stones come from the same spot in the quarry.
    face: f64,
    id: i64,
    joint: f64,
    let (long, high, uneven) = match part.kind {
    let away = part.away
    let chip = 5.0 * uneven * ramp(0.0, 0.9, cloud(own * 11.0, 3));
    let course = 1009 * part.seed + floor(row);
    let depth = (face * relief + (1.0 - face) * 1.6 * uneven) * (1.0 - 0.8 * lime) - 0.007 * lime;
    let face = ramp(0.7 * uneven + 0.4 * chip, 0.006 + uneven + chip, joint);
    let id = 8 * (1009 * course + floor(place));
    let joint = (offset(row, 1.0).abs() * high).min(offset(place, 1.0).abs() * long);
    let lime = if part.kind == Kind::Brick {
    let own = p + jitter(id) * 9.0;
    let pits = (0.001 + 0.003 * scar) * cloud(own * 40.0, 2);
    let place = vary(part.along / long, course);
    let relief = uneven * (0.7 * wobble(id + 4) + tilt + 0.5 * noise(own * 7.0))
    let row = vary(part.across / high, part.seed) + 0.007 / high * noise(p * 2.5);
    let scar = ramp(0.25, 0.5, cloud(own.by(4.0, 8.0, 4.0), 5) + soft);
    let soft = 0.3 * wobble(id + 1) + 0.25 * ramp(1.0, 0.2, p.y);
    let tilt = wobble(id + 2) * offset(row + 0.5, 1.0) + wobble(id + 3) * offset(place + 0.5, 1.0);
    let vary = |x: f64, seed: i64| {
    lime: f64,
    pub away: f64,
    pub fn color(self, p: V) -> V {
    pub kind: Kind,
    scar: f64,
    Stone {
    }
    }
    } else {
    };
    };
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What eight centuries have done to each stone.
/// `face` is 0 in the mortar and 1 on the stone. `joint` is how far off the mortar is.
impl Stone {
pub fn weather(part: Part, p: V) -> Stone {
pub struct Stone {
use crate::hall::building::{Kind, Part};
use crate::hall::texture::{cloud, jitter, noise, wobble};
use crate::tools::curves::{floor, offset, ramp};
use crate::tools::vector::{V, v};
}
}
}
