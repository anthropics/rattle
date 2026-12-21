// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What eight centuries have done to each stone.

use crate::hall::building::{Kind, Part};
use crate::hall::texture::{cloud, jitter, noise, wobble};
use crate::tools::curves::{floor, offset, ramp};
use crate::tools::vector::{V, v};

/// `face` is 0 in the mortar and 1 on the stone. `joint` is how far off the mortar is.
#[derive(Clone, Copy)]
pub struct Stone {
    pub away: f64,
    pub kind: Kind,
    id: i64,
    joint: f64,
    face: f64,
    scar: f64,
    lime: f64,
}

pub fn weather(part: Part, p: V) -> Stone {
    let (long, high, uneven) = match part.kind {
        Kind::Paving => (0.62, 0.55, 0.009),
        Kind::Wall => (0.5, 0.25, 0.007),
        Kind::Brick => (0.27, 0.075, 0.005),
        _ => (1.0, 0.27, 0.003),
    };
    let vary = |x: f64, seed: i64| {
        if x == 0.0 {
            0.5
        } else {
            x + wobble(seed) + 0.3 * noise(v(x, 99.0 * wobble(seed), 0.0))
        }
    };
    let row = vary(part.across / high, part.seed) + 0.007 / high * noise(p * 2.5);
    let course = 1009 * part.seed + floor(row);
    let place = vary(part.along / long, course);
    let id = 8 * (1009 * course + floor(place));
    let joint = (offset(row, 1.0).abs() * high).min(offset(place, 1.0).abs() * long);

    // No two stones come from the same spot in the quarry.
    let own = p + jitter(id) * 9.0;
    let chip = 5.0 * uneven * ramp(0.0, 0.9, cloud(own * 11.0, 3));
    let face = ramp(0.7 * uneven + 0.4 * chip, 0.006 + uneven + chip, joint);
    let soft = 0.3 * wobble(id + 1) + 0.25 * ramp(1.0, 0.2, p.y);
    let scar = ramp(0.25, 0.5, cloud(own.by(4.0, 8.0, 4.0), 5) + soft);
    let tilt = wobble(id + 2) * offset(row + 0.5, 1.0) + wobble(id + 3) * offset(place + 0.5, 1.0);
    let pits = (0.001 + 0.003 * scar) * cloud(own * 40.0, 2);
    let relief = uneven * (0.7 * wobble(id + 4) + tilt + 0.5 * noise(own * 7.0))
        + 0.004 * scar
        + pits;
    let lime = if part.kind == Kind::Brick {
        ramp(0.1, 0.17, cloud(p * 0.8, 6))
    } else {
        0.0
    };
    let depth = (face * relief + (1.0 - face) * 1.6 * uneven) * (1.0 - 0.8 * lime) - 0.007 * lime;
    let away = part.away
        + if part.kind == Kind::Clay {
            0.2 * depth
        } else {
            depth
        };
    Stone {
        away,
        kind: part.kind,
        id,
        joint,
        face,
        scar,
        lime,
    }
}
