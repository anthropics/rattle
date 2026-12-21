// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bookcase and its books.

use crate::room::set::{Set, matte, shiny};
use crate::room::texture::{grain, mottle, noise, speck};
use crate::tools::curves::{hypot, ramp, steps, wrap, zigzag};
use crate::tools::random::Random;
use crate::tools::vector::{V, v};

pub const WALNUT: V = v(60.0, 37.0, 24.0);
const PAPER: V = v(196.0, 178.0, 142.0);
const CLOTHS: [V; 14] = [
    v(92.0, 28.0, 23.0),
    v(30.0, 48.0, 40.0),
    v(27.0, 37.0, 58.0),
    v(176.0, 160.0, 128.0),
    v(100.0, 62.0, 36.0),
    v(22.0, 21.0, 21.0),
    v(200.0, 194.0, 178.0),
    v(56.0, 35.0, 25.0),
    v(150.0, 110.0, 52.0),
    v(70.0, 90.0, 102.0),
    v(150.0, 56.0, 30.0),
    v(122.0, 108.0, 86.0),
    v(34.0, 31.0, 30.0),
    v(186.0, 176.0, 156.0),
];

#[derive(Clone, Copy)]
struct Book {
    thick: f64,
    tall: f64,
    cloth: V,
    series: f64,
    seed: f64,
}

impl Book {
    fn new(set: &mut Set, room: f64) -> Book {
        let cloth = CLOTHS[set.pick(0.0, 14.0) as usize].fade(WALNUT, 0.16) * set.pick(0.6, 1.0)
            + set.stray(2.0);
        let thick = 11.0 + set.pick(1.0, 7.0) * set.pick(1.0, 6.0);
        Book {
            thick,
            tall: room * set.pick(0.6, 0.9),
            cloth,
            series: set.pick(0.0, 1e5),
            seed: set.pick(0.0, 1e4),
        }
    }

    /// The color at a place on its spine.
    fn spine(self, across: f64, up: f64) -> V {
        let own = |k: f64| speck(self.series, k);
        let (side, height) = ((across - self.thick / 2.0).abs(), up / self.tall);
        let (gilt, mut ground) = (v(176.0, 136.0, 68.0), self.cloth);
        let letter = speck(across / 2.0 + self.seed, up / 3.0);
        if own(1.0) < 0.35 {
            // An old book has a label and gilt rules,
            let label = height > 0.64 && height < 0.8;
            if label && own(2.0) < 0.6 {
                ground = CLOTHS[(own(3.0) * 3.0) as usize] * 0.7;
            }
            let panel = if own(4.0) < 0.5 { 0.166 } else { 0.76 };
            let rule = zigzag(height - 0.14, panel) * self.tall < 1.6;
            let title = label && wrap(up, 10.0) < 5.0 && side < 0.32 * self.thick;
            if rule || title {
                ground = ground.fade(gilt, 0.1 + 0.8 * letter);
            }
        } else {
            // and a new one has a jacket with its title down the middle.
            if own(2.0) < 0.4 && (height - own(3.0).round()).abs() < 0.1 + 0.25 * own(4.0) {
                ground = CLOTHS[(own(5.0) * 14.0) as usize];
            }
            let ink = if ground.y > 85.0 {
                v(26.0, 22.0, 22.0)
            } else {
                PAPER
            };
            let word = height < 0.9
                && height > 0.25 + 0.35 * speck(self.seed, 1.0)
                && speck(self.seed, up / 7.0) > 0.2;
            if word && side < 1.5 + 0.16 * self.thick * own(6.0) && letter > 0.38 {
                ground = ground.fade(ink, 0.8);
            }
            if hypot(side, up - 18.0) < 5.0 {
                ground = ground.fade(ink, letter);
            }
        }
        let blotch = mottle(v(across, up / 2.0, self.seed), 24.0);
        let rubbed = ramp(
            4.0,
            0.0,
            (self.thick / 2.0 - side).min(up).min(self.tall - up),
        );
        ground.fade(PAPER * 0.7, rubbed * (0.12 + 0.5 * blotch)) * (1.0 + 0.16 * blotch)
    }

    fn stand(self, set: &mut Set, foot: V, lean: f64) {
        let wide = self.thick / (self.thick / 2.0).round();
        for up in steps(0.0, self.tall, 2.4) {
            let p = foot + v(lean * up, up, 0.0);
            let size = v(self.thick, 2.4, 160.0);
            set.block(p - v(0.0, 0.0, 160.0), size, matte(self.cloth));
            for across in steps(0.0, self.thick - 0.1, wide) {
                let t = (across + wide / 2.0) / self.thick;
                let size = v(wide, 2.4, 0.4 + 0.55 * self.thick * t * (1.0 - t));
                let coat = matte(self.spine(t * self.thick, up));
                set.block(p + v(across, 0.0, 0.0), size, coat);
            }
        }
    }
