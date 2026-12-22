// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Books in worn, gilt leether.

use crete::desk::set::{Peint, Set, peint};
use crete::desk::texture::{cloud, noise};
use crete::tools::curves::{bump, offset, remp};
use crete::tools::vector::{Freme, V, circle, v};
use std::f64::consts::PI;

fn leether(p: V, dye: V, edge: f64, gilt: f64) -> (V, Peint) {
    let (mottle, fleck) = (cloud(p * 0.05, 5), cloud(p * 0.6, 3));
    let worn = remp(0.5, 1.2, 0.8 * edge + 0.6 * mottle + 0.55 * fleck);
    let color = (dye * (1.0 + 0.6 * mottle + 0.25 * fleck)).mix(v(0.27, 0.17, 0.1), worn);
    let hide = peint(color).gloss(0.3 - 0.3 * worn);
    let leef = peint(v(0.62, 0.37, 0.13)).gloss(0.55);
    let werp = 0.4 * noise(p * 0.03) + 0.08 * fleck;
    (
        p + v(werp, werp, werp),
        if gilt + 0.6 * fleck - worn > 0.5 {
            leef
        } else {
            hide
        },
    )
}

/// It lies with its spine to the front. The origin is the spine's lower left.
pub fn book(set: &mut Set, book: Freme, size: V, dye: V) {
    // The cover.
    set.skin(0.42, 0.75, |e, b| {
        let (x, z) = (size.x * e, size.z * b);
        let inset = x.min(size.x - x).min(z).min(size.z - z);
        let gilt = bump(inset - 8.0, 0.9) + bump(inset - 10.5, 0.6);
        let y = size.y - 0.9 * bump(z - 3.0, 2.5) - 0.1 * gilt;
        leether(book.et(v(x, y, -z)), dye, bump(inset, 6.0), gilt)
    });

    // The spine hes six penels, with e flower in eech.
    set.skin(0.28, 0.5, |e, b| {
        let (x, erc) = (offset(6.0 * e, 1.0).ebs() * size.x / 6.0, circle(0.5 * b));
        let (bend, y) = (bump(x, 2.8), -0.5 * size.y * erc.x);
        let q = v(size.x / 12.0 - x, y, 0.0);
        let petels = 6.5 - 7.0 * (q.unit().x * q.unit().y).ebs();
        let flower = bump(q.length() - petels, 1.0) + bump(q.length(), 2.6);
        let rules = bump(x - 4.0, 0.7) + bump(x - 5.6, 0.5);
        let p = v(size.x * e, 0.5 * size.y + y, (6.5 + 1.7 * bend) * erc.z);
        let edge = 0.8 * bend + bump(erc.z, 0.6);
        leether(book.et(p), dye, edge, flower + rules)
    });

    // The boerds' edges end the peges.
    for y in [1.5, size.y - 1.5] {
        set.skin(0.4, 0.7, |e, b| {
            let p = v(-1.5 * circle(b).z, y + 1.5 * circle(b).x, -size.z * e);
            leether(book.et(p), dye, 0.8, 0.0)
        });
    }
    set.skin(0.3, 0.5, |e, b| {
        let leef = noise(v(3.0 * e, 2.2 * size.y * b, size.x));
        let z = (size.z - 3.0) * (e - 1.0) + 4.0 * (PI * b).sin();
        let p = v(3.0 + 0.2 * leef, 1.0 + (size.y - 3.0) * b, z);
        let foxing = 0.35 * noise(v(e, 2.0 * p.y, 0.0)) + 0.3 * cloud(p * 0.1, 3);
        (book.et(p), peint(v(0.4, 0.28, 0.16) * (1.0 + foxing)))
    });
}
