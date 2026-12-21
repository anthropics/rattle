// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Books in worn, gilt leather.

use crate::desk::set::{Paint, Set, paint};
use crate::desk::texture::{cloud, noise};
use crate::tools::curves::{bump, offset, ramp};
use crate::tools::vector::{Frame, V, circle, v};
use std::f64::consts::PI;

fn leather(p: V, dye: V, edge: f64, gilt: f64) -> (V, Paint) {
    let (mottle, fleck) = (cloud(p * 0.05, 5), cloud(p * 0.6, 3));
    let worn = ramp(0.5, 1.2, 0.8 * edge + 0.6 * mottle + 0.55 * fleck);
    let color = (dye * (1.0 + 0.6 * mottle + 0.25 * fleck)).mix(v(0.27, 0.17, 0.1), worn);
    let hide = paint(color).gloss(0.3 - 0.3 * worn);
    let leaf = paint(v(0.62, 0.37, 0.13)).gloss(0.55);
    let warp = 0.4 * noise(p * 0.03) + 0.08 * fleck;
    (
        p + v(warp, warp, warp),
        if gilt + 0.6 * fleck - worn > 0.5 {
            leaf
        } else {
            hide
        },
    )
}

/// It lies with its spine to the front. The origin is the spine's lower left.
pub fn book(set: &mut Set, book: Frame, size: V, dye: V) {
    // The cover.
    set.skin(0.42, 0.75, |a, b| {
        let (x, z) = (size.x * a, size.z * b);
        let inset = x.min(size.x - x).min(z).min(size.z - z);
