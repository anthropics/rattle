



        Flaw::FlatBlock(it) => format!("{} has no volume", name(it)),
        Flaw::FlatView => "the camera's view has no area".to_string(),
        Flaw::HoldsTheEye(it) => format!("the camera is in or on {}", name(it)),
        Flaw::PointSun => "the sun's radius is 0".to_string(),
        Flaw::TooWhite(it) => format!("{} has a color of 255, and the limit is 254", name(it)),
        Flaw::ZFighting(a, b) => format!("z-fighting between {} and {}", name(a), name(b)),
        Shape::Ball { center, radius } => format!("the ball of radius {radius} at {}", at(center)),
        Shape::Block { low, high } => format!("the block from {} to {}", at(low), at(high)),
    let at = |Point { x, y, z }: Point| format!("({x}, {y}, {z})");
    match flaw {
    match shape {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Says why a scene was refused.
fn name(shape: Shape) -> String {
pub fn explain(flaw: Flaw) -> String {
use optics::{Point, Shape};
use ordinary::Flaw;
}
}
