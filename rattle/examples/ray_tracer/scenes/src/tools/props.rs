













            ..self
            color,
            gloss,
            glow,
            glow: rgb(red, green, blue),
            shape,
        color: rgb(red, green, blue),
        gloss: 0,
        glow: rgb(0, 0, 0),
        let (low, high) = (at(x.start, y.start, z.start), at(x.end, y.end, z.end));
        let Material { color, gloss, glow } = self;
        Material {
        Material { gloss, ..self }
        self.block(around(x, reach), y, around(z, reach))
        self.shaped(Shape::Ball { center, radius })
        self.shaped(Shape::Block { low, high })
        Thing {
        }
        }
    ((radius * angle.cos()) as i16, (radius * angle.sin()) as i16)
    /// A block with a square floor.
    Color { red, green, blue }
    color: Color,
    fn shaped(self, shape: Shape) -> Thing {
    gloss: u8,
    glow: Color,
    Material {
    middle - reach..middle + reach
    Point { x, y, z }
    pub const fn gloss(self, gloss: u8) -> Material {
    pub const fn glow(self, red: u8, green: u8, blue: u8) -> Material {
    pub fn ball(self, center: Point, radius: i16) -> Thing {
    pub fn block(self, x: Range<i16>, y: Range<i16>, z: Range<i16>) -> Thing {
    pub fn pillar(self, x: i16, y: Range<i16>, z: i16, reach: i16) -> Thing {
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Shorthand for things in a scene's own units.
impl Material {
pub const fn paint(red: u8, green: u8, blue: u8) -> Material {
pub const fn rgb(red: u8, green: u8, blue: u8) -> Color {
pub fn around(middle: i16, reach: i16) -> Range<i16> {
pub fn at(x: i16, y: i16, z: i16) -> Point {
pub fn polar(radius: f64, angle: f64) -> (i16, i16) {
pub struct Material {
use optics::{Color, Point, Shape, Thing};
use std::ops::Range;
}
}
}
}
}
}
}
