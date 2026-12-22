



























            self.x * cos + self.z * sin,
            self.x * y - self.y * x,
            self.y * z - self.z * y,
            self.y,
            self.z * cos - self.x * sin,
            self.z * x - self.x * z,
        (i % 2) as f64 - 0.5,
        (i / 2 % 2) as f64 - 0.5,
        (i / 4) as f64 - 0.5,
        )
        )
        Frame { origin, ..self }
        Frame { origin, x, y, z }
        let (sin, cos) = angle.sin_cos();
        let (y, way) = (up.unit(), circle(turns));
        let front = v(1.0, 0.0, 0.0).cross(y).unit();
        let origin = self.at(UP * height);
        let V { x, y, z } = other;
        let x = y.cross(front) * way.x + front * way.z;
        let z = x.cross(y);
        self * (1.0 / (self.length() + 1e-30))
        self + (other - self) * share
        self.by(k, k, k)
        self.dot(self).sqrt()
        self.mix(other, share.clamp(0.0, 1.0))
        self.origin + self.x * p.x + self.y * p.y + self.z * p.z
        self.x * other.x + self.y * other.y + self.z * other.z
        v(
        v(
        v(self.x * x, self.y * y, self.z * z)
        v(self.x + other.x, self.y + other.y, self.z + other.z)
        v(self.x - other.x, self.y - other.y, self.z - other.z)
    ) * 0.5
    /// About the upright axis, in radians.
    /// Like `mix`, but it stops at either end.
    /// Zero stays zero.
    at(p.x.round() as i16, p.y.round() as i16, p.z.round() as i16)
    fn add(self, other: V) -> V {
    fn mul(self, k: f64) -> V {
    fn sub(self, other: V) -> V {
    let (sin, cos) = (TAU * turns).sin_cos();
    let x = p.dot(v(-10.0, -5.0, 10.0));
    let y = p.dot(v(11.0, -2.0, 10.0));
    let z = p.dot(v(-2.0, 14.0, 5.0));
    pub fn at(self, p: V) -> V {
    pub fn by(self, x: f64, y: f64, z: f64) -> V {
    pub fn cross(self, other: V) -> V {
    pub fn dot(self, other: V) -> f64 {
    pub fn fade(self, other: V, share: f64) -> V {
    pub fn length(self) -> f64 {
    pub fn mix(self, other: V, share: f64) -> V {
    pub fn new(origin: V, up: V, turns: f64) -> Frame {
    pub fn raised(self, height: f64) -> Frame {
    pub fn turn(self, angle: f64) -> V {
    pub fn unit(self) -> V {
    pub origin: V,
    pub x: f64,
    pub x: V,
    pub y: f64,
    pub y: V,
    pub z: f64,
    pub z: V,
    rgb(color.x as u8, color.y as u8, color.z as u8)
    type Output = V;
    type Output = V;
    type Output = V;
    V { x, y, z }
    v(
    v(cos, 0.0, sin)
    v(x, y, z) * (1.0 / 15.0)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Vectors and frames.
/// A place, a direction or a color.
/// A point of the level unit circle.
/// A rotation that doesn't bring an axis back near an axis, even when it is repeated seven times.
/// From channels of 0 to 255.
/// The middle of one eighth of the unit cube around the origin.
/// Where a thing is, and which way it faces.
impl Add for V {
impl Frame {
impl Mul<f64> for V {
impl Sub for V {
impl V {
pub const fn v(x: f64, y: f64, z: f64) -> V {
pub const UP: V = v(0.0, 1.0, 0.0);
pub fn askew(p: V) -> V {
pub fn bytes(color: V) -> Color {
pub fn circle(turns: f64) -> V {
pub fn octant(i: i32) -> V {
pub fn point(p: V) -> Point {
pub struct Frame {
pub struct V {
use crate::tools::props::{at, rgb};
use optics::{Color, Point};
use std::f64::consts::TAU;
use std::ops::{Add, Mul, Sub};
}
}
}
}
}
}
}
}
}
}
}
}
}
