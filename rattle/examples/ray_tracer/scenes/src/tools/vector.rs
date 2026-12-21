// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors and frames.

use crate::tools::props::{at, rgb};
use optics::{Color, Point};
use std::f64::consts::TAU;
use std::ops::{Add, Mul, Sub};

pub const UP: V = v(0.0, 1.0, 0.0);

/// A place, a direction or a color.
#[derive(Clone, Copy)]
pub struct V {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

pub const fn v(x: f64, y: f64, z: f64) -> V {
    V { x, y, z }
}

impl Add for V {
    type Output = V;

    fn add(self, other: V) -> V {
        v(self.x + other.x, self.y + other.y, self.z + other.z)
    }
}

impl Sub for V {
    type Output = V;

    fn sub(self, other: V) -> V {
        v(self.x - other.x, self.y - other.y, self.z - other.z)
    }
}

impl Mul<f64> for V {
    type Output = V;

    fn mul(self, k: f64) -> V {
        self.by(k, k, k)
    }
}

impl V {
    pub fn by(self, x: f64, y: f64, z: f64) -> V {
        v(self.x * x, self.y * y, self.z * z)
    }

    pub fn dot(self, other: V) -> f64 {
        self.x * other.x + self.y * other.y + self.z * other.z
    }

    pub fn cross(self, other: V) -> V {
        let V { x, y, z } = other;
        v(
            self.y * z - self.z * y,
            self.z * x - self.x * z,
            self.x * y - self.y * x,
        )
    }

    pub fn length(self) -> f64 {
        self.dot(self).sqrt()
    }

    /// Zero stays zero.
    pub fn unit(self) -> V {
        self * (1.0 / (self.length() + 1e-30))
    }

    pub fn mix(self, other: V, share: f64) -> V {
        self + (other - self) * share
