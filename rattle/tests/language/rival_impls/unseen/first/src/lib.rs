// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls at a private type, and two impls that only a bound keeps apart.

use std::collections::{LinkedList, VecDeque};
use std::ops::{Range, ShlAssign, Sub};

struct Soot;

pub trait Stains<Surface> {}

impl<Surface> Stains<Surface> for LinkedList<Soot> {}

pub struct Tray<Contents>(pub Contents);

impl<Brush> Sub<Brush> for Tray<Soot> {
    type Output = Tray<()>;

    fn sub(self, _brush: Brush) -> Tray<()> {
        Tray(())
    }
}

impl<Brush> Sub<Brush> for Box<Tray<Soot>> {
    type Output = Box<Tray<()>>;

    fn sub(self, _brush: Brush) -> Box<Tray<()>> {
        Box::new(Tray(()))
    }
}

pub trait Firing {
    type Heat: Copy;

    fn peak(&self) -> Self::Heat;
}

impl<Heat: Copy> Firing for Range<Heat> {
    type Heat = Heat;
