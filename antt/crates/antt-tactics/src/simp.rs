// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp` (s4 §4.13): rewriting by all the equations of a list until none applies.
//!
//! A *round* rewrites all *places* at which an equation is a step, and *stands* once its evidence is typed: a line of types
//! (`places`, `alone`), or a function (`iff`). One engine (`rounds`) makes the rounds of the call's attempts (`call`), of side
//! conditions, and of `search`.

mod alone;
pub mod apply;
mod call;
mod loops;
mod places;
pub mod rounds;
mod told;

pub use call::simp;
pub use rounds::Rounds;
pub use told::Told;

use crate::added::*;
use crate::no::{Class, Part};
use crate::rules::{FITS, HEIGHT};
use crate::written::Written;
use crate::{No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Tm, Val};

/// What all rounds over one `Rules` remember.
#[derive(Default)]
pub struct Kept {
    /// the written forms of values
    pub written: Written,
    /// a count that rises whenever an answer may turn on the context's hypotheses
    pub asked: u64,
    /// moves at every fit, look-up or reuse that might serve another time
    stirred: u64,
    /// how many instances were no step, or not smaller
    no_steps: u64,
    /// A late stage has passed its share of steps and the next has begun. Rounds that end so undo their late stages.
    overrun: bool,
    places: places::Kept,
}

impl Kept {
    pub fn forget_the_equations(&mut self) {
        self.places = Default::default();
    }
}

/// Fits that take a stuck term for the record of its fields.
#[derive(Default)]
pub struct ByEta {
