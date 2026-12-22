












            to.push(it);
        (self.refl(self.cx, left)).ok_or_else(|| not_closed(self, tactic, left))
        .with("@vain", vain)
        .with("left", Part::says(tc.cx, left))
        .with("tactic", Part::Word(tactic))
        false => ("Depth", HEIGHT.into()),
        false => Part::Val(tc.cx, left),
        if !to.contains(&it) {
        self.places = Default::default();
        true => ("Count", tc.more(FITS.into())),
        true => Part::Absent,
        }
    /// a count that rises whenever an answer may turn on the context's hypotheses
    /// A late stage has passed its share of steps and the next has begun. Rounds that end so undo their late stages.
    /// how many instances were no step, or not smaller
    /// moves at every fit, look-up or reuse that might serve another time
    /// one was passed over for that
    /// Proves what `tactic` has left of the call's goal by the constant path.
    /// the written forms of values
    /// they do not count
    add_new(&mut found, all);
    fn closed(&mut self, tactic: &'static str, left: Val) -> Res<Tm> {
    fn closed(&mut self, tactic: &'static str, left: Val) -> Res<Tm>;
    for it in more {
    found
    let (form, most) = match count {
    let code = "tactic-leaves-no-path-to-close";
    let mut found = Vec::new();
    let vain = match tc.stands.tried {
    No::new(Kind::NoProofFound, Class::NothingFound, code, tc.at)
    no_steps: u64,
    overrun: bool,
    Part::Form(form, vec![("most", Part::Number(most.into()))])
    places: places::Kept,
    pub asked: u64,
    pub fn forget_the_equations(&mut self) {
    pub held_back: bool,
    pub wanted: bool,
    pub written: Written,
    stirred: u64,
    }
    }
    }
    };
    };
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`places`, `alone`), or a function (`iff`). One engine (`rounds`) makes the rounds of the call's attempts (`call`), of side
//! `simp` (s4 §4.13): rewriting by all the equations of a list until none applies.
//! A *round* rewrites all *places* at which an equation is a step, and *stands* once its evidence is typed: a line of types
//! conditions, and of `search`.
/// Appends those that are not there yet.
/// Fits that take a stuck term for the record of its fields.
/// The bound that the search for a side condition has met, as a finding's `BoundMet`: the `count` of fits, or the depth.
/// The first of each.
/// What all rounds over one `Rules` remember.
fn add_new<T: PartialEq>(to: &mut Vec<T>, more: impl IntoIterator<Item = T>) {
fn not_closed(tc: &Tc, tactic: &'static str, left: Val) -> Box<No> {
impl Closes for Tc<'_, '_> {
impl Kept {
mod alone;
mod call;
mod loops;
mod places;
mod told;
pub fn bounds(tc: &Tc, count: bool) -> Part {
pub fn once<T: PartialEq>(all: impl IntoIterator<Item = T>) -> Vec<T> {
pub mod apply;
pub mod rounds;
pub struct ByEta {
pub struct Kept {
pub trait Closes {
pub use call::simp;
pub use rounds::Rounds;
pub use told::Told;
use antt_tree::finding::Kind;
use antt_values::{Tm, Val};
use crate::added::*;
use crate::no::{Class, Part};
use crate::rules::{FITS, HEIGHT};
use crate::written::Written;
use crate::{No, Res, Tc};
}
}
}
}
}
}
}
}
}
