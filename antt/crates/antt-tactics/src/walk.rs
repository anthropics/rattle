// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places of a goal, for `rw` and `simp` (s4 §4.13, "Where it looks"). One walk goes over a value and its type, visits each place,
//! asks a `Seeker` about it, and writes the goal anew along the ways to what has changed.

mod cube;
mod eta;
mod left;
mod parts;
mod round;
mod spine;
mod told;
mod visit;

pub use round::{round, settled};
pub(crate) use told::Step;
pub(crate) use visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Seeker, Seen, Walk};

use crate::{Res, Tc};
use antt_values::{Cx, DefId, Kind, Set, Subst, Tag, Tm, Val};

/// The type of a value, as far as it is in hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    /// the value is a type, and is visited as one
    Type,
    Of(Val),
    Unknown,
}

impl Ty {
    /// `Unknown` for `NONE`.
    pub(crate) fn known(ty: Val) -> Ty {
        ty.some().map_or(Ty::Unknown, Ty::Of)
    }

    /// The type in `Of`, else `NONE`.
    pub(crate) fn val(self) -> Val {
        if let Ty::Of(ty) = self { ty } else { Val::NONE }
    }
}

/// Names a place by a hash of the numbers of the parts that lead to it from the goal. Two rounds over one goal under one [`How`] name
/// each place alike, which lets `simp` have a place left alone the second time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Way(u64);

impl Way {
    /// The goal itself.
    pub const ROOT: Way = Way(0);

    /// Part number `part` of this place.
    pub fn further(self, part: u32) -> Way {
        let mixed =
            (self.0.rotate_left(29) ^ (u64::from(part) + 1)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        Way(mixed ^ mixed >> 31)
    }
}

/// A place as a round puts it to [`Rules::at`]. Nothing inside it has been replaced in this round.
#[derive(Clone, Copy)]
pub struct Here {
    /// that of the round, under the binders and faces on the way to the place
    pub cx: Cx,
    /// the value with its calls folded, and its type
    pub v: Val,
    pub ty: Val,
    /// set for a function part, a head with only some of its arguments: `true` if dimensions come next, `false` if a term does
    pub part: Option<bool>,
    /// `v` is a call that waits, under no eliminator; of a function part, its head is a definition or an axiom
    pub stuck_call: bool,
    /// 0 unless the place lies under a face
    pub face: u32,
    /// the substitution that solves the faces around the place
    pub under: Subst,
    pub way: Way,
    /// look-ups are barred here, by [`How::not_inside`]
    pub inside: bool,
}
