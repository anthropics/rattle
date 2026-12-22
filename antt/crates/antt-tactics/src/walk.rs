
















                || matches!(kind, Cases | ElimPart | DataPart | RecordPart | PathConPart)
                || matches!(kind, FHCom | FCoe)
            (self.0.rotate_left(29) ^ (u64::from(part) + 1)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            matches!(kind, Data | Record | RecTy | Ext | Sub | V | HComType)
        if let Ty::Of(ty) = self { ty } else { Val::NONE }
        let mixed =
        ty.some().map_or(Ty::Unknown, Ty::Of)
        Way(mixed ^ mixed >> 31)
        || tc.m.kind_of(w).is_some_and(|kind| {
        || w.tag() == Tag::Pi
        })
    /// 0 unless the place lies under a face
    /// `fits`. So the counts do not turn on sharing.
    /// `Unknown` for `NONE`.
    /// `v` is a call that waits, under no eliminator; of a function part, its head is a definition or an axiom
    /// a call stayed that [`How::computed`] may open
    /// A counter that moves whenever an equation comes near to fitting.
    /// a shared value that gets replaced is offered anew at each of its places
    /// alone; the second is what is left of a side condition's allowance.
    /// any other call is opened only if a clause, or its own projection or path application, then goes through
    /// byte; `None` asks for one that still holds. Only the walk reads it.
    /// data. `simp` counts such places in `tc.matcher.lacked`; what was found there is reused only where look-ups are barred too.
    /// each place that got its changed term from an earlier one: its context, the term, its type
    /// From this count of steps on, [`Here::inside`] is set within the `⦃ ⦄` arguments of definitions and records, unless the goal may carry
    /// how many places were replaced, counted by the tree: more than [`Rules::at`] gave terms if a shared value was among them
    /// look-ups are barred here, by [`How::not_inside`]
    /// node, by which `simp` finds its answer again: it is never rebuilt or shifted, and serves other places at the same depth alone. Two
    /// Notes on values in which nothing stirred and nothing was frozen, so that a later round need not look at them again. `Some` files the
    /// Part number `part` of this place.
    /// past this count of steps the round gives up: it has no body, and sets `tc.matcher.cut_short`
    /// rounds with the same answers give one node.
    /// set for a function part, a head with only some of its arguments: `true` if dimensions come next, `false` if a term does
    /// that of the round, under the binders and faces on the way to the place
    /// the cases of a stuck eliminator were passed, so [`How::cases`] may find more
    /// the changed terms on which a projection or an eliminator now waits
    /// the computed reading: a call stays only while its own match waits, or while it is stuck under an elimination
    /// the definitions, `where` functions too, that the call's list names: their calls are always opened
    /// The goal itself.
    /// the motives and cases of stuck eliminators are places; never asked together with `held`
    /// the rebuilt goal, in the round's context and not yet checked; none if nothing was replaced or the round gave up
    /// the substitution that solves the faces around the place
    /// The term to put at the place, if an equation fits: a term of `here.cx` over the round's dimension. [`Round::body`] holds this same
    /// The type in `Of`, else `NONE`.
    /// the value is a type, and is visited as one
    /// the value with its calls folded, and its type
    /// The walk reuses what it found for a value earlier in the round, when the first counter went up or not, and the second went down by
    /// Two counters that show what a visit turned on. The first goes up when an answer rested on hypotheses, and so holds in its context
    /// Whether function parts with `part == Some(a_path)` are wanted. It is asked at each, since the answer may change during a round.
    /// Whether to leave this place alone; what lies inside it is still offered.
    fn again(&mut self, asked: bool, fits: u32);
    fn at(&mut self, tc: &mut Tc, here: &Here) -> Res<Option<Tm>>;
    fn counts(&self) -> (u64, u32);
    fn frozen(&self, way: Way) -> bool;
    fn quiet(&mut self, at: Quiet, note: Option<u8>) -> Option<u8>;
    fn stirred(&self) -> u64;
    fn tries_parts(&self, a_path: bool) -> bool;
    Of(Val),
    pub apart: bool,
    pub body: Option<Tm>,
    pub breaks_off_at: u64,
    pub cases: bool,
    pub computed: bool,
    pub const ROOT: Way = Way(0);
    pub cx: Cx,
    pub face: u32,
    pub fn further(self, part: u32) -> Way {
    pub held: bool,
    pub inside: bool,
    pub may_hide: bool,
    pub not_inside: Option<u64>,
    pub opened: &'x [DefId],
    pub part: Option<bool>,
    pub passed_cases: bool,
    pub places: u64,
    pub shared: Vec<(Cx, Tm, Val)>,
    pub stuck_call: bool,
    pub ty: Val,
    pub under: Subst,
    pub v: Val,
    pub waited_on: Set<Tm>,
    pub way: Way,
    pub(crate) fn known(ty: Val) -> Ty {
    pub(crate) fn val(self) -> Val {
    Type,
    Unknown,
    use Kind::*;
    w.neutral()
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! asks a `Seeker` about it, and writes the goal anew along the ways to what has changed.
//! The places of a goal, for `rw` and `simp` (s4 §4.13, "Where it looks"). One walk goes over a value and its type, visits each place,
/// A place as a round puts it to [`Rules::at`]. Nothing inside it has been replaced in this round.
/// around assume of the call's context (`NONE`: nothing); and a few bits for how the place is read.
/// compositions and coercions, and declared constants and eliminators that await arguments.
/// each place alike, which lets `simp` have a place left alone the second time.
/// Names a place by a hash of the numbers of the parts that lead to it from the goal. Two rounds over one goal under one [`How`] name
/// The outcome of a round.
/// The questions that the walk puts to the list of equations while it goes round.
/// The reading under which a round walks the goal.
/// The steps, or nodes, that each later and wider look may take (s4 §4.13).
/// The type of a value, as far as it is in hand.
/// What a note between rounds is filed under ([`Rules::quiet`]): the value; its type, or `Ty::Type` if it tells its own; what the faces
/// Whether `w` tells its own type or sort, so that none need be kept beside it. So do neutrals, type formers but for universes, formal
impl Ty {
impl Way {
mod cube;
mod eta;
mod left;
mod parts;
mod round;
mod spine;
mod told;
mod visit;
pub const IN_THE_CASES: u64 = 100_000;
pub enum Ty {
pub fn typed_by_itself(tc: &Tc, w: Val) -> bool {
pub struct Here {
pub struct How<'x> {
pub struct Round {
pub struct Way(u64);
pub trait Rules {
pub type Quiet = (Val, Ty, Val, u32);
pub use round::{round, settled};
pub(crate) use told::Step;
pub(crate) use visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Seeker, Seen, Walk};
use antt_values::{Cx, DefId, Kind, Set, Subst, Tag, Tm, Val};
use crate::{Res, Tc};
}
}
}
}
}
}
}
}
