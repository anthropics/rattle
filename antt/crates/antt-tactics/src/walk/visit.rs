// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The visit of one place: what is asked of the seeker, in which order, and what is remembered of a value that stands at several places.

use super::told::Step;
use super::{Ty, Way, typed_by_itself};
use crate::calls::{Reading, Shown};
use crate::matcher::Ends;
use crate::no::Part;
use crate::written::{How, Written};
use crate::{Res, Tc};
use antt_values::limit::{Limit, limit};
use antt_values::{Cx, DefId, Held, Map, Name, Node, Ren, Set, Subst, Tag, Tm, Val};
use std::rc::Rc;

/// How deep places may nest; past this the walk ends at `Limit::Nesting`.
const NESTING: u32 = 305_000;

/// In which order a value and its parts are met. Proofs turn on it: the first place that fits decides a lemma's arguments.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Order {
    /// from the outside in: `f a b`, `f a`, `f`, `a`, `b`
    Pattern,
    /// from the outside in: `f a b`, `b`, `f a`, `a`, `f`
    Term,
    /// from the inside out: `b`, `a`, `f`, `f a`, and `f a b` if none of these has changed
    Round,
}

/// What the surroundings make of a place.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Role {
    Plain,
    /// what an eliminator, a projection or a stuck form of the cube waits on: η shows no field of it
    Waited,
    /// a V type's equivalence, which is visited without its type; it carries the left type for `Map`
    Equivalence(Val),
    /// the first field of an equivalence, a function: the left type is the type of its variable
    Map(Val),
}

/// A value in a goal, with what surrounds it.
#[derive(Clone, Copy)]
pub(crate) struct Place {
    pub cx: Cx,
    /// as it was given: perhaps not yet computed
    pub v: Val,
    pub ty: Ty,
    pub way: Way,
    pub role: Role,
}

impl Place {
    /// Part number `k`, in the same context.
    pub fn part(&self, k: usize, v: Val, ty: Ty) -> Place {
        let (cx, way, role) = (self.cx, self.way.further(k as u32), Role::Plain);
        Place {
            cx,
            v,
            ty,
            way,
            role,
        }
    }

    /// Part number `k` of a type, itself a type, in the context `cx`.
    pub fn former(&self, k: usize, cx: Cx, v: Val) -> Place {
        self.part(k, v, Ty::Type).within(cx)
    }

    pub fn within(self, cx: Cx) -> Place {
        Place { cx, ..self }
    }
}

/// As what a place is put to the seeker.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Is {
    Whole,
    /// a head with some of its frames, by what comes next: an argument, dimensions, a projection or an eliminator
    Applied,
    AtDimensions,
    Projected,
    Eliminated,
    /// a field of a stuck record, which η shows
    Field,
}

/// The faces around the place in hand.
#[derive(Clone, Copy)]
pub(crate) struct Face {
    /// a new number each time a face is entered; 0 under no face
    pub id: u32,
    /// The `id` of the innermost face that can change what comes from the walk's first context, as the term that is sought does:
    /// it fixes a dimension of that context, or takes a cofibration or a symbol to hold. 0 if there is none.
    pub outer: u32,
    /// what all of them together put for dimensions
    pub under: Subst,
}

/// A mark of what a reading has left out: the cases of a stuck eliminator.
pub(crate) const PASSED_CASES: u8 = 1;
/// The same: what a call that stayed folded computes to.
pub(crate) const MAY_HIDE: u8 = 2;

/// What the visit of a value came to.
#[derive(Clone)]
pub(crate) struct Seen<K> {
    pub new: Option<Tm>,
    /// what it added to the walk's `count` and `marks`
    pub count: u64,
    pub marks: u8,
    /// what the seeker keeps
    pub own: K,
}

/// Under what a visit is remembered: the value, and its type, the faces and the role as far as the visit turns on them.
type Key = (Val, Ty, u32, Role);

/// What is remembered of a value.
enum Met<K> {
    /// nothing in it changes, wherever it stands
    Unchanged(Seen<K>),
    /// see `Walk::changed`: a new term holds at its depth alone, and some visits in their context alone
    Changed,
}

/// As `Tc::fold`, but by `Tc::way`, whose steps are paid once for each value.
pub(super) fn folded(tc: &mut Tc, v: Val) -> Val {
    let v = tc.m.open(v);
    if !v.waits() {
        return v;
    }
    let way = tc.way(v, 0);
    match way.end {
        Some(end) if way.calls.is_empty() => end,
        _ => tc.whole_at(&way, 0),
    }
}

/// What a walk is made for: it says what is passed by, what replaces a place, and when an earlier visit serves again.
pub(crate) trait Seeker: Sized {
    const ORDER: Order;
    /// a whole place of unknown type is put to `at` too
    const TRIES_UNTYPED: bool = false;
    /// an introduction that comes to be eliminated is projected or annotated
    const ANNOTATES: bool = true;
    /// its state before a value is visited, and what it keeps of the visit
    type Gauge: Copy;
    type Kept: Clone;

    /// The value need not be looked at. It is asked before anything is computed.
    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool;
    /// The same, once its type is in hand.
    fn passes_by_at(_: &mut Walk<Self>, _: &mut Tc, _: &Place) -> bool {
        false
    }
    /// As `passes_by`, of a head with some of its frames and of a field that η shows.
    fn passes_a_front_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool {
        Self::passes_by(w, tc, cx, v)
    }
    /// What replaces the place, whose value is `v`. `w.count` is the seeker's to raise.
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>>;
    /// Whether a head with some of its frames is to be put to `at`. It is asked before the value and its type are made.
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool;
    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Self::Gauge;
    /// What to remember of the visit that began at `before`; `None` if it holds of this place alone. It is not asked once the walk has stopped.
    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
        before: Self::Gauge,
        new: Option<Tm>,
    ) -> Option<Self::Kept>;
    /// Whether an earlier visit of the value serves here. If so, the seeker repeats what that visit did to its state; the walk sees to its own counts.
    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Self::Kept>) -> bool;
    /// The visit holds in the context of its place alone.
    fn holds_there_alone(_: &Self::Kept) -> bool {
        false
    }
    /// An earlier walk has shown that nothing changes in the value.
    fn is_quiet(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: Val) -> bool {
        false
    }
    /// A function is met again at a type that converts, as other values are. As a rule it is not: two such types can read its body differently.
    fn reads_functions_alike(_: &Walk<Self>) -> bool {
        false
    }
    /// The visit of a value that is new to the walk.
    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        w.anew(tc, p, v)
    }
    /// The form whose parts are visited.
    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
        Ok(tc.shown(v, w.reading))
    }
    /// `work`, under the face that `s` solves; `w.face` has it already.
    fn under<'x, T>(
        w: &mut Walk<'x, Self>,
        tc: &mut Tc,
        _s: Subst,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
    ) -> T {
        work(w, tc)
    }
    /// In which fields of stuck records to look; `None`: in none.
    fn ends(_: &mut Walk<Self>, _: &mut Tc) -> Option<Rc<Ends>> {
        None
    }
    /// A visit that left the value unchanged has taken so many steps.
    fn took(_: &mut Walk<Self>, _: Val, _steps: u64) {}
    /// The value of a place is left alone, and written as this term.
    fn leaves(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val, _: Tm) {}
    /// The cases of an eliminator have changed to this.
    fn writes_cases(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Tm) -> Res {
        Ok(())
    }
    /// A number for the faces around, as far as they bear on a visit: visits under different numbers are remembered apart.
    fn face(w: &Walk<Self>) -> u32 {
        match Self::ORDER {
            Order::Round => w.face.id,
            _ => w.face.outer,
        }
    }
    /// A changed term has come to stand under a projection or an eliminator.
    fn is_waited_on(_: &mut Walk<Self>, _: Tm) {}
    /// Whether `inside` is set within argument `k` of this head, one of the first 64.
    fn goes_inside(_: &mut Walk<Self>, _: &mut Tc, _head: Val, _k: usize) -> bool {
        false
    }
}

/// One walk over one goal.
pub(crate) struct Walk<'x, S: Seeker> {
    pub s: S,
    pub reading: Reading<'x>,
    /// the motives and cases of stuck eliminators are places
    pub cases: bool,
    /// [`crate::motive::Target::plain`]
    pub plain: bool,
    /// the context in which the walk began
    pub start: Cx,
    pub face: Face,
    /// the place lies within an argument in `⦃ ⦄`, for a seeker that cares (`goes_inside`)
    pub inside: bool,
    /// the computed reading has opened a call on the way to the place in hand
    pub opened: bool,
    /// nothing more is visited
    pub stop: bool,
    /// how many places were replaced; a shared value counts at each of its places
    pub count: u64,
    /// the places of unknown type; a value that is met again adds its own place, not those inside it
    pub untyped: u32,
    /// `PASSED_CASES` and `MAY_HIDE`
    pub marks: u8,
    /// the way to the place in hand, the definitions that were opened on it, and the names of the variables that it binds
    pub trail: Vec<Step>,
    /// (of each list so many)
    pub through: Vec<(Rc<[DefId]>, usize)>,
    pub names: Vec<Name>,
    /// the stuck calls in whose arguments the place lies, the innermost last
    pub around: Vec<DefId>,
    /// for a search, as in [`crate::motive::Found`]
    pub exposed: Vec<DefId>,
    pub kept: Vec<DefId>,
    pub skipped: Vec<Part>,
    pub written: Written,
    /// variables that have a type but give none to a spine that they head: its arguments are of unknown type
    pub blind: Set<Val>,
    /// a place of unknown type was entered, so a value may lack the type that it needs to be written
    guesses: bool,
    /// one did lack it
    unwritten: bool,
    /// the steps when the last place was entered
    began: u64,
    nested: u32,
    faces: u32,
    /// the memo of `is_too_large`
    pub(super) nodes: Map<(Tm, u32), u64>,
    /// the types at which a value was met in a context, no two of which convert
    types: Map<(Val, Val), Vec<Val>>,
    met: Map<Key, Met<S::Kept>>,
    changed: Map<(Key, u64), Seen<S::Kept>>,
}

impl<'x, S: Seeker> Walk<'x, S> {
    pub fn new(s: S, start: Cx, reading: Reading<'x>, (cases, plain): (bool, bool)) -> Self {
        Walk {
            s,
            reading,
            cases,
            plain,
            start,
            face: Face {
                id: 0,
                outer: 0,
                under: Subst::ID,
            },
            inside: false,
            opened: false,
            stop: false,
            count: 0,
            untyped: 0,
            marks: 0,
            trail: Vec::new(),
            through: Vec::new(),
            names: Vec::new(),
            around: Vec::new(),
            exposed: Vec::new(),
            kept: Vec::new(),
            skipped: Vec::new(),
            written: Written::default(),
