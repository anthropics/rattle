





































                .clone(),
                .or_else(|| self.changed.get(&(key, p.cx.depth.into())))?
                // (a round offers a type that is an argument, and not one at `Ty::Type`)
                _ => Ty::Type,
                all.push(d);
                id: 0,
                Order::Round => Ty::Of(Val::NONE),
                outer: 0,
                return Ok(None);
                under: Subst::ID,
            && let Some(new) = self.asks(tc, p, v, Is::Whole)?
            .extend(opened.then(|| (shown.through.clone(), shown.through.len())));
            .or_else(|| (met.iter()).find(|&&it| tc.m.conv_ty(cx.depth as usize, it, ty)));
            _ => w.face.outer,
            around: Vec::new(),
            began: 0,
            blind: Set::default(),
            cases,
            changed: Map::default(),
            count,
            count: 0,
            cx,
            cx,
            exposed: Vec::new(),
            face: Face {
            faces: 0,
            false => new.map(|_| p.cx.depth.into()),
            false => Ok(body),
            false => tc.m.quote_at(cx, v, ty.val()),
            false if matches!(self.met.get(&key), Some(Met::Changed)) => Some(p.cx.depth.into()),
            guesses: false,
            id,
            if !(S::TRIES_UNTYPED && is == Is::Whole) {
            if !all.contains(&d) {
            inside: false,
            kept: Vec::new(),
            limit(Limit::Nesting)
            marks,
            marks: 0,
            met.push(ty);
            met: Map::default(),
            Met::Changed => (self.changed.get(&(key, p.cx.env.list.0)))
            Met::Unchanged(seen) => seen.clone(),
            names: Vec::new(),
            nested: 0,
            new => Ok(new),
            new,
            nodes: Map::default(),
            None if S::ORDER == Order::Round => self.asks(tc, p, v, Is::Whole),
            opened: false,
            Order::Round => w.face.id,
            outer: if bears { id } else { outer.outer },
            own,
            plain,
            reading,
            return Ok(new);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Some(new));
            return tc.mk(Node::Star);
            return ty;
            return work(self, tc, cx);
            return;
            role => role,
            role,
            role,
            Role::Waited if S::ORDER == Order::Round => Role::Plain,
            s,
            S::took(self, p.v, tc.steps() - began);
            S::took(self, p.v, tc.steps() - began);
            S::took(self, v, tc.steps() - self.began);
            self.changed.insert((key, at), seen);
            self.met.insert(key, Met::Changed);
            self.met.insert(key, Met::Unchanged(seen));
            self.through.pop();
            self.untyped += 1;
            self.unwritten = true;
            skipped: Vec::new(),
            start,
            stop: false,
            tc.m.deeper();
            tc.m.holds_beside(size_of::<((Val, Val), Vec<Val>, Val)>());
            tc.spend(1);
            through: Vec::new(),
            trail: Vec::new(),
            true => Err(super::cube::lacks_its_type(tc)),
            true => self.written.of(tc, cx, (v, ty.val()), How::Folded),
            true => Some(p.cx.env.list.0),
            ty
            ty => ty,
            ty,
            ty,
            Ty::Of(_) if typed_by_itself(tc, v) => match S::ORDER {
            Ty::Of(_) if v.tag() == Tag::Lam && !S::reads_functions_alike(self) => p.ty,
            Ty::Of(ty) => Ty::Of(self.type_met(tc, p.cx, (v, ty))),
            types: Map::default(),
            under,
            untyped: 0,
            unwritten: false,
            v = tc.fold(v);
            v,
            v: goal,
            way,
            way,
            written: Written::default(),
            || (tc.m.entries(s)).any(|(x, to)| x < root || to == Val::TOP);
            }
            }
            },
            },
        &mut self,
        &mut self,
        (before, gauge): ((u64, u8), S::Gauge),
        (cx, s): (Cx, Subst),
        (shown.kept.into_iter()).for_each(|d| once(&mut self.kept, d));
        (shown.through.iter()).for_each(|&d| once(&mut self.exposed, d));
        (v, ty, S::face(self), role)
        // (a context's word and a depth cannot be mistaken: the word is 0 at depth 0, and else far above any depth)
        // (a few forms of the cube have no term without their types)
        // (an elimination of what was put off, a coercion for one, is written as it computes)
        _ => tc.whole_at(&way, 0),
        _s: Subst,
        before: Self::Gauge,
        done
        false
        false
        false
        false
        false
        if !self.stop {
        if let Some(at) = at {
        if let Some(new) = self.recalled(tc, p, key) {
        if new.is_none() {
        if opened {
        if p.ty == Ty::Unknown {
        if passes {
        if s == Subst::ID {
        if S::is_quiet(self, tc, p, v) {
        if S::ORDER != Order::Round
        if S::ORDER == Order::Round {
        if self.guesses && tc.m.read_at(&Ren::own(cx), v, ty.val(), cx.depth).is_err() {
        if self.nested > NESTING {
        if self.passes_by(tc, p.cx, p.v) {
        if self.stop {
        if self.stop {
        if self.stop || S::passes_by_at(self, tc, p) {
        if shown.call.is_none() && matches!(p.ty, Ty::Of(ty) if has_one_element(tc, ty)) {
        if v.tag() <= Tag::Con0 {
        if v.tag() == Tag::Flex && tc.m.principal_of(v).tag() == Tag::Cell {
        key: Key,
        known.copied().unwrap_or_else(|| {
        let (cx, ty, way, role) = (self.start, Ty::Type, Way::ROOT, Role::Plain);
        let (cx, way, role) = (self.cx, self.way.further(k as u32), Role::Plain);
        let (outer, id, root) = (self.face, self.faces, self.start.depth);
        let at = match S::holds_there_alone(&seen.own) {
        let bears = tc.m.held_by(s) != Held::NONE
        let before = (self.count, std::mem::take(&mut self.marks));
        let began = self.began;
        let body = self.visit(tc, &root)?;
        let count = self.count - before.0;
        let cx = tc.m.under(cx, s);
        let done = S::under(self, tc, s, |w, tc| work(w, tc, cx));
        let gauge = S::gauge(self, tc);
        let has_one_element = |tc: &mut Tc, ty| tc.m.only_element(p.cx.depth, ty).is_some();
        let kept = (!self.stop).then(|| S::keeps(self, tc, p, gauge, new));
        let key = self.key(tc, p, v);
        let known = (met.iter().find(|&&it| it == ty))
        let marks = self.marks;
        let met = self.types.entry((v, cx.env.list)).or_default();
        let new = S::anew(self, tc, p, v)?;
        let new = self.inside_of(tc, p, v)?;
        let new = self.parts(tc, p, &shown)?;
        let new = self.visit(tc, p)?;
        let once = |all: &mut Vec<DefId>, d: DefId| {
        let opened = !shown.through.is_empty();
        let outer = self.opened;
        let passes = S::passes_by(self, tc, cx, v);
        let role = match p.role {
        let root = Place {
        let seen = match self.met.get(&key)? {
        let seen = Seen {
        let shown = S::shown(self, tc, v)?;
        let Some(own) = kept.flatten() else { return };
        let t = self.keep(tc, cx, v, ty);
        let ty = match p.ty {
        let ty = tc.m.open(ty);
        let under = tc.m.compose(outer.under, s);
        let v = folded(tc, p.v);
        match new {
        match self.plain {
        match self.unwritten {
        match Self::ORDER {
        new.unwrap_or_else(|| self.keep_place(tc, p.cx, p.v, p.ty))
        new: Option<Tm>,
        new: Option<Tm>,
        None
        Ok(())
        Ok(new)
        Ok(new)
        Ok(new)
        Ok(tc.shown(v, w.reading))
        p: &Place,
        p: &Place,
        passes
        Place {
        Place { cx, ..self }
        return v;
        S::again(self, tc, p, &seen).then_some(())?;
        S::at(self, tc, p, v, is)
        S::leaves(self, tc, cx, v, t);
        self.began = tc.steps();
        self.count = self.count.saturating_add(seen.count);
        self.enter(tc, p)
        self.face = Face {
        self.face = outer;
        self.faces += 1;
        self.guesses |= p.ty == Ty::Unknown;
        self.marks |= before.1;
        self.marks |= MAY_HIDE * u8::from(shown.may_hide);
        self.marks |= seen.marks;
        self.names.push(name);
        self.names.truncate((cx.depth - self.start.depth) as usize);
        self.nested += 1;
        self.nested -= 1;
        self.notes(&shown);
        self.opened = outer;
        self.opened |= shown.opened && self.reading.computed;
        self.part(k, v, Ty::Type).within(cx)
        self.remember(tc, p, key, (before, gauge), new);
        self.through
        self.trail.pop();
        self.trail.push(step);
        self.untyped += u32::from(p.ty == Ty::Unknown);
        Self::passes_by(w, tc, cx, v)
        Some(end) if way.calls.is_empty() => end,
        Some(seen.new)
        t
        tc.m.assume(cx, ty)
        tc.m.deeper();
        tc.m.holds_beside(size_of::<(Key, Met<S::Kept>)>() * 2);
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.tick();
        tc.ways.anew();
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        w.anew(tc, p, v)
        w: &mut Walk<'x, Self>,
        w: &mut Walk<Self>,
        Walk {
        work(w, tc)
        work: impl FnOnce(&mut Self, &mut Tc, Cx) -> T,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
        {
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
        } else {
        })
        };
        };
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Option<Self::Kept>;
    ) -> T {
    ) -> T {
    ) {
    /// (of each list so many)
    /// [`crate::motive::Target::plain`]
    /// `PASSED_CASES` and `MAY_HIDE`
    /// `work` in the context under the face that `s` solves.
    /// `work`, under the face that `s` solves; `w.face` has it already.
    /// A changed term has come to stand under a projection or an eliminator.
    /// a field of a stuck record, which η shows
    /// A function is met again at a type that converts, as other values are. As a rule it is not: two such types can read its body differently.
    /// a head with some of its frames, by what comes next: an argument, dimensions, a projection or an eliminator
    /// a new number each time a face is entered; 0 under no face
    /// A number for the faces around, as far as they bear on a visit: visits under different numbers are remembered apart.
    /// a place of unknown type was entered, so a value may lack the type that it needs to be written
    /// a V type's equivalence, which is visited without its type; it carries the left type for `Map`
    /// A visit that left the value unchanged has taken so many steps.
    /// a whole place of unknown type is put to `at` too
    /// An earlier walk has shown that nothing changes in the value.
    /// an introduction that comes to be eliminated is projected or annotated
    /// As `passes_by`, of a head with some of its frames and of a field that η shows.
    /// as it was given: perhaps not yet computed
    /// for a search, as in [`crate::motive::Found`]
    /// from the inside out: `b`, `a`, `f`, `f a`, and `f a b` if none of these has changed
    /// from the outside in: `f a b`, `b`, `f a`, `a`, `f`
    /// from the outside in: `f a b`, `f a`, `f`, `a`, `b`
    /// how many places were replaced; a shared value counts at each of its places
    /// In which fields of stuck records to look; `None`: in none.
    /// it fixes a dimension of that context, or takes a cofibration or a symbol to hold. 0 if there is none.
    /// its state before a value is visited, and what it keeps of the visit
    /// nothing in it changes, wherever it stands
    /// nothing more is visited
    /// one did lack it
    /// One more variable, by this name, which replaces the names left from earlier places at this depth and beyond.
    /// Part number `k` of a type, itself a type, in the context `cx`.
    /// Part number `k`, in the same context.
    /// Puts the place to the seeker. One of unknown type is counted, and put only under `TRIES_UNTYPED`.
    /// see `Walk::changed`: a new term holds at its depth alone, and some visits in their context alone
    /// The `id` of the innermost face that can change what comes from the walk's first context, as the term that is sought does:
    /// The cases of an eliminator have changed to this.
    /// the computed reading has opened a call on the way to the place in hand
    /// the context in which the walk began
    /// the first field of an equivalence, a function: the left type is the type of its variable
    /// The first type at which the value was met in this context that converts with `ty`.
    /// The form whose parts are visited.
    /// The goal, rebuilt; none if nothing in it has changed. Refused if a part that stays has no term for want of its type.
    /// the memo of `is_too_large`
    /// the motives and cases of stuck eliminators are places
    /// The place is put to the seeker and its parts are visited, in the seeker's order. Once one has given a term, the other is left out.
    /// the place lies within an argument in `⦃ ⦄`, for a seeker that cares (`goes_inside`)
    /// the places of unknown type; a value that is met again adds its own place, not those inside it
    /// The same of the value of a place; the seeker is told.
    /// The same, once its type is in hand.
    /// the steps when the last place was entered
    /// the stuck calls in whose arguments the place lies, the innermost last
    /// The term of a place: what it has become, or else what it was.
    /// The term of a value that is left alone.
    /// the types at which a value was met in a context, no two of which convert
    /// The value need not be looked at. It is asked before anything is computed.
    /// The value of a place is left alone, and written as this term.
    /// The visit holds in the context of its place alone.
    /// The visit of a part, which lies one step further.
    /// The visit of a place that is not passed by.
    /// The visit of a value that is new to the walk.
    /// the way to the place in hand, the definitions that were opened on it, and the names of the variables that it binds
    /// variables that have a type but give none to a spine that they head: its arguments are of unknown type
    /// Visits the parts of the form that is shown. At a type that η leaves one element, only a call has parts to visit.
    /// what all of them together put for dimensions
    /// what an eliminator, a projection or a stuck form of the cube waits on: η shows no field of it
    /// what it added to the walk's `count` and `marks`
    /// What replaces the place, whose value is `v`. `w.count` is the seeker's to raise.
    /// What the caller is told of a form that was shown.
    /// what the seeker keeps
    /// What to remember of the visit that began at `before`; `None` if it holds of this place alone. It is not asked once the walk has stopped.
    /// Whether `inside` is set within argument `k` of this head, one of the first 64.
    /// Whether a head with some of its frames is to be put to `at`. It is asked before the value and its type are made.
    /// Whether an earlier visit of the value serves here. If so, the seeker repeats what that visit did to its state; the walk sees to its own counts.
    /// Whether the place needs no look. It is charged as any visit is, look or none, since callers stop at counts of steps.
    Applied,
    AtDimensions,
    began: u64,
    Changed,
    changed: Map<(Key, u64), Seen<S::Kept>>,
    const ANNOTATES: bool = true;
    const ORDER: Order;
    const TRIES_UNTYPED: bool = false;
    Eliminated,
    Equivalence(Val),
    faces: u32,
    Field,
    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Self::Kept>) -> bool;
    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>>;
    fn ends(_: &mut Walk<Self>, _: &mut Tc) -> Option<Rc<Ends>> {
    fn face(w: &Walk<Self>) -> u32 {
    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Self::Gauge;
    fn goes_inside(_: &mut Walk<Self>, _: &mut Tc, _head: Val, _k: usize) -> bool {
    fn holds_there_alone(_: &Self::Kept) -> bool {
    fn is_quiet(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: Val) -> bool {
    fn is_waited_on(_: &mut Walk<Self>, _: Tm) {}
    fn keeps(
    fn key(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Key {
    fn leaves(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val, _: Tm) {}
    fn notes(&mut self, shown: &Shown) {
    fn passes_a_front_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool {
    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool;
    fn passes_by_at(_: &mut Walk<Self>, _: &mut Tc, _: &Place) -> bool {
    fn reads_functions_alike(_: &Walk<Self>) -> bool {
    fn recalled(&mut self, tc: &mut Tc, p: &Place, key: Key) -> Option<Option<Tm>> {
    fn remember(
    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
    fn took(_: &mut Walk<Self>, _: Val, _steps: u64) {}
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool;
    fn type_met(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Val, Val)) -> Val {
    fn under<'x, T>(
    fn writes_cases(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Tm) -> Res {
    guesses: bool,
    if !v.waits() {
    let v = tc.m.open(v);
    let way = tc.way(v, 0);
    Map(Val),
    match way.end {
    met: Map<Key, Met<S::Kept>>,
    nested: u32,
    Pattern,
    Plain,
    Projected,
    pub around: Vec<DefId>,
    pub blind: Set<Val>,
    pub cases: bool,
    pub count: u64,
    pub count: u64,
    pub cx: Cx,
    pub exposed: Vec<DefId>,
    pub face: Face,
    pub fn anew(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    pub fn asks(&mut self, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
    pub fn bind(&mut self, tc: &mut Tc, cx: Cx, name: Name, ty: Val) -> (Cx, Val) {
    pub fn enter(&mut self, tc: &mut Tc, p: &Place) -> Res<Option<Tm>> {
    pub fn former(&self, k: usize, cx: Cx, v: Val) -> Place {
    pub fn inside_of(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    pub fn keep(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Ty) -> Tm {
    pub fn keep_place(&mut self, tc: &mut Tc, cx: Cx, mut v: Val, ty: Ty) -> Tm {
    pub fn new(s: S, start: Cx, reading: Reading<'x>, (cases, plain): (bool, bool)) -> Self {
    pub fn over(&mut self, tc: &mut Tc, goal: Val) -> Res<Option<Tm>> {
    pub fn part(&mut self, tc: &mut Tc, step: Step, p: &Place) -> Res<Option<Tm>> {
    pub fn part(&self, k: usize, v: Val, ty: Ty) -> Place {
    pub fn passes_by(&mut self, tc: &mut Tc, cx: Cx, v: Val) -> bool {
    pub fn term(&mut self, tc: &mut Tc, p: &Place, new: Option<Tm>) -> Tm {
    pub fn under<T>(
    pub fn visit(&mut self, tc: &mut Tc, p: &Place) -> Res<Option<Tm>> {
    pub fn within(self, cx: Cx) -> Place {
    pub id: u32,
    pub inside: bool,
    pub kept: Vec<DefId>,
    pub marks: u8,
    pub marks: u8,
    pub names: Vec<Name>,
    pub new: Option<Tm>,
    pub opened: bool,
    pub outer: u32,
    pub own: K,
    pub plain: bool,
    pub reading: Reading<'x>,
    pub role: Role,
    pub s: S,
    pub skipped: Vec<Part>,
    pub start: Cx,
    pub stop: bool,
    pub through: Vec<(Rc<[DefId]>, usize)>,
    pub trail: Vec<Step>,
    pub ty: Ty,
    pub under: Subst,
    pub untyped: u32,
    pub v: Val,
    pub way: Way,
    pub written: Written,
    pub(super) nodes: Map<(Tm, u32), u64>,
    Round,
    Term,
    type Gauge: Copy;
    type Kept: Clone;
    types: Map<(Val, Val), Vec<Val>>,
    Unchanged(Seen<K>),
    unwritten: bool,
    Waited,
    Whole,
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
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The visit of one place: what is asked of the seeker, in which order, and what is remembered of a value that stands at several places.
/// A mark of what a reading has left out: the cases of a stuck eliminator.
/// A value in a goal, with what surrounds it.
/// As `Tc::fold`, but by `Tc::way`, whose steps are paid once for each value.
/// As what a place is put to the seeker.
/// How deep places may nest; past this the walk ends at `Limit::Nesting`.
/// In which order a value and its parts are met. Proofs turn on it: the first place that fits decides a lemma's arguments.
/// One walk over one goal.
/// The faces around the place in hand.
/// The same: what a call that stayed folded computes to.
/// Under what a visit is remembered: the value, and its type, the faces and the role as far as the visit turns on them.
/// What a walk is made for: it says what is passed by, what replaces a place, and when an earlier visit serves again.
/// What is remembered of a value.
/// What the surroundings make of a place.
/// What the visit of a value came to.
const NESTING: u32 = 305_000;
enum Met<K> {
impl Place {
impl<'x, S: Seeker> Walk<'x, S> {
pub(crate) const MAY_HIDE: u8 = 2;
pub(crate) const PASSED_CASES: u8 = 1;
pub(crate) enum Is {
pub(crate) enum Order {
pub(crate) enum Role {
pub(crate) struct Face {
pub(crate) struct Place {
pub(crate) struct Seen<K> {
pub(crate) struct Walk<'x, S: Seeker> {
pub(crate) trait Seeker: Sized {
pub(super) fn folded(tc: &mut Tc, v: Val) -> Val {
type Key = (Val, Ty, u32, Role);
use antt_values::limit::{Limit, limit};
use antt_values::{Cx, DefId, Held, Map, Name, Node, Ren, Set, Subst, Tag, Tm, Val};
use crate::calls::{Reading, Shown};
use crate::matcher::Ends;
use crate::no::Part;
use crate::written::{How, Written};
use crate::{Res, Tc};
use std::rc::Rc;
use super::told::Step;
use super::{Ty, Way, typed_by_itself};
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
