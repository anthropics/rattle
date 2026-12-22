




























                            continue 'anew;
                        && let Some(its) = tc.type_in(at.cx, x)
                        asked.push(var.key);
                        b.doubtful |= more.is_none();
                        b.in_a_type = false;
                        b.in_a_type = true;
                        if more == Some(true) {
                        let more = tc.read_on(at.cx, vars, (var.ty, its), &mut b);
                        return None;
                        }
                    && tc.held_in_turn(at.cx, (x, of), known, true))
                    && tc.m.atoms_in(x).into_iter().all(|i| outer(tc, i));
                    // (an unchecked note that names a dimension or a face may have its type under the face alone)
                    b.waiting.push(var.key);
                    continue;
                    continue;
                    if !asked.contains(&var.key)
                    if face != 0 && rests && !self.infers(tc, there) {
                    let rests = there.flags() & ATOMS != 0;
                    return self.passes_over(tc, (var.key, there));
                    self.holds_outside(tc, (own, there), &held_outside, &b)?;
                    {
                    }
                    }
                *own = Some(Rc::new(b.clone()));
                a,
                continue;
                ends,
                face,
                held.push((var.key, x));
                held_outside.push((var.key, there));
                if !(tc.is_a_sort(at.outer, of, over)
                if face != 0 {
                if tc.is_open(at.outer, of) {
                later.instances.iter_mut().for_each(|it| it.late = true);
                let (x, there) = (b.terms[k].1, outside[k].1);
                let known = self.held.entry(face).or_default();
                let of = tc.noted_in(at.outer, var.ty, over, &held, &b.levels);
                let Some(k) = b.terms.iter().position(|it| it.0 == var.key) else {
                over,
                plain.cut = true;
                return Ok(later);
                return Some((key, x));
                ty,
                Ty::Of(of) => tc.m.conv_ty(depth, ty, of) && tc.m.conv(depth, of, a, at.v),
                Ty::Type => tc.m.force(ty).as_universe().is_some() && tc.m.conv_ty(depth, a, at.v),
                Ty::Unknown => false,
                {
                || tc.m.reach(x, &mut self.reach) <= depth
                }
                }
                }
                };
            &[][..]
            &over.in_brackets
            (over.terms.iter_mut()).for_each(|it| it.ty = tc.m.subst(it.ty, s));
            ..
            ..Counted::default()
            ..Found::default()
            ..LooksUp::default()
            .filter(|it| !it.0.instances.is_empty() && !cut(tc));
            .flatten();
            .then(|| self.stands(tc, at, b))
            .transpose()?
            a,
            a, ty, ref over, ..
            a: self.target.a,
            b,
            b.waiting.clear();
            b.waiting.is_empty() && !tc.is_open(at.outer, a) && !tc.is_open(at.outer, ty);
            break (outside, held);
            by_clauses: false,
            compared,
            computed,
            cx: p.cx,
            ends: ends.clone(),
            enough: false,
            Err(_) => self.passes_over(tc, (var.key, x)),
            exposed: w.exposed,
            face,
            face: 0,
            faces: 0,
            first: pattern.first_alone.as_deref().filter(|_| !cases),
            for (var, own) in over.terms.iter().zip(&self.pattern.terms) {
            found: Vec::new(),
            held,
            held: Map::default(),
            held: self.target.held,
            if !later.instances.is_empty() {
            if let (Is::Whole, Some(own)) = (is, w.s.own.last_mut()) {
            if stands && !moved {
            in_brackets,
            instances: w.s.found,
            kept: w.kept,
            let (mut held, mut held_outside) = (Vec::new(), Vec::new());
            let (over, face) = (Rc::new(over), w.s.faces);
            let [a, ty] = [outer.a, outer.ty].map(|it| tc.m.subst(it, s));
            let depth = at.cx.depth as usize;
            let ends = Rc::new(tc.ends_of_an_instance(&over.terms, a));
            let mut later = later?.0;
            let mut over = Pattern::clone(&outer.over);
            let outside = self.at_the_root(tc, at, &b)?;
            let same = match at.ty {
            let Some(later) = tc.within(IN_THE_CASES, |tc| read(tc, (computed, true))) else {
            let stands = at.cx.depth == depth
            let t = tc.reading(at.outer, x)?;
            marks & (PASSED_CASES | MAY_HIDE) != 0 && self.target.late,
            marks & PASSED_CASES != 0,
            needs: needs.clone(),
            Ok(()) => Some(()),
            opened: self.opened,
            out,
            outer: tc.m.outer(p.cx, w.s.root.depth),
            outside,
            over.first_alone.is_some() && (b.terms.iter()).any(|it| it.1 == at.v || it.1 == given);
            over: Rc::new(pattern.clone()),
            own: Vec::new(),
            passed_over: None,
            passed_over: w.s.passed_over,
            pattern,
            plainly: false,
            reach: Reach::default(),
            ref over,
            return false;
            return Ok(plain);
            return Ok(plain);
            return Some(first.at_the_root());
            root: self.root,
            round: false,
            same.then_some(())?;
            self.passed_over = Some(note);
            side,
            skipped: w.skipped,
            Some((key, tc.m.later_in(self.root.env, t)))
            ty,
            ty: p.ty,
            ty: self.target.ty,
            untyped: w.untyped,
            v: tc.fold(v),
            w.s.enough |= w.s.notes(b);
            w.s.enough |= w.s.notes(Binds::clone(b));
            w.s.faces += 1;
            w.s.side = Side {
            |tc: &Tc, i| matches!(tc.m.view(i), View::Dim(l) | View::CofVar(l) if l < depth);
            || !tc.may_try_again()
            || !wanted(tc)
            || cut(tc)
            || plain.cut
            || tc.m.entries(s).any(|it| it.0 < depth || it.1 == Val::TOP);
            }
            }
            }
            }
            };
            };
            };
        !late && (whole || confirmed.count() >= CONFIRMED || plain(&self.found) >= NOTED)
        !w.s.needs.borrow_mut().may_begin(tc, v)
        !w.s.needs.borrow_mut().may_hold(tc, p.v, p.ty)
        &mut self,
        (computed, cases): (bool, bool),
        (it.late, it.doubtful, it.misread, it.idle) = (b.late, b.doubtful, b.misread, b.idle);
        (it.terms, it.levels, it.waiting) = (self.outside, b.levels, b.waiting);
        (pattern, ends, needs): (&Pattern, &Rc<Ends>, &Rc<RefCell<Needs>>),
        (var, x): (&Var, Val),
        ];
        _: &mut Tc,
        _: &Place,
        _: (),
        _: Option<Tm>,
        b.idle =
        b.noted_in = false;
        b.noted_in = true;
        b.terms.iter().map(carried).collect()
        b: &Binds,
        done
        first.b.misread = more != Some(false);
        for computed in [false, true].into_iter().filter(|&it| due[usize::from(it)]) {
        held: &[(Key, Val)],
        if !plain.instances.is_empty() || self.target.held {
        if assumes {
        if compared {
        if first.compared || !b.unread || !over.under_binders {
        if late && self.found.len() - plain(&self.found) >= LATE {
        if let Some(b) = &seen.own {
        if let Some(b) = w.s.instance(tc, at, p.v) {
        if pattern.first_alone.is_none()
        if self.passed_over.is_none() && (self.side.face == 0 || self.infers(tc, note.1)) {
        it
        let (depth, moved) = (self.root.depth, self.side.face != 0);
        let (late, whole) = (b.late, self.first.is_some_and(whole));
        let (mut it, b) = (Binds::default(), self.b);
        let (mut plain, marks) = read(tc, (false, false))?;
        let (outer, depth) = (w.s.side.clone(), w.s.root.depth);
        let (outside, held) = 'anew: loop {
        let (place, applied) = ((at.v, at.ty.val().some()), &mut (!self.plainly, false));
        let [a, ty] = [a, ty].map(|it| tc.noted_in(at.outer, it, over, &held, &b.levels));
        let assumes = tc.m.held_by(s) != Held::NONE
        let at = At {
        let carried = |&(key, x): &(Key, Val)| {
        let compared =
        let confirmed = self.found.iter().filter(|it| !it.late && firm(it));
        let cut = |tc: &Tc| tc.matcher.cut_short.get();
        let done = work(w, tc);
        let due = [
        let ends = Rc::new(tc.ends_of_an_instance(&pattern.terms, self.target.a));
        let firm = |b: &Binds| !b.misread && b.waiting.is_empty();
        let found = Found {
        let in_brackets = if self.plainly {
        let last = last
        let last = tc.a_look(IN_THE_CASES, |tc| read(tc, (false, false)));
        let looks = LooksUp {
        let more = tc.read_a_place_on(at.cx, vars, (side, at.v), &mut b);
        let mut asked = Vec::new();
        let mut b = looks.late_candidate(tc, at.cx, vars, (a, ty), place, applied)?;
        let mut first = self.stands(tc, at, b.clone())?;
        let mut w = Walk::new(seeker, self.start, reading, (cases, false));
        let needs = Needs::of(tc, &self);
        let of = tc.noted_in(self.root, var.ty, self.pattern, held, &b.levels);
        let out = Counted {
        let outer =
        let plain = |all: &[Binds]| all.iter().filter(|it| !it.late).count();
        let read = |tc: &mut Tc, how| self.instances(tc, (pattern, &ends, &needs), how);
        let reading = Reading {
        let second = (more == Some(true))
        let seeker = Instances {
        let side = Side {
        let side = tc.noted_in(at.outer, a, over, &first.held, &first.b.levels);
        let Side {
        let Side {
        let t = tc.m.quote(self.root, v);
        let t = tc.m.quote(self.root, x);
        let vars = Vars::new(&over.terms, &over.levels, true);
        let vars = Vars::new(&over.terms, &over.levels, true);
        let wanted = |tc: &Tc| tc.matcher.other_roads.wanted.take();
        let whole = |keys: &[Key]| firm(&b) && keys.iter().all(|&k| b.of(k).is_some());
        match tc.check(self.root, t, of) {
        None
        Ok((found, w.marks))
        Ok(last.map_or(plain, |it| it.0))
        Ok(None)
        s: Subst,
        self,
        self.found.push(b);
        self.plainly |= late && whole;
        Some(second.unwrap_or(first).at_the_root())
        Some(Stood {
        Some(w.s.side.ends.clone())
        super::telling_what_is_open(tc, &mut w, self.goal)?;
        tc.infer(self.root, t).is_ok()
        tc.matcher.cut_short.update(|was| was || last.is_none());
        tc.matcher.other_roads.on = last.is_some();
        tc.matcher.other_roads.on = true;
        tc.spend(1);
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        true
        true
        w.s.own.pop()
        w.s.own.push(None);
        w.s.side = outer;
        w.s.side.face
        w.stop = w.s.enough;
        w.stop || !w.s.needs.borrow_mut().may_hold(tc, v, Ty::Unknown)
        w: &mut Walk<'x, Self>,
        w: &mut Walk<Self>,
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
        } = self.side.clone();
        } = self.side.clone();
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
        };
        };
    ) -> Option<()> {
    ) -> Option<Self::Kept> {
    ) -> Res<(Found, u8)> {
    ) -> T {
    /// 0, or a number of its own for each entry into a face that may change values of the root
    /// a late instance has all these keys, so only a fit that is not late can still come before it, and nothing is looked up
    /// A note from under a face has to have its variable's type at the root too.
    /// begins anew; else the variable waits. If nothing is left open, the pattern has to convert with the place.
    /// by face, the values that have been checked, with their types
    /// Drops the place, since the note has another type than its variable. The first such note is kept for the refusal; one from under a face only if it
    /// for each value whose visit is under way, the innermost last: the instance at the value itself
    /// has a type at the root.
    /// instance, if nothing was cut: the plain reading with the matcher's other roads, which stay on just if it finds an instance and cuts nothing.
    /// is read as a term and evaluated at the root.
    /// it may read under them with the checked notes put in. If that misfits, or its notes do not pass, the first reading stays and is marked `misread`.
    /// its notes as values of the root
    /// Keeps the instance, and tells whether the search can end.
    /// may show more. Each of these has `IN_THE_CASES` steps, counts for nothing if it is cut, and marks its instances late. Last, for a caller that takes one
    /// no further place is entered
    /// nothing was left open, and the pattern converts with the place
    /// One reading of the goal, and the marks of what it left out.
    /// The instance at a place whose value was `given` before it computed. If the matcher let binders through unread and the pattern is still open,
    /// the keys that an instance must have for the search to end at it; none in a reading with cases
    /// the last number that was given to a face
    /// The notes are checked in the order of the variables. If a variable's type is still open, the note's own type may give more notes, and the check
    /// The notes as values of the root; none if one names what is bound below it. A note from under a face, or whose value reaches below the root,
    /// The notes at the root, with the marks that the caller reads and no others.
    /// The plain reading comes first. If it finds nothing: the one with cases, if some were passed by; then the computed one, if the target asks for it and it
    /// the root's context under the faces around the place
    /// those that were checked at their types, as values of the place
    /// Whether it has a type at the root.
    a: Val,
    b: Binds,
    compared: bool,
    const ORDER: Order = Order::Pattern;
    const TRIES_UNTYPED: bool = true;
    cx: Cx,
    ends: Rc<Ends>,
    enough: bool,
    face: u32,
    faces: u32,
    first: Option<&'x [Key]>,
    fn again(w: &mut Walk<Self>, _: &mut Tc, _: &Place, seen: &Seen<Self::Kept>) -> bool {
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
    fn at_the_root(&mut self, tc: &mut Tc, at: At, b: &Binds) -> Option<Vec<(Key, Val)>> {
    fn at_the_root(self) -> Binds {
    fn ends(w: &mut Walk<Self>, _: &mut Tc) -> Option<Rc<Ends>> {
    fn face(w: &Walk<Self>) -> u32 {
    fn gauge(w: &mut Walk<Self>, _: &mut Tc) {
    fn holds_outside(
    fn infers(&self, tc: &mut Tc, v: Val) -> bool {
    fn instance(&mut self, tc: &mut Tc, at: At, given: Val) -> Option<Binds> {
    fn instances(
    fn keeps(
    fn notes(&mut self, b: Binds) -> bool {
    fn passes_a_front_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place) -> bool {
    fn passes_over<T>(&mut self, tc: &mut Tc, note: (Key, Val)) -> Option<T> {
    fn stands(&mut self, tc: &mut Tc, at: At, mut b: Binds) -> Option<Stood> {
    fn tries(_: &mut Walk<Self>, _: &mut Tc, _: Is) -> bool {
    fn under<'x, T>(
    found: Vec<Binds>,
    held: Map<u32, Map<Val, Val>>,
    held: Vec<(Key, Val)>,
    needs: Rc<RefCell<Needs>>,
    outer: Cx,
    outside: Vec<(Key, Val)>,
    over: Rc<Pattern>,
    own: Vec<Option<Rc<Binds>>>,
    passed_over: Option<(Key, Val)>,
    pattern: &'x Pattern,
    plainly: bool,
    pub(super) fn for_a_pattern(self, tc: &mut Tc, pattern: &Pattern) -> Res<Found> {
    reach: Reach,
    root: Cx,
    side: Side,
    ty: Ty,
    ty: Val,
    type Gauge = ();
    type Kept = Option<Rc<Binds>>;
    v: Val,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and checked at their types, and the pattern with the notes put in is compared with the place.
//! The instances of a pattern. At a place the matcher proposes a value for each variable, its note. Here the notes are carried to the root
/// A place as the matcher meets it.
/// A proposal whose notes have passed.
/// A search ends at so many instances that are not late, not misread and have no note waiting for its type.
/// It ends at so many that are not late, confirmed or not.
/// No more late instances than this are kept.
/// The pattern, its type and its variables, restricted to the faces around the place in hand.
const CONFIRMED: usize = 8;
const LATE: usize = 8;
const NOTED: usize = 64;
impl Instances<'_> {
impl Search<'_> {
impl Seeker for Instances<'_> {
impl Stood {
pub(crate) struct Instances<'x> {
struct At {
struct Side {
struct Stood {
use antt_values::value::ATOMS;
use antt_values::{Cx, Held, Map, Reach, Subst, Tm, Val, View};
use crate::calls::Reading;
use crate::matcher::{Binds, Ends, Key, LooksUp, Var, Vars};
use crate::walk::{IN_THE_CASES, Is, MAY_HIDE, Order, PASSED_CASES};
use crate::walk::{Place, Seeker, Seen, Ty, Walk};
use crate::{Res, Tc};
use std::cell::RefCell;
use std::rc::Rc;
use super::needs::Needs;
use super::{Counted, Found, Pattern, Search};
}
}
}
}
}
}
}
}
