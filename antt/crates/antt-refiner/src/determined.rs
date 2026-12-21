// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What determines the implicit places of a declared telescope (s4 §4.11).
//!
//! The types are walked as values. A call that the walk meets waits in a queue until all that is nearer has been walked, so that little
//! more is unfolded than the answer needs.

use crate::decl::Places;
use crate::skeleton::Implicit;
use crate::{Cx, El, Res};
use antt_tree::finding::parts::NeverInferred;
use antt_tree::finding::{ImplicitNotDetermined, Thing};
use antt_tree::rows::How;
use antt_tree::syntax::{DeclId, DeclKind};
use antt_values::value::{ATOMS, META, OPEN};
use antt_values::{
    Binder, BitSet, DataId, Kind, Name, Node, Run, Scope, Subst, Tag, Tm, Val, View,
};
use antt_values::{Exact, Map, Set};
use std::collections::VecDeque;

/// The work that goes into telling which places determine one exactly. What is not found costs a use time, and a print room.
const TO_TELL: u64 = 16_000;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    Not,
    Result,
    Arguments,
}

/// A place of the telescope on one way through it.
#[derive(Clone, Copy)]
struct Slot {
    ty: Val,
    hidden: bool,
    instance: bool,
    /// met whole; the first explicit place whose type has it
    whole: Class,
    /// met whole or field by field, as far as that was asked
    met: Class,
    first: u32,
    /// bit k: the place k + 1 later tells it exactly
    exact: u64,
}

/// A value to be walked.
#[derive(Clone, Copy)]
struct Job {
    v: Val,
    depth: u32,
    /// variables below this level are given by a use, as far as they are not places
    given: u32,
    /// the place whose type it is part of; the number of places, of the result
    from: u32,
    class: Class,
    /// the places that it would tell exactly
    exact: u64,
    /// it is the result, or what that comes to behind its binders
    end: bool,
    /// how many calls were opened on the way to it
    deep: u32,
}

struct Walk {
    base: u32,
    slots: Vec<Slot>,
    /// fields that were met: place, labels, class
    fields: Vec<(u32, Vec<Name>, Class)>,
    /// place and type
    instances: Vec<(u32, Val)>,
    queue: VecDeque<Job>,
    named: Exact<1>,
    /// which of those that share a bit
    far: Map<Val, BitSet>,
    seen: Exact<3>,
    /// of the types that are being walked, what each argument rests on
    rests: Vec<BitSet>,
    /// implicit places that count as heads which a use gives
    known: u64,
    /// nothing counts under an instance
    wary: bool,
    rigid_names: bool,
    /// the walk looks for the places that tell an implicit one exactly
    prints: bool,
    /// the most calls that were opened on a way
    reached: u32,
}

/// Places from 63 on share a bit. `far` tells them apart, so only prints lose by it.
fn bit(k: u32) -> u64 {
    1 << k.min(63)
}

fn all_before(_: &Walk, k: usize) -> BitSet {
    BitSet::first(k)
}

impl Walk {
    fn place(&self, level: u32) -> Option<u32> {
        level
            .checked_sub(self.base)
            .filter(|&k| (k as usize) < self.slots.len())
    }

    fn wanted(&self, job: &Job) -> u64 {
        self.each_wanted(job).fold(0, |set, k| set | bit(k))
    }

    fn each_wanted(&self, job: &Job) -> impl Iterator<Item = u32> {
        let open = |(k, s): &(u32, &Slot)| match self.prints {
            true => {
                s.whole == Class::Arguments
                    && job.exact & bit(*k) != 0
                    && *k < job.from
                    && job.from - k <= 64
            }
            false => {
                s.whole.max(s.met) < job.class
                    || self.known != 0
                        && s.first > job.from
                        && *k < job.from
                        && job.class == Class::Arguments
            }
        };
        let all = (0..)
            .zip(&self.slots)
            .filter(|it| it.1.hidden && !it.1.instance)
            .filter(open);
        all.map(|it| it.0)
    }

    fn met(&mut self, job: &Job, k: u32, labels: Vec<Name>) {
        let slot = &mut self.slots[k as usize];
        if !labels.is_empty() {
            return self.fields.push((k, labels, job.class));
        }
        slot.whole = slot.whole.max(job.class);
        if job.class == Class::Arguments && job.from > k {
            slot.first = slot.first.min(job.from);
            if job.exact & bit(k) != 0 && job.from - k <= 64 {
                slot.exact |= 1 << (job.from - k - 1);
            }
        }
    }
}

/// A telescope as a closed text gives it, and what else is compared at a use.
pub struct Telescope<'a> {
    pub ty: Tm,
    pub places: &'a Places,
    pub reads: Reads,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Reads {
    AFunction,
    /// its fields and target are all compared by arguments, in one reading
    AConstructor,
    /// as a function of its type's parameters too, for what its fields tell at any depth
    AConstructorForPrints,
    /// a name that does not unfold shows its arguments
    AnInstance,
}

impl<'h> El<'_, 'h> {
    /// What the walk remembers is paid for in steps, so that their limit bounds it.
    #[inline(always)]
    fn a_row_more(&mut self) {
        self.m.meter.tick_steps(1);
        self.m.deeper();
    }

    /// The places whose variables a value names as it stands.
    fn places_in(&mut self, w: &mut Walk, v: Val) -> u64 {
        if v.flags() & OPEN == 0 {
            return 0;
        }
        if let View::Var(l) = self.m.view(v) {
            return w.place(l).map_or(0, bit);
        }
        if let Some(known) = w.named.find([v.0]) {
            return known;
        }
        self.a_row_more();
        let all = self
            .m
            .parts(v)
            .iter()
            .fold(0, |set, p| set | self.places_in(w, p));
        w.named.put([v.0], all);
        all
    }

    /// Those of them that share a bit.
    fn far_places_in(&mut self, w: &mut Walk, v: Val) -> BitSet {
        if self.places_in(w, v) < bit(63) {
            return BitSet::NONE;
        }
        if let View::Var(l) = self.m.view(v) {
            return w.place(l).map(|k| k as usize).into_iter().collect();
        }
        if let Some(known) = w.far.get(&v) {
            return known.clone();
        }
        self.a_row_more();
        let all =
            (self.m.parts(v).iter()).fold(BitSet::NONE, |set, p| set.or(&self.far_places_in(w, p)));
        w.far.insert(v, all.clone());
        all
    }

    fn names_what_is_wanted(&mut self, w: &mut Walk, job: &Job, v: Val, wanted: u64) -> bool {
        match self.places_in(w, v) & wanted {
            shared if shared == bit(63) => {
                let far = self.far_places_in(w, v);
                w.each_wanted(job).any(|k| far.has(k as usize))
            }
            some => some != 0,
        }
    }

    /// Those; and if an instance is among them, the ones that the types of the instances before place `from` name.
    fn leans_on(&mut self, w: &mut Walk, from: u32, v: Val) -> u64 {
        let own = self.places_in(w, v);
        let some = w.instances.iter().any(|it| own & bit(it.0) != 0);
        (0..w.instances.len()).fold(own, |all, j| match w.instances[j] {
            (k, ty) if some && k < from => all | self.places_in(w, ty),
            _ => all,
        })
    }

    fn untyped(&mut self, level: u32, dom: Val) -> Val {
        match dom {
            Val::INTERVAL | Val::COF_SORT => self.m.variable(level, dom).1,
            _ => self.m.var(level as usize, Val::NONE),
        }
    }

    fn is_own_face(&mut self, job: &Job, phi: Val) -> bool {
        let (mut left, mut met) = (vec![phi], Set::default());
        while let Some(c) = left.pop() {
            // (a short face is paid for by what has made it)
            self.m.meter.walk(u64::from(met.len() > 64));
            match self.m.view(c) {
                View::Eq(a, b) | View::And(a, b) | View::Or(a, b) if met.insert(c) => {
                    left.extend([b, a]);
                }
                View::Dim(l) | View::CofVar(l) if l < job.given => return false,
                View::Symbol(_) => return false,
                _ => {}
            }
        }
        true
    }

    /// The clauses of a face that the type's own dimensions make.
    fn own_faces(&mut self, job: &Job, phi: Val) -> Vec<Subst> {
        if self.is_own_face(job, phi) {
            self.branches(phi)
        } else {
            Vec::new()
        }
    }

    fn is_own_dim(&self, job: &Job, r: Val) -> bool {
        matches!(self.m.view(r), View::Dim(l) if l >= job.given)
    }

    /// Parts of which each may name those before it in its type.
    fn walk_parts(
        &mut self,
        w: &mut Walk,
        job: Job,
        parts: Run<'h>,
        names: impl Fn(&Walk, usize) -> BitSet,
    ) {
        for (k, v) in parts.iter().enumerate() {
            let mut exact = job.exact;
            let earlier = if exact == 0 {
                BitSet::NONE
            } else {
                names(w, k)
            };
            for j in earlier.iter() {
                exact &= !self.leans_on(w, job.from, parts.get(j));
            }
            self.walk(w, Job { v, exact, ..job });
        }
    }

    fn walk(&mut self, w: &mut Walk, mut job: Job) {
        let v = self.m.open(job.v);
        let wanted = w.wanted(&job);
        let how = u64::from(job.given) << 3 | u64::from(job.end) << 2 | job.class as u64;
        let key = [
            v.0,
            how << 32 | u64::from(job.from) << 1 | w.known & 1,
            job.exact & wanted,
        ];
        if !self.names_what_is_wanted(w, &job, v, wanted) || w.seen.get(key) != 0 {
            return;
        }
        w.seen.put(key, 1);
        self.a_row_more();
        let (end, depth) = (std::mem::take(&mut job.end), job.depth);
        let under = |n: u32, v| Job {
            v,
            depth: depth + n,
            ..job
        };
        match self.m.view(v) {
            _ if v.waits() => w.queue.push_back(Job { v, end, ..job }),
            View::Pi(_, cod) => {
                let dom = self.m.pi_dom(v);
                if let View::ProofSort(phi) = self.m.view(dom) {
                    for s in self.own_faces(&job, phi) {
                        let v = self.m.subst(v, s);
                        let v = self.m.force(v);
                        let v = self.m.pi_cod(v, Val::STAR);
                        self.walk(w, Job { end, ..under(1, v) });
                    }
                    return;
                }
                let x = self.untyped(depth, dom);
                let mut inner = under(1, self.m.pi_cod(v, x));
                if self.m.names_inner(cod, 1) {
                    inner.exact &= !self.leans_on(w, job.from, dom);
                }
                if end {
                    (inner.given, inner.end) = (depth + 1, true);
                }
                self.walk(w, inner);
                self.walk(w, Job { v: dom, ..job });
            }
            View::RecTy(_, fields) => {
                let (mut at, mut exact) = (self.m.scope_of(v), job.exact);
                for (k, &field) in (0..).zip(fields) {
                    let ty = self.m.eval_in(at, field);
                    let names_one = self.m.terms.mentions(field, 0, k);
                    self.walk(
                        w,
                        Job {
                            exact: if names_one { exact } else { job.exact },
                            ..under(k, ty)
                        },
                    );
                    exact &= !self.leans_on(w, job.from, ty);
                    let x = self.untyped(depth + k, ty);
                    at = self.m.push_on(at, x);
                }
            }
            View::Ext(n, ..) => {
                let dims = self.m.new_dims(depth, v);
                let (family, faces) = (self.m.family(v, dims), self.m.boundary(v, dims));
                self.walk(w, under(n, family));
                self.walk_faces(w, under(n, family), faces);
            }
            View::Sub(a, ..) => {
                self.walk(w, Job { v: a, ..job });
                self.walk_faces(w, Job { v: a, ..job }, self.m.parts(v).from(1));
            }
            View::Lam(Binder::Proof(phi), _) => {
                let phi = self.m.eval_in(self.m.scope_of(v), phi);
                for s in self.own_faces(&job, phi) {
                    let body = self.on(v, s);
                    self.walk(w, under(1, body));
                }
            }
            View::Lam(binder, _) => {
                let sorts = [(Binder::Dim, Val::INTERVAL), (Binder::Cof, Val::COF_SORT)];
                let dom = sorts
                    .iter()
                    .find(|it| it.0 == binder)
                    .map_or(Val::NONE, |it| it.1);
                let x = self.untyped(depth, dom);
                let body = self.m.app(v, x);
                self.walk(w, under(1, body));
            }
            View::ExtLam(f) => {
                let body = self.m.app(f, Val::dim(depth));
                self.walk(w, under(1, body));
            }
            View::Function => match self.m.kind(v) {
                Kind::DataPart => self.walk_parts(w, job, self.m.parts(v).from(2), all_before),
                Kind::RecordPart => self.walk_parts(w, job, self.m.parts(v).from(1), all_before),
                Kind::Cases | Kind::ElimPart => {
                    let part = self.m.elim_part(v, None);
                    self.walk_parts(
                        w,
                        Job { exact: 0, ..job },
                        self.m.parts(part).from(2),
                        |_, _| BitSet::NONE,
                    );
                }
                _ => {}
            },
            View::Data(_, _, _, args) | View::Record(_, _, args) => {
                let (ty, from) = (self.m.former_text(v), w.rests.len());
                (self.m).places_named(ty, args.len() * usize::from(job.exact != 0), &mut w.rests);
                self.walk_parts(w, job, args, |w, k| w.rests[from + k].clone());
                w.rests.truncate(from);
            }
            View::Con(c, fields) => {
                let info = self.m.con_of(c).3;
                self.walk_parts(w, job, fields, |_, k| {
                    BitSet::first(if info.dependent[k] { k } else { 0 })
                });
            }
            View::PathCon(..) => {
                let (_, fields, dims) = self.m.path_parts(v);
                if dims.iter().all(|r| self.is_own_dim(&job, r)) {
                    self.walk_parts(w, job, fields, all_before);
                }
            }
            View::Rec(_, fields) => self.walk_parts(w, job, fields, all_before),
            View::InS(x) => self.walk(w, Job { v: x, ..job }),
            View::Cube(Kind::V) if self.is_own_dim(&job, self.m.part(v, 0)) => {
                let [r, a, b, e] = [0, 1, 2, 3].map(|k| self.m.part(v, k));
                let zero = self.m.cof_eq(r, Val::ZERO);
                self.walk(w, Job { v: b, ..job });
                let faces = self.m.run_of(&[zero, a, zero, e]);
                self.walk_faces(w, Job { v: b, ..job }, faces);
            }
            _ if v.stuck() => self.walk_spine(w, job, v),
            _ => {}
        }
    }

    /// Partial elements of the type in `job`, each behind its face.
    fn walk_faces(&mut self, w: &mut Walk, job: Job, faces: Run<'h>) {
        let exact = job.exact & !self.leans_on(w, job.from, job.v);
        for k in (0..faces.len()).step_by(2) {
            for s in self.own_faces(&job, faces.get(k)) {
                let v = self.on(faces.get(k + 1), s);
                self.walk(w, Job { v, exact, ..job });
            }
        }
    }

    fn walk_spine(&mut self, w: &mut Walk, job: Job, v: Val) {
        let (mut frames, mut head) = (Vec::new(), v);
        while self.m.is_frame(head) {
            frames.push(head);
            head = self.m.open(self.m.part(head, 0));
        }
        frames.reverse();
        let (level, mut all) = match self.m.view(head) {
            View::Var(level) => (level, Vec::new()),
            View::Rigid(_, _, args) if w.rigid_names => (0, args.to_vec()),
            _ => return,
        };
        let named = self.m.kind(head) == Kind::Rigid;
        let place = w
            .place(level)
            .filter(|_| !named)
            .map(|k| (k, w.slots[k as usize]));
        if let Some((k, _)) = place.filter(|it| it.1.hidden && !it.1.instance) {
            let (mut bound, mut labels, mut path) = (Vec::new(), Vec::new(), false);
            let pattern = frames.iter().all(|&f| match self.m.view(f) {
                View::Proj(_, label) => {
                    labels.push(label);
                    !path
                }
                View::App(_, args) | View::ExtApp(_, args) => {
                    path |= self.m.kind(f) == Kind::ExtApp;
                    args.iter().all(|x| {
                        // (what is closed comes to no variable)
                        let closed = x.flags() & (OPEN | ATOMS | META) == 0;
                        let x = if closed { x } else { self.m.force(x) };
                        let own =
                            matches!(self.m.view(x), View::Var(l) | View::Dim(l) if l >= job.given);
                        let new = own && !bound.contains(&x);
