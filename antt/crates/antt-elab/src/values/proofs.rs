// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which calls a normal form leaves folded: those in a proof, a value of a type that is a proposition by its shape.
//! The answer only chooses between two prints of one value.

use super::read::{Frame, Reader, Whnf};
use antt_terms::syntax::{DataId, DefId};
use antt_text::readback::SHOWN_STEPS;
use antt_values::globals::{Con, Field};
use antt_values::{FIELDS, Machine, Node, Scope, Tag, Val, View};
use std::cell::{Cell, RefCell};

/// A proof is not computed: a call in it stays. So does the call of a lemma that a stuck eliminator takes apart.
pub(crate) struct Proofs<'a> {
    may_stay: &'a dyn Fn(DefId) -> bool,
    /// data in which no proof lies is read to its end, whatever the room
    pub(crate) all_of_data: bool,
    stayed: Cell<bool>,
    inside: Cell<bool>,
    /// the count of steps at which the question in hand is given up
    until: Cell<u64>,
    /// the steps taken in [`Self::looking`]
    steps: Cell<u64>,
    /// by a type former with its parameters, and whether a set is asked for
    answers: RefCell<crate::hash::Map<(Vec<Val>, bool), bool>>,
}

impl<'a> Proofs<'a> {
    /// For one reading. `may_stay`: whether a call of this definition may stay.
    pub(crate) fn new(may_stay: &'a dyn Fn(DefId) -> bool) -> Proofs<'a> {
        Proofs {
            may_stay,
            all_of_data: false,
            stayed: false.into(),
            inside: false.into(),
            until: 0.into(),
            steps: 0.into(),
            answers: Default::default(),
        }
    }

    pub(crate) fn a_call_has_stayed(&self) -> bool {
        self.stayed.get()
    }

    /// Of a reading that met a limit: whether that was in a proof or in looking for one, or the looking had taken over a twentieth of `max_steps`.
    pub(crate) fn broke_off_at_a_proof(&self, max_steps: u64) -> bool {
        self.inside.get() || self.steps.get() > max_steps / 20
    }

    /// Whether `v` is a proof or a point of one.
    pub(crate) fn is_one(
        &self,
        r: &mut Reader<'_, '_>,
        free: u32,
        (ty, v): (Option<Val>, Val),
    ) -> bool {
        self.begins_at(r, free, |_| ty) || self.begins_at(r, free, |r| Proofs::type_of_a_call(r, v))
    }

    pub(super) fn is_inside(&self) -> bool {
        self.inside.get()
    }

    pub(super) fn inside<T>(&self, read: impl FnOnce() -> T) -> T {
        let before = self.inside.replace(true);
        let it = read();
        self.inside.set(before);
        it
    }

    /// [`Self::inside`], for a look at what is a proof, or at which call stays.
    fn looking<'r, 'h, T>(
        &self,
        r: &mut Reader<'r, 'h>,
        look: impl FnOnce(&mut Reader<'r, 'h>) -> T,
    ) -> T {
        let before = r.steps();
        let it = self.inside(|| look(r));
        self.steps.update(|n| n + r.steps().saturating_sub(before));
        it
    }

    /// Whether a proof begins at a value of the type `ty`. `free`: the first level that no variable has.
    pub(super) fn begins_at<'r, 'h>(
        &self,
        r: &mut Reader<'r, 'h>,
        free: u32,
        ty: impl FnOnce(&mut Reader<'r, 'h>) -> Option<Val>,
    ) -> bool {
        // (the one value of a record type with no field is shorter than a call)
        let begins = |r: &mut Reader<'r, 'h>, ty| {
            let ty = r.m.force(ty);
            r.m.record_fields(ty).is_none_or(|it| !it.1.is_empty())
                && self.is_a_proposition(r, free, ty)
        };
        !self.inside.get() && self.looking(r, |r| ty(r).is_some_and(|ty| begins(r, ty)))
    }

    fn is_a_proposition(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val) -> bool {
        self.until.set(r.steps().saturating_add(SHOWN_STEPS));
        self.holds(r, free, ty, false)
    }

    /// The type of `v`, if it is a call; of a point inside a path, the path's.
    pub(super) fn type_of_a_call(r: &mut Reader<'_, '_>, v: Val) -> Option<Val> {
        let w = Some(r.force(v)).filter(|w| w.glued)?;
        let s = r.spine(w.v);
        let inside = |it: &Frame| matches!(it, &Frame::ExtApp(at) if r.m.parts(at).from(1).iter().all(|i| i.atom().is_some()));
        let last = s.frames.iter().rposition(|it| !inside(it));
        r.stuck_type_under(w.v, &s, last.map_or(0, |k| k + 1))
    }

    /// `v`, its calls opened up to one that stays. Outside a proof that is a lemma's call on which an eliminator waits, given with the number of its arguments.
    pub(super) fn opened(
        &self,
        r: &mut Reader<'_, '_>,
        free: u32,
        v: Val,
    ) -> (Whnf, Option<usize>) {
        let (inside, mut w) = (self.inside.get(), r.force(v));
        // outside a proof: the eliminators that wait once all is computed
        let mut stuck = Vec::new();
        if !inside && w.glued {
            let all = r.force_full(v);
            let s = r.spine(all.v);
            let frames = s.frames.iter().enumerate();
            stuck.extend(frames.filter_map(|(k, it)| {
                if let Frame::Elim(it) = it {
                    Some((k, *it))
                } else {
                    None
                }
            }));
            let takes_a_proof_apart = self.looking(r, |r| {
                stuck.iter().any(|&(k, _)| {
                    (r.stuck_type_under(all.v, &s, k))
                        .is_some_and(|ty| self.is_a_proposition(r, free, ty))
                })
            });
            if !takes_a_proof_apart {
                return (all, None);
            }
        }
        self.looking(r, |r| {
            while w.glued {
                let s = r.spine(w.v);
                let arguments = s.arguments();
                let waits = matches!(s.frames.get(arguments),
                    Some(&Frame::Elim(it)) if stuck.iter().any(|other| r.same_eliminator(it, other.1)));
                let proves = |r: &mut Reader<'_, '_>| {
                    let s = r.spine(w.v);
                    (r.stuck_type_under(w.v, &s, arguments)).is_some_and(|ty| self.is_a_proposition(r, free, ty))
                };
                if (inside || waits && proves(r))
                    && r.reference(s.head).is_some_and(|it| (self.may_stay)(it.0))
                {
                    self.stayed.set(true);
                    return (w, (!inside).then_some(arguments));
                }
                r.step();
                w = r.unfolding(w);
            }
            (w, None)
        })
    }

    /// Whether the closed type `ty` is made of data types, records and functions into these, none of them a proposition. No, if that takes long to tell.
    #[expect(clippy::disallowed_methods, reason = "the type holds it")]
    pub(super) fn data_holds_none(&self, r: &mut Reader<'_, '_>, ty: Val) -> bool {
        let (mut todo, mut seen) = (vec![(ty, 0, false)], crate::hash::Set::new());
        let until = r.steps().saturating_add(16 * SHOWN_STEPS);
        while let Some((ty, free, bound)) = todo.pop() {
            r.step();
            let ty = r.m.force(ty);
            let teles = match r.m.view(ty) {
                _ if ty.stuck() || r.steps() > until => return false,
                View::Data(d, sort, ..) => {
                    let natives = r.g.native_bindings();
                    let its = natives.ext_of_data(DataId(r.m.outer_id(d.0).1));
                    let cons = r.m.data(d).cons.iter().zip(0..);
                    let all = Vec::from_iter(cons.filter(|it| it.0.sort == sort).map(|it| it.1));
                    // (literals, or under no binder nothing)
                    if its.is_some_and(|it| natives.scalar(it).is_some())
                        || all.is_empty() && !bound
                    {
                        continue;
                    }
                    all
                }
                View::RecTy(..) | View::Record(..) => vec![FIELDS],
                View::Pi(..) => Vec::new(),
                _ => return false,
            };
            if former(r, ty).is_some_and(|it| !seen.insert((it, bound))) {
                continue;
            }
            if self.begins_at(r, free, |_| Some(ty)) {
                return false;
            }
            if let View::Pi(..) = r.m.view(ty) {
                let dom = r.m.pi_dom(ty);
                let dom = r.force(dom).v;
                let x = r.m.variable(free, dom).1;
                if x.tag() != Tag::Var {
                    return false;
                }
                todo.push((r.m.pi_cod(ty, x), free + 1, true));
            }
            for which in teles {
                let fields = fields_of(r, free, ty, which);
                let after = free + fields.len() as u32;
                todo.extend(fields.into_iter().map(|it| (it, after, bound)));
            }
        }
        true
    }

