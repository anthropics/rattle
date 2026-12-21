// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holes and written blanks (s4 §4.7).

use crate::face::Carried;
use crate::text::Rule;
use crate::wait::Role;
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
use antt_tree::finding::parts::BinderSort;
use antt_tree::finding::{BlankOrigin, CannotInfer, ExpectedType, Thing};
use antt_tree::made::{Hole, HoleIs};
use antt_tree::syntax::{Arg, ArgKind, Marks, Tm as Text, TmId};
use antt_values::{BlankId, Entry, Kind, Name, Val, View};

impl El<'_, '_> {
    /// 𝕀, 𝔽 or `[φ]`, as it stands.
    pub fn binder_sort(&mut self, ty: Val) -> Option<BinderSort> {
        match self.m.open(ty) {
            Val::INTERVAL => Some(BinderSort::Interval),
            Val::COF_SORT => Some(BinderSort::Cofibrations),
            ty if self.m.kind_of(ty) == Some(Kind::ProofSort) => Some(BinderSort::Proofs),
            _ => None,
        }
    }

    /// The type, as it stands, is stuck on a hole.
    pub fn is_a_holes(&mut self, ty: Val) -> bool {
        self.sketch && (self.m.blocker(ty)).is_some_and(|b| self.role(b) == Role::Hole)
    }

    /// Records the goal of the hole `e`. `stated`: its contents gave the type.
    fn goal_of(&mut self, cx: Cx, e: TmId, b: BlankId, [faces, ahead]: [u32; 2], stated: bool) {
        let binder = |it: crate::skeleton::Implicit| match it.instance {
            true => Thing::Instance(told::sym(it.name)),
            false => Thing::Implicit(told::sym(it.name)),
        };
        let ahead = self.places(ahead).flatten().map(binder).collect();
        let Text::Hole { name, contents } = self.tree[e] else {
            unreachable!()
        };
        let (blank, probe, boundary) = (told::blank(b), contents.map(|_| stated), Vec::new());
        let (place, is) = (
            self.tree.at(e),
            HoleIs::Goal {
                blank,
                boundary,
                probe,
                ahead,
            },
        );
        self.a_hole(e, Hole { place, name, is });
        self.tell_later(move |el, made| {
            let (mut ty, mut faces) = (el.m.open(el.m.row(b).ty), faces);
            let found = el.unless_it_stops(|el| el.found_again(cx, ty)).flatten();
            made.found_again.extend(found.map(|it| (blank, it)));
            // (the faces of the goal's own type are read off that type)
            let whole = ty;
            while let View::Sub(base, phi, u) = el.m.view(ty) {
                faces = el.carry(faces, Carried::Out);
                if ty != whole {
                    faces = el.carry(faces, Carried::Face(phi, u));
                }
                ty = el.m.open(base);
            }
            let each = el.carried(faces).into_iter().map(|[phi, v, call]| {
                let s = el.branches(phi)[0];
                let ty = el.m.subst(ty, s);
                let call = call.some().map(|it| el.show(cx, it));
                (el.show(cx, phi), el.show_at(cx, v, ty), call)
            });
            let carried = Vec::from_iter(each);
            el.goals_boundary(b).map(|it| it.splice(..0, carried));
        });
    }

    /// Holes beneath stand at none of these levels.
    pub fn holes_leave_out(&mut self, cx: Cx, mut levels: Vec<u32>) -> Cx {
        let all = &self.told.unnamed;
        levels.extend(
            (self.ambient(cx).unnamed.checked_sub(1).iter()).flat_map(|&k| &all[k as usize]),
        );
        levels.sort_unstable();
        levels.dedup();
        self.told.unnamed.push(levels);
        let unnamed = self.told.unnamed.len() as u32;
        self.with_ambient(cx, |it| it.unnamed = unnamed)
    }

    fn hole(&mut self, cx: Cx, e: TmId, ty: Val) -> (BlankId, Out) {
        let (b, mut out) = self.blank(cx, ty, self.tree.at(e), BlankOrigin::Hole, Role::Hole);
        if let Some(k) = self.ambient(cx).unnamed.checked_sub(1) {
            let (mut apart, mut bare) = (self.told.unnamed[k as usize].clone(), cx.k);
            bare.lets = Val::NONE;
            // (what a let's value names, the text names by the let)
            let mut named = vec![false; cx.depth() as usize];
            for l in apart.first().map_or(cx.depth(), |it| it + 1)..cx.depth() {
                if self.m.entry_at(cx.k, l) == Entry::Let {
                    let value = self.m.value_at(cx.k, l);
                    let value = self.m.quote(bare, value);
                    self.name_levels(value, cx.depth(), &mut named);
                }
            }
            apart.retain(|&l| named.get(l as usize) == Some(&false));
            if crate::unify::prune(self, b, apart) {
                out.val = self.m.blank(b, cx.k.env);
            }
        }
        (b, out)
    }

    /// `?` against a type (s4 §4.7).
