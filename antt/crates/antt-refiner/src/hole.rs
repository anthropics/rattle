













                            self.pass_over(a, Rule::PrintedBlank)
                        _ => kept.push(a),
                        _ => None,
                        ArgKind::Explicit(a) => Some(a),
                        Var(_) | End(_) | Numeral(_) | Text::Text(_) => {
                        }
                    .filter_map(|arg| match arg.kind {
                    .iter()
                    .rev()
                    faces = el.carry(faces, Carried::Face(phi, u));
                    let value = self.m.quote(bare, value);
                    let value = self.m.value_at(cx.k, l);
                    match self.tree[a] {
                    self.name_levels(value, cx.depth(), &mut named);
                    use Text::{End, Numeral, Var};
                    }
                    });
                (el.show(cx, phi), el.show_at(cx, v, ty), call)
                _ => return false,
                ahead,
                blank,
                boundary,
                faces = el.carry(faces, Carried::Out);
                for a in texts {
                if self.m.entry_at(cx.k, l) == Entry::Let {
                if ty != whole {
                let (_, out) = self.blank(cx, goal.ty, at, BlankOrigin::Written, Role::Free);
                let (blank, at) = (self.tree.at(head), self.tree.at(a));
                let (place, is) = (tree.at(t), HoleIs::Unreachable(self.show(cx, phi)));
                let call = call.some().map(|it| el.show(cx, it));
                let s = el.branches(phi)[0];
                let texts = self.tree[args]
                let ty = el.m.subst(ty, s);
                Ok(out)
                out.val = self.m.blank(b, cx.k.env);
                probe,
                return Err(ExpectedType::ArgumentOfAPrintedBlank { blank, argument_is }.at(at));
                self.a_hole(t, Hole { place, name, is });
                self.hover(cx, || crate::hover::Noted::Written(at, out.tm));
                Text::App(_, args) if !self.tree[args].iter().all(explicit) => return false,
                Text::App(f, _) | Text::Proj(f, _) | Text::ProjN(f, ..) => f,
                Text::Blank => return self.tree.marks(e).has(Marks::PRINTED),
                ty = el.m.open(base);
                }
                }
                }
            (self.ambient(cx).unnamed.checked_sub(1).iter()).flat_map(|&k| &all[k as usize]),
            ..
            // (the faces of the goal's own type are read off that type)
            // (what a let's value names, the text names by the let)
            _ => None,
            apart.retain(|&l| named.get(l as usize) == Some(&false));
            bare.lets = Val::NONE;
            contents: Some(contents),
            e = match self.tree[e] {
            el.goals_boundary(b).map(|it| it.splice(..0, carried));
            false => Thing::Implicit(told::sym(it.name)),
            for l in apart.first().map_or(cx.depth(), |it| it + 1)..cx.depth() {
            head = f;
            HoleIs::Goal {
            if crate::unify::prune(self, b, apart) {
            if let Some(argument_is) = self.binder_sort(ty) {
            if let Text::App(_, args) = self.tree[head] {
            if let Text::Hole { name, .. } = tree[t] {
            inner = self.define(inner, Called::Hint(Name(0)), ty, out.val);
            let (mut apart, mut bare) = (self.told.unnamed[k as usize].clone(), cx.k);
            let (mut ty, mut faces) = (el.m.open(el.m.row(b).ty), faces);
            let (out, ty) = self.synth(inner, a, true)?;
            let carried = Vec::from_iter(each);
            let each = el.carried(faces).into_iter().map(|[phi, v, call]| {
            let found = el.unless_it_stops(|el| el.found_again(cx, ty)).flatten();
            let mut named = vec![false; cx.depth() as usize];
            let whole = ty;
            lets.push((self.quote(inner, ty), out.tm));
            made.found_again.extend(found.map(|it| (blank, it)));
            None => {
            return Err(CannotInfer::BareHoleWhereNoTypeIsKnown.at(self.tree.at(e)));
            return;
            self.mark_read(head);
            self.tree.at(e),
            Some(wanted) => Err(CannotInfer::BlankForABinderSort { wanted }.at(at)),
            true
            true => Thing::Instance(told::sym(it.name)),
            ty if self.m.kind_of(ty) == Some(Kind::ProofSort) => Some(BinderSort::Proofs),
            unreachable!()
            Val::COF_SORT => Some(BinderSort::Cofibrations),
            Val::INTERVAL => Some(BinderSort::Interval),
            while let View::Sub(base, phi, u) = el.m.view(ty) {
            }
            }
            }
            }
            }
            }
            }
            }
            });
            },
        (b, out)
        (out, Sort::Kan(l))
        );
        );
        else {
        for a in kept.into_iter().rev() {
        if !self.sketch {
        if let Some(k) = self.ambient(cx).unnamed.checked_sub(1) {
        let (_, ty) = self.synth(cx, contents, false)?;
        let (b, mut out) = self.blank(cx, ty, self.tree.at(e), BlankOrigin::Hole, Role::Hole);
        let (b, out) = self.hole(cx, e, goal.ty);
        let (b, out) = self.hole(cx, e, ty);
        let (b, out, l) = self.type_blank(cx, self.tree.at(e), BlankOrigin::Hole, Role::Hole);
        let (blank, probe, boundary) = (told::blank(b), contents.map(|_| stated), Vec::new());
        let (mut head, mut kept) = (e, Vec::new());
        let (mut inner, mut lets) = (cx, Vec::new());
        let (place, is) = (
        let ahead = self.places(ahead).flatten().map(binder).collect();
        let all = &self.told.unnamed;
        let at = self.tree.at(e);
        let binder = |it: crate::skeleton::Implicit| match it.instance {
        let blank = self.check_blank(inner, head, goal)?;
        let explicit = |arg: &Arg| matches!(arg.kind, ArgKind::Explicit(_));
        let Text::Hole {
        let Text::Hole { name, contents } = self.tree[e] else {
        let tm = lets.into_iter().rev().fold(blank.tm, wrap);
        let tree = self.tree;
        let unnamed = self.told.unnamed.len() as u32;
        let wrap = |body, (a, t)| self.m.out().let_in(Name(0), a, t, body);
        levels.dedup();
        levels.extend(
        levels.sort_unstable();
        loop {
        match self.binder_sort(goal.ty) {
        match self.m.open(ty) {
        Ok((out, ty))
        Ok(Out { tm, ..blank })
        Ok(out)
        self.a_hole(e, Hole { place, name, is });
        self.goal_of(cx, e, b, [0; 2], false);
        self.goal_of(cx, e, b, [0; 2], true);
        self.goal_of(cx, e, b, [goal.faces, goal.ahead], false);
        self.pass_over(e, Rule::DeadFace);
        self.sketch && (self.m.blocker(ty)).is_some_and(|b| self.role(b) == Role::Hole)
        self.tell_later(move |el, made| {
        self.told.unnamed.push(levels);
        self.with_ambient(cx, |it| it.unnamed = unnamed)
        tree.walk(e, |t| {
        while let Text::App(f, _) | Text::Proj(f, _) | Text::ProjN(f, ..) = self.tree[head] {
        }
        }
        }
        }
        }
        }
        }
        } = self.tree[e]
        });
        });
        };
        };
        };
    /// `?` against a type (s4 §4.7).
    /// `_` against a type (s4 §4.7).
    /// `{! e !}` with no type to go by (s4 §4.7).
    /// A blank as antt prints one, applied or projected.
    /// A hole where a type is written.
    /// A printed blank is the blank alone; its arguments that are no variables or literals are typed and kept (s4 §4.7).
    /// Holes beneath stand at none of these levels.
    /// Records the goal of the hole `e`. `stated`: its contents gave the type.
    /// The text is passed over, since φ cannot hold. Its holes are told so.
    /// The type, as it stands, is stuck on a hole.
    /// 𝕀, 𝔽 or `[φ]`, as it stands.
    fn goal_of(&mut self, cx: Cx, e: TmId, b: BlankId, [faces, ahead]: [u32; 2], stated: bool) {
    fn hole(&mut self, cx: Cx, e: TmId, ty: Val) -> (BlankId, Out) {
    pub fn binder_sort(&mut self, ty: Val) -> Option<BinderSort> {
    pub fn check_blank(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn check_hole(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn check_printed_blank(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn holes_leave_out(&mut self, cx: Cx, mut levels: Vec<u32>) -> Cx {
    pub fn holes_out_of_reach(&mut self, cx: Cx, phi: Val, e: TmId) {
    pub fn is_a_holes(&mut self, ty: Val) -> bool {
    pub fn is_printed_blank(&self, mut e: TmId) -> bool {
    pub fn synth_hole(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    pub fn type_hole(&mut self, cx: Cx, e: TmId) -> (Out, Sort) {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Holes and written blanks (s4 §4.7).
impl El<'_, '_> {
use antt_tree::finding::parts::BinderSort;
use antt_tree::finding::{BlankOrigin, CannotInfer, ExpectedType, Thing};
use antt_tree::made::{Hole, HoleIs};
use antt_tree::syntax::{Arg, ArgKind, Marks, Tm as Text, TmId};
use antt_values::{BlankId, Entry, Kind, Name, Val, View};
use crate::face::Carried;
use crate::text::Rule;
use crate::wait::Role;
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
}
