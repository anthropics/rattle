// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Text and comparisons under faces; the forms that no text writes (s4 §4.1, §4.8).

use crate::rules::of_a_term;
use crate::unify::through_face;
use crate::wait::{Ends, Late, On, Role, Site, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, text, told};
use antt_tree::finding::parts::{ForTheKernel, Former};
use antt_tree::finding::{
    BlankOrigin, BoundaryMismatch, CannotInfer, KernelRejected, Meets, Shown, Thing, TypeMismatch,
    Unsupported, Why,
};
use antt_tree::made::{Dead, NoteKind};
use antt_tree::syntax::{Face, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::hash::Map;
use antt_values::{
    Binder, BlankId, FIRST_BLANK, Kind, Machine, Name, Node, Ren, Subst, Tag, Tm, Val, View,
};
use std::rc::Rc;

#[derive(Default)]
pub struct State {
    assumed: Vec<Assumed>,
    carried: Vec<(u32, Carried)>,
    /// texts under faces; with the face and the place of the note, if the visit passed the text over
    visited: Vec<(TmId, Option<(Shown, Place, Dead)>)>,
}

impl State {
    pub fn mark(&self) -> usize {
        self.visited.len()
    }

    pub fn back_to(&mut self, mark: usize) {
        self.visited.truncate(mark);
    }
}

/// A clause that is assumed: number `branch` of `of`.
#[derive(Clone, Copy)]
pub struct Assumed {
    pub outer: u32,
    pub clause: Subst,
    pub branch: u32,
    pub of: u32,
    /// the number under which the first branch was assumed
    first: u32,
}

/// A step of what a hole reports of its boundary.
#[derive(Clone, Copy)]
pub enum Carried {
    /// on this face it is this partial element
    Face(Val, Val),
    /// `Face` in a function's clause, with the function at the clause's arguments
    OfACase(Val, Val, Val),
    /// what is carried so far, at an argument
    At(Val),
    /// what is carried so far, out of its subtype
    Out,
    /// what is carried so far, at the dimensions of this tuple, and the faces of this extension type there
    Cube(Val, Val),
    Under(Subst),
}

/// A term under a face: both as terms, the face, and the partial element.
#[derive(Clone, Copy)]
pub struct Piece {
    pub row: [Tm; 2],
    pub face: Val,
    pub partial: Val,
    /// how many in a row, up to this one, have its term
    alike: usize,
}

/// What two values are that must agree on a face.
#[derive(Clone, Copy)]
pub enum Meeting {
    /// with the level from which on no text writes the binders
    Boundary(Meets, u32),
    Subtype,
    /// with the earlier part's face
    Parts(Former, Val),
    /// with the dimension at which the tube starts
    Cap(Former, Val),
    Alternatives(Val),
    Vin,
    CapOfAPair,
    SidesOfAPair(Val),
    Equivalence,
    /// with the first reading, and the first that is another
    Types([Tm; 2]),
}

/// A type, as it reads in a branch.
pub type TypeAt<'a> = &'a dyn Fn(&mut El<'_, '_>, Subst) -> Val;
/// What a rule goes on to read, at the goal that is left.
pub type Read<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, Cx, Goal) -> Res<Out>;

impl Meeting {
    fn refusal(
        self,
        el: &mut El,
        (cx, at): (Cx, Place),
        [face, of, got, want]: [Val; 4],
        reason: Why,
        waited: bool,
    ) -> Finding {
        use BoundaryMismatch::*;
        let branch = |m: &mut Machine, phi| {
            let all = Vec::from_iter(m.clauses(phi).map(|s| m.clause(s)));
            let here = all.iter().find(|&&it| m.entails(face, it));
            *here.filter(|_| all.len() > 1).unwrap_or(&phi)
        };
        let earlier = match self {
            Meeting::Parts(_, phi) => branch(el.m, phi),
            _ => Val::TOP,
        };
        let [face, ty] = [face, of].map(|v| el.show(cx, v));
        let [got, want] = [got, want].map(|v| el.show_at(cx, v, of));
        match self {
            Meeting::Boundary(what, from) => DiffersFromTheBoundaryOfItsExtensionType {
                unwritten: cx.depth().saturating_sub(from),
                face,
                what,
                ty,
                got,
                want,
                reason,
                waited,
            },
            Meeting::Subtype => DiffersFromTheFacesOfItsSubtype {
                face,
                ty,
                got,
                want,
                reason,
                waited,
            },
            Meeting::Parts(former, _) => PartsDisagree {
                former,
                face,
                earlier: el.show(cx, earlier),
                ty: of.some().map(|_| ty),
                got,
                want,
                reason,
                waited,
            },
            Meeting::Cap(former, start) => {
                let start = el.show(cx, start);
                TubeDoesNotStartAtTheCap {
                    former,
                    face,
                    start,
                    ty,
                    got,
                    want,
                    reason,
                    waited,
                }
            }
            Meeting::Alternatives(earlier) => {
                let earlier = el.show(cx, earlier);
                TextDiffersBetweenAlternatives {
                    face,
                    earlier,
                    ty,
                    got,
                    want,
                    reason,
                    waited,
                }
            }
            Meeting::Vin => SecondComponentOfAVin {
                face,
                ty,
                want,
                got,
                reason,
            },
            Meeting::CapOfAPair => CapOfAPairAtACompositeType {
                face,
                ty,
                want,
                got,
                reason,
            },
            Meeting::SidesOfAPair(earlier) => {
                let earlier = el.show(cx, earlier);
                SidesOfAPairAtACompositeTypeDisagree {
                    face,
                    earlier,
                    ty,
                    got,
                    want,
                    reason,
                }
            }
            Meeting::Equivalence => {
                let (given, of_the_type) = (got, want);
                let it = TypeMismatch::EquivalenceOfAVprojIsAnother {
                    ty,
                    given,
                    of_the_type,
                    reason,
                };
                return it.at(at);
            }
            Meeting::Types(readings) => {
                let [one, other] = readings.map(|t| el.show_tm(cx, t));
                return Unsupported::TypeDiffersUnderTheFaces { one, other }.at(at);
            }
        }
        .at(at)
    }
}

impl El<'_, '_> {
    /// The clauses of φ that can hold here.
    #[expect(clippy::disallowed_methods, reason = "the set was made by held_of")]
    pub fn branches(&mut self, phi: Val) -> Vec<Subst> {
        match phi {
            Val::TOP => vec![Subst::ID],
            Val::BOT => Vec::new(),
            _ => {
                let mut all = Vec::from_iter(self.m.clauses(phi));
                // (one that lies within another, and so says more, is no branch of its own)
                let says = |m: &Machine, s| m.entries(s).count() + m.greatest(m.held_by(s)).count();
                let mut less = Vec::from_iter(all.iter().map(|&s| (says(self.m, s), s)));
                less.sort_by_key(|it| it.0);
                all.retain(|&s| {
                    let own = says(self.m, s);
                    let mut others = less.iter().take_while(|it| it.0 < own);
                    !others.any(|it| self.m.lies_within(s, it.1))
                });
                #[cfg(antt_second_reading)]
                antt_matches::flip::turn(antt_matches::flip::Flip::Faces, &mut all);
                all
            }
        }
    }

    /// The context in branch number `branch` of `of`.
    /// `first`: what `next_assumed` gave before the first branch.
    pub fn assume(&mut self, cx: Cx, clause: Subst, [branch, of, first]: [usize; 3]) -> Cx {
        if clause == Subst::ID {
            return cx;
        }
        let outer = self.ambient(cx).assumed;
        self.faces.assumed.push(Assumed {
            outer,
            clause,
            branch: branch as u32,
            of: of as u32,
            first: first as u32,
        });
        let (cx, at) = (self.face(cx, clause), self.faces.assumed.len() as u32);
        self.with_ambient(cx, |it| it.assumed = at)
    }

    /// The text beneath is read `of` times, under faces that are yet to be assumed.
    pub fn one_reading(&mut self, cx: Cx, which: [usize; 3]) -> Cx {
        let (outer, clause) = (self.ambient(cx).assumed, Subst::ID);
        let [branch, of, first] = which.map(|it| it as u32);
        self.faces.assumed.push(Assumed {
            outer,
            clause,
            branch,
            of,
            first,
        });
        let at = self.faces.assumed.len() as u32;
        self.with_ambient(cx, |it| it.assumed = at)
    }

    pub fn next_assumed(&self) -> usize {
        self.faces.assumed.len() + 1
    }

    /// What is assumed here, the innermost first.
    pub fn assumed(&self, cx: Cx) -> impl Iterator<Item = Assumed> {
        let row = |at: u32| Some(self.faces.assumed[at.checked_sub(1)? as usize]);
        std::iter::successors(row(self.ambient(cx).assumed), move |it| row(it.outer))
    }

    /// Of the outermost face around that splits: the number under which its first branch was assumed.
    pub fn first_branch(&self, cx: Cx) -> Option<u32> {
        Some(self.assumed(cx).filter(|it| it.of > 1).last()?.first)
    }

    /// A partial element in a branch of its face.
    pub fn on(&mut self, partial: Val, s: Subst) -> Val {
        let it = self.m.subst(partial, s);
        self.m.app(it, Val::STAR)
    }

    /// A line in a branch, at a dimension that is read there too.
    pub fn on_at(&mut self, line: Val, r: Val, s: Subst) -> Val {
        let (line, r) = (self.m.subst(line, s), self.m.subst(r, s));
        self.m.app(line, r)
    }

    /// Compares two values in each branch of φ. `sides` gives their type (`NONE` for two types), the value found and the value wanted.
    pub fn agree(
        &mut self,
        (cx, at): (Cx, Place),
        phi: Val,
        what: Meeting,
        repeated: bool,
        sides: &mut dyn FnMut(&mut Self, Subst) -> [Val; 3],
    ) -> Res {
        // The kernel makes this comparison, so the sides are not built.
        let left = repeated && self.may_leave() && self.is_all_put(cx);
        if left && !self.wording && self.nothing_open() && !cfg!(antt_audit_comparisons) {
            return Ok(());
        }
        for s in self.branches(phi) {
            let [ty, got, want] = sides(self, s);
            if got == want {
                continue;
            }
            let all = [self.m.clause(s), ty, got, want];
            let say = move |el: &mut El, why| what.refusal(el, (cx, at), all, why, true);
            let late = match what {
                Meeting::Vin | Meeting::CapOfAPair | Meeting::SidesOfAPair(_) => Late::Boundary,
                Meeting::Equivalence => Late::Types,
                _ => Late::Says(Rc::new(say)),
            };
            let face = all[0];
            let found = self.same(
                Site { cx, at, late, face },
                ty.some(),
                [got, want],
                repeated,
                |el, why| what.refusal(el, (cx, at), all, why, false),
            );
            found?;
        }
        Ok(())
    }

    /// The new piece agrees with each earlier one, where ψ and their faces hold.
    pub fn meets_earlier(
        &mut self,
        (cx, at, psi): (Cx, Place, Val),
        pieces: &mut Vec<Piece>,
        [face, tm]: [Out; 2],
        (what, repeated): (&dyn Fn(Val) -> Meeting, bool),
        ty: TypeAt,
    ) -> Res {
        let (here, new) = (
            self.m.cof_and(psi, face.val),
            self.m.delay_in(cx.k.env, tm.tm),
        );
        let alike = pieces
            .last()
            .filter(|it| it.row[1] == tm.tm)
            .map_or(0, |it| it.alike);
        let hole = |el: &Self, t| match el.m.node(t) {
            Node::Blank(b) if el.role(b) == Role::Hole => el.origin(b).text,
            _ => None,
        };
        let mut held_up = false;
        for it in pieces[..pieces.len() - alike]
            .iter()
            .filter(|it| it.row[1] != tm.tm)
        {
            // (of two readings of one hole nothing comes but that they wait, which is told once)
            let holes = hole(self, tm.tm).is_some_and(|e| hole(self, it.row[1]) == Some(e));
            if holes && held_up {
                continue;
            }
            let both = self.m.cof_and(here, it.face);
            held_up |= holes && self.m.clauses(both).next().is_some();
            self.agree((cx, at), both, what(it.face), repeated, &mut |el, s| {
                [ty(el, s), el.on(new, s), el.on(it.partial, s)]
            })?;
        }
        pieces.push(Piece {
            row: [face.tm, tm.tm],
            face: face.val,
            partial: new,
            alike: alike + 1,
        });
        Ok(())
    }

    /// Runs `read` in each branch of φ and tells it how many there are. With none, the text `e` is passed over.
    fn in_branches(
        &mut self,
        cx: Cx,
        phi: Val,
        (e, how): (TmId, Dead),
        mut read: impl FnMut(&mut Self, Cx, Subst, usize) -> Res<Tm>,
    ) -> Res<(Vec<Subst>, Vec<Tm>)> {
        let all = self.branches(phi);
        if all.is_empty() {
            self.passed_over(cx, phi, e, how);
        }
        let mut terms = Vec::with_capacity(all.len());
        let (before, first) = ((self.faces.mark(), self.holes_met()), self.next_assumed());
        for (k, &s) in all.iter().enumerate() {
            let (inner, mark) = (self.assume(cx, s, [k, all.len(), first]), self.faces.mark());
            let term = match all.len() {
                1 => read(self, inner, s, 1),
                of => self.until_it_ends(|el| read(el, inner, s, of)),
            };
            if term.is_err() {
                self.may_be_reached_later(before);
            }
            terms.push(term?);
            // a further hypothesis may have passed over the same text
            if !matches!(self.faces.visited.get(mark), Some(&(it, Some(_))) if it == e) {
                self.faces.visited.push((e, None));
            }
        }
        Ok((all, terms))
    }

    /// What is not read of the branches may come to what has been passed over.
    #[cold]
    fn may_be_reached_later(&mut self, (visits, holes): (usize, usize)) {
        let since = self.faces.visited.iter_mut().skip(visits);
        since.for_each(|it| it.1 = None);
        self.only_goals_since(holes);
    }

    /// If φ cannot hold, binders in `whole` are passed over with the text `e`.
    pub fn binders_passed_over(
        &mut self,
        cx: Cx,
        phi: Val,
        [e, whole]: [TmId; 2],
        how: Dead,
        parts: impl Iterator<Item = TmId>,
    ) {
        if self.branches(phi).is_empty() {
            parts.for_each(|it| self.pass_over(it, crate::text::Rule::DeadFace));
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
            self.holes_out_of_reach(cx, phi, whole);
        }
    }

    pub fn passed_over(&mut self, cx: Cx, phi: Val, e: TmId, how: Dead) {
        if !matches!(self.tree[e], Text::Sys(faces) if faces.is_empty()) {
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
        }
        self.holes_out_of_reach(cx, phi, e);
    }

    /// The text is read, or passed over for this face, to be noted at this place.
    pub fn visits(&mut self, e: TmId, dead: Option<(Cx, Val, Place, Dead)>) {
        let dead = dead.map(|(cx, phi, at, how)| (self.show(cx, phi), at, how));
        self.faces.visited.push((e, dead));
    }

    /// The text has been passed over for its face, and never read.
    pub fn never_holds(&self, e: TmId) -> bool {
        let dead = |it: &(TmId, Option<_>)| it.0 == e && it.1.is_some();
        self.is_only_passed_over(e) && self.faces.visited.iter().any(dead)
    }

    /// Notes the texts that every visit has passed over.
    pub fn note_dead_text(&mut self) {
        self.one_word_of_each_hole();
        let mut all = std::mem::take(&mut self.faces.visited);
        if all.iter().all(|it| it.1.is_none()) {
            return;
        }
        all.sort_by_key(|it| (self.tree.at(it.0), it.0, it.1.is_some()));
        all.dedup_by_key(|it| it.0);
        for (e, (face, at, how)) in all.into_iter().filter_map(|it| Some((it.0, it.1?))) {
            self.note(at, NoteKind::NeverHolds(face, e, how), Vec::new());
        }
    }

    /// One term for both, if they differ only in what one of them has passed over.
    fn merged(&mut self, a: Tm, b: Tm, known: &mut Map<(Tm, Tm), Option<Tm>>) -> Option<Tm> {
        let all = self.m.terms;
        match [a, b].map(|t| matches!(all.node(t), Node::Sys([]))) {
            [true, _] => return Some(b),
            [_, dead] if dead || a == b => return Some(a),
            _ => {}
        }
        if let Some(&it) = known.get(&(a, b)) {
            return it;
        }
        self.m.deeper();
        let (kids, its) = (all.children(a), all.children(b));
        let alike = all.tag(a) == all.tag(b) && kids.len() == its.len() && !kids.is_empty();
        let it = (alike && self.m.out().remake(a, its) == b).then(|| {
            let each = kids
                .iter()
                .zip(its)
                .map(|(&x, &y)| self.merged(x, y, known));
            let kids = each.collect::<Option<Vec<_>>>()?;
            Some(self.m.out().remake(a, &kids))
        });
        known.insert((a, b), it.flatten());
        it.flatten()
    }

    fn split(&mut self, clauses: &[Tm], terms: &[Tm]) -> Tm {
        let faces = Vec::from_iter(clauses.iter().zip(terms).map(|(&c, &t)| [c, t]));
        self.mk(Node::Sys(&faces))
    }

    /// Compares the parts of a split where their clauses meet. Returns the clauses as terms.
    fn parts_agree(
        &mut self,
        (cx, at): (Cx, Place),
        (all, terms): (&[Subst], &[Tm]),
        what: &dyn Fn(Val) -> Meeting,
        ty: TypeAt,
    ) -> Res<Vec<Tm>> {
        let mut pieces = Vec::new();
        for (&s, &t) in all.iter().zip(terms) {
            let val = self.m.clause(s);
            let row = [
                Out {
                    tm: self.quote(cx, val),
                    val,
                },
                Out::term(t),
            ];
            self.meets_earlier((cx, at, Val::TOP), &mut pieces, row, (what, true), ty)?;
        }
        Ok(pieces.iter().map(|it| it.row[0]).collect())
    }

    /// Reads the text `e` in each branch of φ, at the type that `ty` gives there, and joins the terms (s4 §4.1).
    /// Of `goal`, all but the type counts.
    pub fn under(
        &mut self,
        cx: Cx,
        phi: Val,
        e: TmId,
        how: Dead,
        ty: TypeAt,
        goal: Goal,
        read: Read,
    ) -> Res<Tm> {
        let at = self.tree.at(e);
        let what = match how {
            Dead::Term | Dead::InAV => |earlier| Meeting::Parts(Former::System, earlier),
            _ => Meeting::Alternatives,
        };
        let (all, terms) = self.in_branches(cx, phi, (e, how), |el, cx, s, of| {
            let faces = el.carry(goal.faces, Carried::Under(s));
            let here = Goal {
                ty: ty(el, s),
                want: false,
                faces,
                ..goal
            };
            Ok(match goal.want || of > 1 {
                true => {
                    el.guarded_part(cx, here.ty, at, |el| read(el, cx, here))?
                        .tm
                }
                false => read(el, cx, here)?.tm,
            })
        })?;
        if let &[only] = &terms[..] {
            return Ok(only);
        }
        let clauses = self.parts_agree((cx, at), (&all, &terms), &what, ty)?;
        Ok(self.split(&clauses, &terms))
    }

    /// [`El::under`], where the text is checked as it stands.
    pub fn check_under(
        &mut self,
        cx: Cx,
        phi: Val,
        e: TmId,
        how: Dead,
        ty: TypeAt,
        goal: Goal,
    ) -> Res<Tm> {
        self.under(cx, phi, e, how, ty, goal, &mut |el, cx, goal| {
            el.check(cx, e, goal)
        })
    }

    /// A type under φ (s4 §4.1); a disagreement of the branches is told at `at`.
    /// `alone`: no system stands around that answers for the comparisons that wait.
    pub fn type_under(
        &mut self,
        cx: Cx,
        phi: Val,
        (e, at): (TmId, Place),
        alone: bool,
        read: &mut dyn FnMut(&mut Self, Cx) -> Res<Tm>,
    ) -> Res<Tm> {
        let (mut branches, mark) = (Vec::new(), self.mark());
        let mut agree = |el: &mut Self| {
            let (all, terms) = el.in_branches(cx, phi, (e, Dead::Term), |el, cx, _, of| {
                branches.push(cx.k);
                let outer = (el.now.in_a_branch, el.now.branch);
                if of > 1 {
                    el.now.in_a_branch = true;
                    el.now.branch = Some((at, mark.blanks, el.what_stands_around()));
                }
                let found = read(el, cx);
                (el.now.in_a_branch, el.now.branch) = outer;
                found
            })?;
            let types = |_: &mut El, _| Val::NONE;
            let clauses = match terms.len() {
                1 => Vec::new(),
                0 => Vec::new(),
                _ => {
                    let other = terms.iter().find(|&&t| t != terms[0]).unwrap_or(&terms[0]);
                    let what = |_| Meeting::Types([terms[0], *other]);
                    el.parts_agree((cx, at), (&all, &terms), &what, &types)?
                }
            };
            Ok((clauses, terms))
        };
        let (clauses, terms) = if alone {
            self.faces_of_a_type(agree)
