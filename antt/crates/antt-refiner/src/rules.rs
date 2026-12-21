






















                        .is_some_and(|it| self.is_to_be_served(cx, it.wrapping_sub(x + 1)));
                    return !depth
                .and_then(|it| self.these_end(from, false).map(|()| it)),
                // (what is put in for a blank or a recursive call may be a form that is checked)
                0 => self.until_it_ends(|el| el.check_form(cx, e, goal)),
                _ => return self.m.infers(t),
                _ => self.check_form(cx, e, goal),
                found.0
                let ty = el.past_its_proofs(ty);
                Node::App(on, _) | Node::Proj(on, _) | Node::ExtApp(on, _) => on,
                Node::Blank(_) => return false,
                Node::Let(_, _, on) => (on, depth = depth.map(|it| it + 1)).0,
                Node::Moved(on, _) => (on, depth = None).0,
                Node::OutS(on) | Node::Both(on, _) => on,
                Node::Var(x) => {
                refuse(el.show(cx, wanted), el.show(cx, ty), reason).at(at)
                return self.check_unfold(cx, e, names, body, goal);
                self.check_cube(cx, e, goal)
                self.synth_cube(cx, e)
                self.valued(cx, found.0)
                }
            && let Some(next) = self.place(goal.ahead).0
            ..Goal::part(ty)
            // (a hypothesis before an implicit place is entered first)
            0 => self.until_it_ends(|el| el.type_of_a_value(cx, e, want)),
            0 if self.now.inside => (self.type_of_a_value(cx, e, want))
            [found, wanted],
            _ => cx,
            _ => el.synth_form(cx, e, want),
            _ => self.switch_modes(cx, e, goal),
            _ => self.type_of_a_value(cx, e, want),
            _ => unreachable!("a name or an application"),
            ahead: 0,
            faces: 0,
            found.1,
            if goal.ahead == 0 || self.partial(ty).is_none() {
            if want {
            let at = self.tree.at(e);
            let read = match self.now.around {
            let ty = self.m.open(goal.ty);
            None => self.check_form(cx, e, goal),
            None,
            refuse(el.show(cx, wanted), el.show(cx, found), reason).at(at)
            return Ok(out);
            return read;
            return self.check_ahead(cx, e, next, goal);
            return self.type_of_a_value(cx, e, want);
            rule(self)
            self.check_entered(cx, e, goal)
            self.guarded_part(cx, goal.ty, at, |el| el.check_entered(cx, e, goal))
            self.guarded_synth(cx, self.tree.at(e), rule)
            self.hover_node(cx, e, Shows::Checked, out.tm, goal.ty);
            self.note_the_goal(cx, e, goal.ty);
            self.now.in_a_type = false;
            self.now.in_a_type = true;
            self.states_its_type(cx, out.tm),
            site,
            Some(out) => Ok(out),
            t = match self.m.node(t) {
            text if text.is_spine() => self.check_spine(cx, e, goal),
            text if text.is_spine() => self.synth_spine(cx, e, want),
            Text::Back(_) => Err(RewriteNeedsPath::BackOutsideAList.at(at)),
            Text::Blank => Err(CannotInfer::BlankWhereNoTypeIsKnown.at(at)),
            Text::Blank => self.check_blank(cx, e, goal),
            Text::Brought(..) => Err(RewriteNeedsPath::NameOfASetAsATerm.at(at)),
            Text::Call(call) => self.check_call(cx, e, call, goal),
            Text::Call(call) => self.synth_call(cx, e, call),
            Text::Coe { .. } | Text::Com { .. } | Text::V(_) | Text::Vproj(_) => {
            Text::Elim { .. } => self.check_elim(cx, e, goal),
            Text::Elim { .. } => self.synth_elim(cx, e),
            Text::End(_) => only(CheckedOnly::Endpoint),
            Text::End(_) | Text::Numeral(_) | Text::Text(_) => self.check_literal(cx, e, goal),
            Text::Hcom { .. } => only(CheckedOnly::Hcom),
            Text::Hole { .. } => self.check_hole(cx, e, goal),
            Text::Hole { .. } => self.synth_hole(cx, e),
            Text::InS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: true }.at(at)),
            Text::Lam(binders, body) => self.check_lam(cx, e, binders, body, goal),
            Text::Lam(binders, body) => self.synth_lam(cx, e, binders, body),
            Text::Let { .. } => self.check_let(cx, e, goal),
            Text::Let { .. } => self.synth_let(cx, e, want),
            Text::Numeral(_) => only(CheckedOnly::Numeral),
            Text::OutS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: false }.at(at)),
            Text::RecordLit(_) => only(CheckedOnly::RecordValue),
            Text::RecordLit(fields) => self.check_record(cx, e, fields, goal),
            Text::RecordLit(fields) if fields.is_empty() => only(CheckedOnly::EmptyRecord),
            Text::RecordUpdate(r, fields) => el.synth_update(cx, e, r, fields, false),
            Text::RecordUpdate(r, fields) => self.check_update(cx, e, r, fields, goal),
            Text::RecordUpdate(r, fields) => self.synth_update(cx, e, r, fields, true),
            Text::Refused(k) => Err(Finding::new(at, Matter::BySession(k))),
            Text::Section(..) => self.check_section(cx, e, goal),
            Text::Section(..) => self.synth_section(cx, e),
            Text::Sys(_) => only(CheckedOnly::System),
            Text::Sys(_) | Text::Hcom { .. } | Text::Com { .. } | Text::Vin(_) => {
            Text::Text(_) => only(CheckedOnly::QuotedText),
            Text::Tuple(_) => only(CheckedOnly::Tuple),
            Text::Tuple(_) | Text::RecordLit(_) | Text::RecordUpdate(..) => self.at_a_value(cx, e),
            Text::Tuple(parts) => self.check_tuple(cx, e, parts, goal),
            Text::Type(_)
            Text::Unfold(..) => only(CheckedOnly::Unfold),
            Text::Vin(_) => only(CheckedOnly::Vin),
            ty,
            want: false,
            want: true,
            | Text::Cof(_) => self.synth_former(cx, e),
            | Text::Ext(..)
            | Text::F
            | Text::I
            | Text::Pi(..)
            | Text::Prf(_)
            | Text::RecTy(_)
            | Text::Sub(..)
            | Text::Times(_)
            |el, reason| {
            }
            }
            }
            }
            } else {
            },
            },
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (out, ty): (Out, Val),
        (self.told.in_hand, self.now.inside) = (outer, inside);
        ))
        )?;
        .map(drop)
        [found, wanted]: [Val; 2],
        actual,
        at: Place,
        at: Place,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        e: TmId,
        expected,
        found
        Goal {
        Goal {
        if !self.now.in_a_type && goal.ty.as_universe().is_some() {
        if goal.ahead != 0
        if let Text::Unfold(names, body) = self.tree[e] {
        if self.mode.asked.goals {
        if self.mode.hovers && !self.inserts_before(e, goal) {
        if std::mem::take(&mut self.now.annotates) {
        if ty == wanted {
        it: (Out, Val),
        let (began, inside) = (self.check_begins(), self.now.inside);
        let (cx, at) = (site.cx, site.at);
        let (from, since) = (self.lifts.end_with_their_type.len(), self.mark());
        let (out, found) = self.coerced_for(cx, at, out, ty, wanted)?;
        let (out, sort) = read?;
        let (out, ty) = self.synth_form(cx, e, goal.want)?;
        let at = self.tree.at(e);
        let began = self.check_begins();
        let cx = match self.tree[e] {
        let cx = self.arrived(cx, e);
        let cx = self.arrived(cx, e);
        let cx = self.arrived(cx, e);
        let found = found.map_err(|no| no.in_text(Some(e)))?;
        let found = if want || self.each_part_is_read() {
        let found = self.synth_by(cx, e, want, |el| match el.tree[e] {
        let mut depth = Some(cx.depth());
        let only = |of| Err(CannotInfer::NoTypeIsKnownHere { of }.at(at));
        let out = if goal.want || self.each_part_is_read() {
        let out = out.map_err(|no| no.in_text(Some(e)))?;
        let outer = self.told.in_hand.replace(e);
        let outer = self.told.in_hand.replace(e);
        let outer = std::mem::replace(&mut self.now.in_a_type, true);
        let read = match self.now.around {
        let read = self.part_by_part(|el| el.type_form(cx, e));
        let site = Site::new(cx, at, Late::Types);
        let site = Site::new(cx, self.tree.at(e), Late::Result);
        loop {
        match self.enter_goal(cx, e, goal)? {
        match self.tree[e] {
        match self.tree[e] {
        Ok((
        Ok((if want { self.valued(cx, out) } else { out }, sort))
        Ok(if goal.want { self.valued(cx, out) } else { out })
        Ok(out)
        Ok(self.check(cx, e, Goal::part(ty))?.tm)
        reason,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
        repeated: bool,
        rule: impl FnOnce(&mut Self) -> Res<(Out, Val)>,
        self.check_ends(began);
        self.check_ends(began);
        self.hover_node(cx, e, Shows::Synthesized, found.0.tm, found.1);
        self.m.a_rule();
        self.m.a_rule();
        self.m.a_rule();
        self.m.meter.probe();
        self.m.meter.probe();
        self.mark_read(e);
        self.mark_read(e);
        self.meet(cx, e, out, ty, goal)
        self.meet_at(site, (out, ty), goal.ty, of_a_term)
        self.meet_at(Site::new(cx, at, Late::Types), it, wanted, refuse)
        self.now.in_a_type = outer;
        self.now.inside |= self.now.in_a_type;
        self.same(
        self.same(site, None, [found, wanted], repeated, |el, reason| {
        self.stands_at(found.0.tm, self.tree.at(e));
        self.stands_at(out.tm, self.tree.at(e));
        self.still_unsaid(since).map(|()| read)
        self.synth_by(cx, e, want, |el| el.synth_form(cx, e, want))
        self.told.in_hand = outer;
        site: Site,
        want: bool,
        wanted: Val,
        wanted: Val,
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
        } else {
        } else {
        })
        });
        };
        };
        };
        }?;
    ) -> Res {
    ) -> Res<(Out, Val)> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    /// `e type`. A type is evaluated as it stands, so each check in it is guarded by itself.
    /// `e ⇐ goal`. Returns the term, with its value if that is wanted, or a stand-in if a comparison waits.
    /// `e ⇒ A'`, and `A'` meets the goal.
    /// `e ⇒ A`. Returns the term, with its value if that is wanted, or a stand-in if a comparison waits.
    /// `meet`, where `refuse` is given the two types, the wanted one first.
    /// `synth`, as the first half of a check.
    /// A part that is only built into the term around it.
    /// A term in hand, of type `ty`, meets the goal: the forms that no text writes are put in, and the types are compared (s4 §4.1).
    /// Checks by the form of the text, with the run open and the goal entered; only a hole meets a subtype here.
    /// Synthesizes by the form of the text, with the run open.
    /// the faces that a hole here reports (face.rs); 0: none
    /// the implicit places of the signature that lie ahead (decl.rs); 0: none
    /// The kernel infers the term's type, and so repeats its comparison with the type that is wanted.
    /// The term alone, of a part that is only built in.
    /// The value is wanted: the caller evaluates the term, or types go on from it.
    /// The value that follows may decide what waits in it.
    /// Two types are compared; `refuse` is given the wanted one first.
    CannotInfer, Matter, NotYetSupported, RewriteNeedsPath, Shown, TypeMismatch, Why,
    Cof,
    fn check_entered(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    fn meet_at(
    fn synth_by(
    Interval,
    Kan(Level),
    Pre,
    Proof,
    pub ahead: u32,
    pub faces: u32,
    pub fn check(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn check_form(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn check_part(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Tm> {
    pub fn meet(&mut self, cx: Cx, e: TmId, out: Out, ty: Val, goal: Goal) -> Res<Out> {
    pub fn meet_or(
    pub fn part(ty: Val) -> Goal {
    pub fn same_types(
    pub fn states_its_type(&self, cx: Cx, mut t: Tm) -> bool {
    pub fn switch_modes(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn synth(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
    pub fn synth_form(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
    pub fn synth_to_check(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
    pub fn ty(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Sort)> {
    pub fn type_of_a_value(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Sort)> {
    pub fn wanted(ty: Val) -> Goal {
    pub ty: Val,
    pub want: bool,
    TypeMismatch::OfATerm {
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The judgments, and which rule each form has (s4 §4.1).
/// What a term is checked against.
/// What stands where a type stands.
impl El<'_, '_> {
impl Goal {
pub enum Sort {
pub fn of_a_term(expected: Shown, actual: Shown, reason: Why) -> TypeMismatch {
pub struct Goal {
use antt_tree::finding::parts::CheckedOnly;
use antt_tree::finding::{
use antt_tree::made::Shows;
use antt_tree::syntax::{Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{Level, Node, Tm, Val};
use crate::wait::{Late, Site};
use crate::{Cx, El, Out, Res};
}
}
}
}
}
};
