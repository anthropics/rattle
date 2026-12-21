// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions: signature, skeleton, body, items (s4 §4.9).

use crate::block::Shared;
use crate::face::Carried;
use crate::items::Body;
use crate::lam::binder_at;
use crate::skeleton::Implicit;
use crate::text::{HOLE, Holds, ITSELF};
use crate::wait::{Ends, Mark, On};
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
use antt_tree::finding::parts::BinderSort;
use antt_tree::finding::{
    ExpectedFunctionType, ExpectedType, LevelOrigin, Mark as Marked, Meets, Meta, Scope, Thing,
    TypeMismatch, Unsolved,
};
use antt_tree::made::{Ask, Dead, Declared, Made, NoteKind, Phase, Role, Signature};
use antt_tree::rows::{self, How, Kernel};
use antt_tree::syntax::{
    ArgLabel, ArgPat, Binder as Written, BinderKind, Clause, DeclId, DeclKind, List, Named, Origin,
    Pat, Tm as Text, TmId, Var,
};
use antt_tree::{Finding, Place};
use antt_values::{FIRST_BLANK, Levels, Name, Node, Tag, Tm, Val, View};

#[derive(Default)]
pub struct State {
    pub holds: Holds,
    /// the whole name of the group's first declaration
    pub first: String,
    /// what the group's `unfolding` lines assume
    pub line: Vec<antt_values::SymId>,
    /// of functions, past the blocks' parameters
    skeletons: Vec<(DeclId, u32)>,
    /// the indices of terms in faces against those of their positions, which the kernel compares
    pub landings: Vec<(Cx, [Val; 2], Place)>,
    /// the data type or record stands, though what is derived from it was refused
    pub stands: bool,
    /// each member of the block has its own tree
    pub apart: bool,
    /// of a record's fields
    fields: Vec<(Var, u32)>,
    /// the types of the functions whose bodies are read; whether all are statements, once that is asked
    pub typed: Vec<(Cx, Val)>,
    pub proves: Option<bool>,
}

/// The places of a declared telescope, as they are written.
#[derive(Clone, Default)]
pub struct Places {
    pub implicit: Vec<Option<Implicit>>,
    /// where each is bound
    pub at: Vec<Place>,
}

/// A signature that has been read, closed over the blocks' parameters.
pub struct Stated {
    pub d: DeclId,
    pub ty: Tm,
    pub places: Places,
    pub determined: Vec<Option<How>>,
}

pub fn binder_sort(sort: Sort) -> Option<BinderSort> {
    match sort {
        Sort::Interval => Some(BinderSort::Interval),
        Sort::Cof => Some(BinderSort::Cofibrations),
        Sort::Proof => Some(BinderSort::Proofs),
        Sort::Kan(_) | Sort::Pre => None,
    }
}

impl El<'_, '_> {
    /// Before anything of the group is read.
    pub fn begin_group(&mut self) {
        let root = self.tree.root();
        self.decls.holds = Holds::of(self.tree);
        self.decls.first = self.whole_name(root);
        let elim = |t| matches!(self.tree[TmId::new(t)], Text::Elim { .. });
        if self.tree.calls() > 0 || (0..self.tree.tms()).any(elim) {
            self.m.hand_ages_on();
        }
        self.sketch &= self.group_holds(HOLE);
        self.leaves = !self.sketch;
        self.m.names_atoms = self.wording || self.sketch;
    }

    /// As it is declared, without its module.
    pub fn own_name(&self, d: DeclId) -> String {
        use antt_tree::names::Made::Generated;
        let name = self.tree.name(self.tree[d].name.name);
        match self.tree[d].origin {
            Origin::Generated if Generated.above(name).is_none() => Generated.below(name),
            _ => name.into(),
        }
    }

    pub fn whole_name(&self, d: DeclId) -> String {
        let prefix = &self.looks.around().prefix;
        match self.tree[d].origin {
            Origin::Generated => [prefix, &*self.own_name(d)].concat(),
            _ => [prefix, self.tree.name(self.tree[d].name.name)].concat(),
        }
    }

    /// The declaration whose level parameters are in scope: of a block, the first member.
    pub fn has_the_levels(&self, cx: Cx) -> DeclId {
        let d = self.ambient(cx).decl;
        match self.tree[d].kind {
            DeclKind::Mutual(members) => self.tree[members][0],
            _ => d,
        }
    }

    /// The group's level parameters, standing for themselves.
    pub fn own_levels(&mut self) -> Levels {
        let n = self.level_names().len() as u32;
        self.m.out().identity(n)
    }

    /// Of a function of the group, past the blocks' parameters.
    pub fn skeleton_of(&self, d: DeclId) -> u32 {
        let found = self.decls.skeletons.iter().find(|it| it.0 == d);
        found.map_or(0, |it| it.1)
    }

    /// Of a variable that stands for an earlier field of the record that is declared.
    pub fn skeleton_of_var(&self, x: Var) -> u32 {
        let found = self.decls.fields.iter().find(|it| it.0 == x);
        found.map_or(0, |it| it.1)
    }

    pub fn are_of_a_signature(&self, ahead: u32) -> bool {
        let holds = |from: u32| (from..from + self.places(from).count() as u32).contains(&ahead);
        self.decls.skeletons.iter().any(|it| holds(it.1))
    }

    pub fn field_has_skeleton(&mut self, x: Var, places: &Places) {
        let skeleton = self.skeleton(&places.implicit);
        self.decls
            .fields
            .extend((skeleton != 0).then_some((x, skeleton)));
    }

    pub fn add_places(&mut self, binders: List<Written>, to: &mut Places) {
        for b in &self.tree[binders] {
            let instance = b.kind == BinderKind::Instance;
            let hidden = instance || b.kind == BinderKind::Implicit;
            if b.vars.is_empty() {
                to.implicit.push(None);
                to.at.push(self.tree.at(b.ty));
            }
            for &x in &self.tree[b.vars] {
                let name = self.name(self.tree[x].name);
                to.implicit
                    .push(hidden.then_some(Implicit { name, instance }));
                to.at.push(self.tree[x].at);
            }
        }
    }

    /// The places of the leading Πs of a type.
    pub fn add_leading_places(&mut self, mut ty: TmId, to: &mut Places) {
        while let Text::Pi(binders, cod) = self.tree[ty] {
            self.add_places(binders, to);
            ty = cod;
        }
    }

    pub fn declared(
        &self,
        place: Place,
        kernel: Kernel,
        places: &Places,
        determined: &[Option<How>],
    ) -> Declared {
        let each = |it: &Option<Implicit>| {
            let (name, instance) = (self.m.text_of(it.as_ref()?.name), it.as_ref()?.instance);
            Some(rows::Implicit { name, instance })
        };
        Declared {
            place,
            kernel,
            telescope: places.implicit.iter().map(each).collect(),
            determined: determined.to_vec(),
        }
    }

    /// A function's signature, in the context where it is declared.
    pub fn signature(&mut self, cx: Cx, d: DeclId) -> Res<(Out, Sort, Places)> {
        let DeclKind::Function { ty, .. } = self.tree[d].kind else {
            unreachable!("a function")
        };
        let mut places = Places::default();
        self.add_leading_places(ty, &mut places);
        let skeleton = self.skeleton(&places.implicit);
        self.decls.skeletons.retain(|it| it.0 != d);
        self.decls.skeletons.push((d, skeleton));
        let cx = self.with_ambient(cx, |it| it.declared_type = true);
        let (out, sort) = self.ty_declared(cx, ty)?;
        match binder_sort(sort) {
            Some(signature_is) => {
                Err(ExpectedType::SignatureIsABinderSort { signature_is }.at(self.tree.at(ty)))
            }
            None => Ok((out, sort, places)),
        }
    }

    /// The end of a text after which nothing can decide what is open in it.
    pub fn text_ends(&mut self, mark: Mark) -> Res {
        self.horizon(mark, Ends::TheWhole)?;
        self.levels_hold(mark)
    }

    /// The signature closed over the blocks' parameters, and what determines its implicit places.
    pub fn stated(&mut self, shared: &Shared, d: DeclId, ty: Tm, own: Places) -> Res<Stated> {
        let (empty, mut places) = (self.empty_cx(), shared.places.clone());
        places.implicit.extend(own.implicit);
        places.at.extend(own.at);
        let ty = self.pi_shared(shared, ty);
        let ty = self.computed_for_a_twin(ty);
        let ty = self.finished(ty);
        let determined = match self.holes_met() {
            0 => self.determined_signature(empty, d, ty, &places, shared.len())?,
            _ => Vec::new(),
        };
        Ok(Stated {
            d,
            ty,
            places,
            determined,
        })
    }

    pub fn row(&self, it: &Stated, kernel: Kernel) -> Declared {
        self.declared(self.tree[it.d].name.at, kernel, &it.places, &it.determined)
    }

    /// A function, or those of the `mutual` block `group`: one task, one symbol (s4 §4.9, §4.12).
    pub fn declare_functions(&mut self, group: DeclId, members: &[DeclId], made: &mut Made) -> Res {
        let (mut no_pattern, sketch) = (None, self.sketch);
        let found = self.declare(group, members, made, &mut no_pattern);
        self.sketch = sketch;
        self.reads_a_statement(None);
        no_pattern.map_or(found, Err)
    }

    /// `no_pattern`: the refusal of a definition that heads a pattern. It comes first, and the signature is read all the same.
    fn declare(
        &mut self,
        group: DeclId,
        members: &[DeclId],
        made: &mut Made,
        no_pattern: &mut Option<Finding>,
    ) -> Res {
        let (sealing, mark, alone) = (self.tree[group].sealing, self.mark(), group == members[0]);
        self.may_be_a_pattern(group, !alone)?;
        // (signatures with no hole may stand, so they are read as finished text)
        let (tree, sketch) = (self.tree, self.sketch);
        let params = tree[tree.blocks].iter().flat_map(|it| &tree[it.params]);
        let types = members.iter().filter_map(|&d| match tree[d].kind {
            DeclKind::Function { ty, .. } => Some(ty),
            _ => None,
        });
        let texts = Vec::from_iter(params.map(|it| it.ty).chain(types));
        self.sketch &= texts.iter().any(|&t| self.has_a_hole(t));
        self.reads_a_statement(Some(&texts));
        self.lifts.for_a_twin = alone && self.may_have_a_twin(group);
        self.lifts.states = self.lifts.for_a_twin;
        let shared = self.shared()?;
        if sealing.unfoldable && !sealing.opaque && sealing.unfolding.is_empty() {
            let (definition, at) = (Thing::Decl(group), self.tree[group].name.at);
            return Err(match alone {
                true => Scope::MarkedUnfoldableAndUnfoldsAlready { definition }.at(at),
                false => Scope::MutualBlockMarkedUnfoldableAndUnfoldsAlready.at(at),
            });
        }
        let guard = self.guard(sealing.unfolding)?;
        self.decls.line = guard.clone();
        *no_pattern = self.write_out_the_patterns().err();
        let (own_text, mut read) = (self.mark(), Vec::new());
        let shared_levels = own_text.levels;
        for &d in members {
            self.same_levels(shared.cx, d, members[0])?;
            read.push(self.signature(shared.cx, d)?);
            if !alone {
                self.horizon(mark, Ends::ForLater)?;
            }
        }
        self.text_ends(mark)?;
        self.sketch = sketch;
        self.reads_a_statement(None);
        let (open, holes) = (self.unsolved(mark), self.holes_met() > 0);
        let plain = !sealing.opaque && sealing.unfolding.is_empty() && !sealing.axiom;
        let settled = (shared.binders.iter()).all(|it| self.m.first_in_term(it.1).is_none());
        let by_the_body = alone && plain && settled && !holes && !self.group_holds(ITSELF);
        let own = |it: &Unsolved| matches!(it.open, Meta::Level(k) if k >= shared_levels && !self.is_at_a_blocks_level(k));
        // (nor may a constructor's have become another blank)
        let own = open.iter().all(own)
            && (open.is_empty()
                || !(shared_levels..self.mark().levels).any(|k| {
                    let l = self.m.level_param(FIRST_BLANK + k);
                    let l = self.m.solved_level(l);
                    self.m.terms.has_blank(l) && self.is_stated_at_a_blocks_level(k)
                }));
        let left_a_level = !open.is_empty();
        // (the universe of a hole is owed by no one, but a signature that names it is not determined)
        let mut named = Vec::new();
        for it in read.iter().filter(|_| holes) {
            let sig = self.m.zonk(shared.cx.k, it.0.tm);
            self.all_open(sig, &mut named);
        }
        let determined = open.is_empty() && !named.iter().any(|it| matches!(it, On::Level(_)));
        if !(determined || by_the_body && own) {
            (made.signature, made.unsolved) = (Signature::HasHoles, open);
            return Ok(());
        }
        let as_written = read[0].1 == Sort::Pre;
        let stated = |(&d, (sig, _, own)): (_, (Out, _, _))| self.stated(&shared, d, sig.tm, own);
        let mut all = members
            .iter()
            .zip(read)
            .map(stated)
            .collect::<Res<Vec<_>>>()?;
        made.rows = Vec::from_iter(all.iter().map(|it| self.row(it, Kernel::Unadmitted)));
        let bodiless = sealing.axiom || self.mode.ask == Ask::Statement;
        made.signature = match holes || left_a_level {
            true => Signature::HasHoles,
            false => Signature::Admitted,
        };
        if holes && (bodiless || !alone) || no_pattern.is_some() {
            return Ok(());
        }
        if let (true, DeclKind::Function { ty, .. }) = (sealing.axiom, self.tree[group].kind)
            && (shared.sortless.is_some() || as_written)
        {
            let axiom = Thing::Decl(group);
            let found = ExpectedType::TypeOfAnAxiomIsAPretype { axiom, as_written };
            return Err(found.at(self.tree.at(ty)));
        }
        if made.signature == Signature::Admitted {
            self.ask_dropped()?;
            self.check_forms()?;
        }
        if sealing.axiom {
            let put = self.by_signatures(Role::Declared, &all, made);
            return put.inspect_err(|_| made.signature = Signature::Rejected);
        }
        self.lifts.for_a_twin &= !self.sketch && self.body_may_be_short(group);
        self.lifts.states = false;
        let top = self.empty_cx();
        let top = self.unfolding(top, &guard);
        let (stands, cx) = (self.looks.mark(), self.under_guard(&shared, top, all[0].ty));
        let (mut bodies, owed) = (vec![None; all.len()], self.owed_so_far());
        self.phase(Phase::Terms);
        if !bodiless {
            self.m.hold_these_first();
            let own = |it: &Stated| (it.d, self.eval(cx, self.beneath(it.ty, shared.len()).1));
            let typed = Vec::from_iter(all.iter().map(own));
            self.decls.typed = Vec::from_iter(typed.iter().map(|it| (cx, it.1)));
            let read = match alone {
                true => {
                    vec![self.unread(|el| el.body(cx, group, typed[0].1, &el.decls.first.clone()))?]
                }
                false => self.unread(|el| el.clauses_together(cx, &typed))?,
            };
            self.text_ends(mark)?;
            self.a_clause_was_left_open()?;
            made.unsolved = self.unsolved_in_a_body(mark, own_text);
            if self.guessing && !sealing.pattern {
                return Ok(());
            }
            self.phase(Phase::Zonking);
            all.iter_mut().for_each(|it| it.ty = self.finished(it.ty));
            // (what fills a hole may decide or move a level that the signature leaves to the body)
            let moves = self.m.terms.hole(all[0].ty) || left_a_level && self.tree.calls() > 0;
            if left_a_level && made.unsolved.is_empty() && !(moves && self.holes_met() > 0) {
                if self.holes_met() > 0 {
                    self.check_forms()?;
                }
                made.signature = Signature::Admitted;
            }
            if self.holes_met() > 0 || !made.unsolved.is_empty() || self.decls.apart {
                if let (true, DeclKind::Function { ty, .. }) = (
                    left_a_level && moves && self.holes_met() > 0,
                    self.tree[group].kind,
                ) {
                    self.note(self.tree.at(ty), NoteKind::SignatureNotAdmitted, Vec::new());
                    self.forget_the_clauses();
                }
                let stand = made.unsolved.is_empty() && !moves;
                made.lifted = Some(stands);
                if self.mode.allow_holes && !holes && stand {
                    self.ask_the_first_dropped(owed)?;
                    let put = self.by_signatures(Role::Assumed, &all, made);
                    put.inspect_err(|_| made.signature = Signature::Rejected)?;
                }
                return Ok(());
            }
            for ((body, read), it) in bodies.iter_mut().zip(read).zip(&all) {
                let closed = self.lam_shared(&shared, read);
                self.lift_solutions(closed)?;
                let closed = self.computed_for_a_twin(closed);
                let closed = self.m.zonk(top.k, closed);
                let closed = self.with_types_named(&guard, closed, self.tree[it.d].name.at)?;
                self.note_closed_type(closed, it.ty, cx.k.held());
                *body = Some(closed);
            }
        }
        self.ask_dropped()?;
        if let (true, Some(body)) = (alone, bodies[0]) {
            made.uses = self.uses(&shared, all[0].ty, body);
        }
        // (the kernel's room is not added to ours)
        let quiet = !(self.wording || self.sketch || self.mode.hovers || sealing.pattern);
        if quiet
            && self.no_clause_is_noted()
            && self.nothing_is_read_again()
            && self.nothing_is_told()
        {
            self.m.forget_values();
        }
        let shown = (!sealing.opaque || sealing.unfoldable) && !self.has_a_hole_on_its_line(group);
        let private = all.iter().filter(|it| self.tree[it.d].private);
        let private = Vec::from_iter(private.map(|it| it.ty));
        for (it, body) in all.iter().zip(&bodies) {
            let its_type = self.shows_nothing_hidden(it.d, (&[it.ty], &[]), None);
            its_type.inspect_err(|_| made.signature = Signature::Rejected)?;
            if let Some(body) = body.filter(|_| shown) {
                let line = (&guard[..], sealing.unfoldable, it.ty);
                self.shows_nothing_hidden(it.d, (&[body], &private), Some(line))?;
            }
        }
        let symbol = self.own_symbol(group, members, &guard)?;
        let (mut kernels, mut stand_for) = (Vec::new(), Vec::new());
        for (it, body) in all.iter().zip(bodies) {
            let (kernel, stands_for) = match body {
                Some(body) if !sealing.opaque && guard.is_empty() => {
                    self.put_plain(it, body, made.uses.as_deref())?
                }
                _ => self.put_sealed(it, body, &guard, symbol)?,
            };
            kernels.push(kernel);
            let ty = self.beneath(it.ty, shared.len()).1;
            stand_for.push((it.d, [self.at_shared(&shared, stands_for), ty]));
        }
        if let (true, Kernel::Def(f) | Kernel::Sealed(f)) = (sealing.pattern, kernels[0]) {
            self.is_a_pattern(&all[0], shared.len(), f)?;
        }
        if !bodiless {
            self.in_phase(Phase::Confirmation, |el| el.check_clauses(cx, &stand_for))?;
        }
        self.check_forms()?;
        (made.rows.iter_mut().zip(kernels)).for_each(|(row, kernel)| row.kernel = kernel);
        Ok(())
