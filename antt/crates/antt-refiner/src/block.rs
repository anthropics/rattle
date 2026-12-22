



















                                (Thing::Decl(d), Thing::Decl(f), by.map(closed).map(Box::new));
                                .take_while(|&k| k > 0);
                                closed_by,
                                constructor: Thing::OwnCon(d, k),
                                data,
                                function,
                                named_by: Thing::Decl(it),
                                through,
                                Vec::from_iter(way.map(|k| Thing::Decl(reached[k].0)));
                            .at(at);
                            let (data, function, closed_by) =
                            let closed = |k| ClosedByAConstructor {
                            let mut through =
                            let way = std::iter::successors(Some(next), |&k| Some(reached[k].1))
                            parameter,
                            parameter_is,
                            reached.push((to, next));
                            return NotASignature::InductionRecursion {
                            through.reverse();
                            ty,
                            }
                            };
                        .at(at))
                        .chain([ty])
                        .chain(tree[cons].iter().map(|c| c.ty)),
                        .for_each(|&g| self.members_named(g, all));
                        .iter()
                        .iter()
                        .map(|b| b.ty)
                        .map_err(|_| Finding::internal(at, what))?;
                        .or(sort.kan().err().map(|s| (it.binders.len(), at, s)));
                        .sortless
                        actual, ..
                        all.push((it, tree.pat_at(p), Some(k)));
                        antt_tree::names::where_bound(&self.decls.first, &k.to_string()),
                        before,
                        data: Thing::Decl(d),
                        Err(ExpectedType::ParameterOfABlockInNoUniverse {
                        Err(NotYetSupported::CofibrationParameterOfABlock { written_so }.at(at))
                        functions,
                        if members.contains(&to) && reached.iter().all(|it| it.0 != to) {
                        if to == d {
                        let (parameter, parameter_is, ty) = (None, Sortless::Proofs, None);
                        return proof(false);
                        self.quote(cx, dom),
                        self.with_ambient(header, |it| (it.declared_type, it.header) = (true, k));
                        | Node::Data(..)
                        | Node::Def(..)
                        | Node::Record(..)
                        | Node::Type(_)
                        }
                        }
                        }
                    &Matter::ExpectedRecord(ExpectedRecord::ProjectionAtNoRecord {
                    );
                    *u = (self.lift(cx, Role::Where, &whole, [dom, *u], at)?)
                    .at(at),
                    .collect();
                    .filter(|m| before.contains(m))
                    .iter()
                    .map(|&m| Thing::Decl(m))
                    _ => {}
                    ExpectedRecord::OpenAtNoRecord { opens, actual }.at(group)
                    false => {
                    for (to, _, by) in named(it) {
                    if let PatHead::Own(it, k) = head {
                    if sort == Sort::Proof {
                    it.binders.push((x, ty.tm));
                    it.cx = self.bind(it.cx, Called::Var(x), ty.val).0;
                    it.read_in.push(it.cx);
                    it.sortless = it
                    let (known, open) = (it.binders.len(), self.m.open_in_term(ty.tm));
                    let (ty, sort) = self.type_of_group(header, b.ty, &mut known)?;
                    let (whole, dom) = (
                    let header =
                    let header = self.mark_cx(it.cx, Told::Header(k - 1));
                    let opens = None;
                    let what = "an argument that cannot be closed";
                    next += 1;
                    Node::Var(_)
                    pats.extend(tree[c.pats.unwrap_or_default()].iter().filter_map(args));
                    pats.extend(tree[inner].iter().filter_map(args));
                    return Err(TypeMismatch::ParameterOfABlockWithoutAName.at(at));
                    return proof(true);
                    Scope::MutualBlockOnlyNeedsSplitting {
                    self.calls.heads.of_no_known_type.push(open == Open::Terms);
                    self.calls.heads.of_no_known_type.truncate(known);
                    self.m.meter.walk(members.len() as u64);
                    self.m.node(*u),
                    self.m.view(dom),
                    Some(group),
                    Text::Elim { cases, .. } => pats.extend(tree[cases].iter().map(|c| c.pat)),
                    Text::OwnCon(it, k) => all.push((it, tree.at(t), Some(k))),
                    Text::Sibling(it) => all.push((it, tree.at(t), None)),
                    texts.push(c.body);
                    tree[c.wheres]
                    tree[params]
                    true => {
                    types_at.push(at);
                    View::Interval | View::CofSort | View::ProofSort(_)
                    }
                    }
                    }
                    }
                    }
                    }
                    }),
                (
                ) => {
                );
                );
                );
                );
                .1;
                .count() as u32;
                .count() as u32;
                .filter(|a| matches!(a.kind, ArgKind::Explicit(_)))
                .filter(|it| it.is_none())
                .is_some_and(|told| told != (found.row, found.fixity))
                .iter()
                .iter()
                .shared_with(&self.looks.around().blocks)
                .skip(passed as usize)
                .splice(..0, own.iter().map(|it| self.m.text_of(it.0)));
                .telescope
                .unwrap_or_default()
                // (each member that is reached, with the one before it on a shortest way)
                [listed, Val::NONE],
                _ => no,
                _ => {}
                actual: self.show(cx, ty),
                before.extend(reached.iter().map(|it| it.0));
                crate::declined(at, "only the `open` line was checked in this run")
                cx.k,
                false => Ok(()),
                first = first.or(Some(at));
                for &x in &self.tree[b.vars] {
                for c in &tree[clauses] {
                forward = Some(
                functions.extend((!functions.contains(&Thing::Decl(f))).then_some(Thing::Decl(f)));
                if !plain && !sort {
                if b.kind == BinderKind::Cof {
                if b.vars.is_empty() {
                let (mut reached, mut next) = (vec![(f, 0)], 0);
                let at = self.tree.at(b.ty);
                let before = members
                let dom = self.m.pi_dom(ty);
                let item = Thing::Item(g);
                let item = Thing::Item(g);
                let mut known = None;
                let plain = matches!(
                let proof = |written_so| match of_a_type {
                let sort = matches!(
                let u = self.later(cx, *u);
                match tree[t] {
                opens: said.map(|it| it.0),
                out.tm,
                Pat::Con(head, inner) => {
                Pat::Record { parts, .. } => pats.extend(tree[parts].iter().map(|it| it.1)),
                Pat::Tuple(parts) => pats.extend(&tree[parts]),
                return Err(CannotInfer::OpenOfTwoRecords.at(self.tree.at(value)));
                return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                return Err(DependsOnUnadmitted::NotAdmitted { item }.at(self.tree.at(head)));
                return Err(TypeMismatch::WrongNumberOfArgumentsForAModule { takes, given }.at(at));
                self.lifts.answered = true;
                self.project_label(cx, (at, written), here, (name, None), FieldNamedBy::Open);
                self.take_failures()?;
                self.tree[self.tree[members][0]].kind
                t = inner;
                texts.extend(
                texts.push(ty);
                true
                true => self.by_signatures(Role::Assumed, &[it], made),
                ty = self.m.force(ty);
                ty = self.m.pi_cod(ty, u);
                while let Some(&(it, _)) = reached.get(next) {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                };
            (d, all)
            (self.m).hold_always(antt_values::hold::Held::Read(
            ));
            ..
            .collect();
            .implicit
            .iter()
            .map(|it| it.map(|_| How::ByArguments(0)))
            // (no term stands: the cases in the blocks' parameters are checked with each member)
            // (of a line that was not admitted nothing is known, and the check below says so)
            0 => self.declare_functions(block, members, made),
            _ => Binder::Term,
            _ => Err(self.mixed_block(members)),
            _ => {}
            _ if members.is_empty() => Ok(()),
            all if all == members.len() => self.data(members, made),
            all.push(t);
            ArgPat::Explicit(p) | ArgPat::Named(_, p) => Some(p),
            ArgPat::PassedOver { .. } => None,
            binders: Vec::new(),
            cx = self.bind(cx, Called::Var(x), a).0;
            cx: self.empty_cx(),
            d,
            DeclKind::Data { params, ty, cons } => {
            DeclKind::Function { ty, clauses } => {
            DeclKind::Mutual(members) if !members.is_empty() => {
            DeclKind::Open { value, .. } => texts.push(value),
            defines,
            defines,
            determined,
            false => Ok(()),
            first_function: Thing::Decl(first),
            fixity,
            for (f, at, _) in named(d).filter(|it| !is_data(it.0)) {
            for (k, u) in args.iter_mut().enumerate() {
            for b in &self.tree[block.params] {
            found.iter_mut().for_each(|it| it.labels.clear());
            group = Some(written);
            here = (self.valued(cx, found.0), found.1);
            if call.tag() != Tag::Call {
            if let (Some(at), None) = (first, &forward) {
            if let Node::Moved(inner, []) = self.m.node(t) {
            if row.kernel == Kernel::Unadmitted {
            if takes != given && row.kernel != Kernel::Unadmitted {
            it.ahead
            it.labels
            kind => kind,
            labels: steps.iter().map(|it| self.m.text_of(it.0)).collect(),
            let (mut functions, mut before, mut first) = (Vec::new(), Vec::new(), None);
            let (x, binder) = (self.name(self.tree[x].name), self.binder_for(a));
            let a = self.eval(cx, self.m.terms.children(pi)[0]);
            let call = self.m.open(out.val);
            let found =
            let found = ExpectedRecord::OpenAtNoRecord {
            let found = found.map_err(|no| match (&no.matter, group) {
            let given = self.tree[args]
            let it = DependsOnUnadmitted::OpenedRecordNotAdmitted { record };
            let labels = tree[it.under].iter().chain([&it.field]);
            let labels = Vec::from_iter(labels.map(|l| (self.name(l.name), l.at)));
            let listed = self.m.step(call);
            let mut all = Vec::new();
            let mut ty = self.m.def_type(g, Lenv::new(levels, cx.k.held()));
            let noted = self.told.hovers.len();
            let operator = Thing::Text(it.name.name);
            let passed = self.terms_given(g, passes).unwrap_or(shared);
            let row = self.looks.row(g);
            let shared = row
            let takes = row
            let x = self.name(self.tree[x].name);
            made.signature = Signature::Admitted;
            match tree[p] {
            names,
            names,
            Node::CofSort => Binder::Cof,
            Node::Interval => Binder::Dim,
            Node::PrfSort(phi) => Binder::Proof(phi),
            None => self.lifts.lines.push((d, rows(&found))),
            Ok(())
            open: None,
            out.tm = self.quote(cx, listed);
            passes_on = (args.is_empty() && !passes.steps.is_empty()).then_some(g);
            places,
            places: Places::default(),
            read_in: Vec::new(),
            record,
            return Err(found.at(at).waiting_on(self.waits_on(inside)));
            return Err(it.at(self.tree.at(value)));
            return Err(Scope::RecordOfAnOpenIsNotTold { operator }.at(it.name.at));
            return found;
            return match self.mode.allow_holes {
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return self.listing(&shared, d, value, mark, made);
            return shared.cx;
            row,
            self.add_places(block.params, &mut it.places);
            self.ask_dropped()?;
            self.ask_dropped_that_is_closed()?;
            self.calls.heads.left_open |= !self.nothing_open();
            self.eval(cx, unit),
            self.forget_read(before, Rule::OpensAName);
            self.forget_read(before, Rule::PassesOn);
            self.lifts_back_to(stands);
            self.lifts_back_to_but_for(it.ty, stands);
            self.m.out().lam(x, binder, t)
            self.m.out().pi(x, a, t)
            self.matches.back_to(Default::default());
            self.members_named(d, &mut all);
            self.opened_name(cx, at, (out, ty), &labels)
            self.the_last_field_counts(noted, None);
            self.with_ambient(cx, |it| it.listing = true),
            Some(_) => {}
            Some(before) if before.1 != rows(&found) => {
            sortless: None,
            t = *self.m.terms.children(t).last().expect("a binder");
            tree.walk(t, |t| {
            true => {
            ty: self.finished(ty),
            unreachable!("an open line")
            unreachable!("an open line")
            value,
            value,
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
            });
            })?;
            };
            };
        &mut self,
        &mut self,
        &mut self,
        (all, t)
        (made.signature, made.unsolved) = (Signature::Admitted, self.unsolved(mark));
        (names, said): (List<Listed>, Option<(Thing, Kernel)>),
        (out, ty): (Out, Val),
        );
        .at(self.tree[first].name.at)
        at: Place,
        cx
        cx: Cx,
        cx: Cx,
        d: DeclId,
        e: TmId,
        else {
        else {
        for &d in members.iter().filter(|&&d| is_data(d)) {
        for (&(x, _), pi) in shared.binders.iter().zip(self.beneath(ty, shared.len()).0) {
        for (block, k) in self.tree[self.tree.blocks].iter().zip(1..) {
        for _ in 0..n {
        for it in &mut found {
        for t in texts {
        found?;
        if !defines {
        if !defines {
        if !made.unsolved.is_empty() {
        if !said.is_none_or(is) || self.m.record_fields(inside).is_none() {
        if holes || self.m.terms.hole(it.ty) {
        if let Node::Def(g, levels) = self.m.node(f) {
        if let Some((it, _)) = self.tree[names].iter().zip(&found).find(other) {
        if let Some((record, Kernel::Unadmitted)) = said {
        if let Some(found) = forward {
        if let Some(g) = passes_on {
        if let Text::Global(g, passes) = self.tree[head] {
        if lists {
        if self.holes_met() > 0 {
        if self.holes_met() > 0 || !made.unsolved.is_empty() {
        if self.mode.ask == Ask::UpToTheOpen {
        if self.symbols(top).is_empty() && shared.binders.iter().all(|it| !self.m.terms.hole(it.1))
        it.open = open.map(|k| (k, types_at[k]));
        labels: &[(Name, Place)],
        let ((head, args), cx, at) = (self.head_and_args(value), shared.cx, self.tree.at(value));
        let (_, row, fixity) = steps[steps.len() - 1];
        let (body, empty) = (self.lam_shared(&shared, out.tm), self.empty_cx());
        let (decl, mark) = (self.tree[d], self.mark());
        let (f, mut args) = antt_values::data::spine(self.m.terms, t);
        let (goal, reading) = (
        let (mut texts, mut pats) = (Vec::new(), Vec::new());
        let (out, ty) = self.opened_value(shared.cx, d)?;
        let (own, (out, ty)) = (self.lifts.steps.take().unwrap_or_default(), read?);
        let (ty, places) = (self.pi_shared(shared, unit), shared.places.clone());
        let all = Map::from_iter(members.iter().map(each));
        let all = Vec::from_iter((0..shared.len() as u32).rev().map(|x| self.m.out().var(x)));
        let args = |it: &ArgPat| match *it {
        let at = self.tree.at(e);
        let before = self.read.mark();
        let before = self.read.mark();
        let body = self.lam_shared(shared, body);
        let body = self.m.out().app(f, &args);
        let body = self.m.zonk(empty.k, body);
        let body = self.with_types_named(&[], body, self.tree[it.d].name.at)?;
        let data = |d: &&DeclId| matches!(self.tree[**d].kind, DeclKind::Data { .. });
        let DeclKind::Open {
        let DeclKind::Open {
        let determined = places
        let each = |&d| {
        let each = |it: &Listed| {
        let first = *members.iter().find(|&&d| !is_data(d)).expect("a function");
        let first = match self.tree[self.tree.root()].kind {
        let found: Res = labels.iter().try_for_each(|&(name, written)| {
        let holes = params.any(|it| self.has_a_hole(it.ty));
        let inside = self.m.former(inside);
        let inside = self.unwrapped(cx, at, out, ty)?.1;
        let is = |(_, it)| matches!(self.m.view(inside), View::Record(r, ..) if it == Kernel::Record(self.m.outer_id(r.0).1));
        let is_data = |d: DeclId| matches!(tree[d].kind, DeclKind::Data { .. });
        let it = self.stated(&shared, d, ty, Places::default())?;
        let it = Stated {
        let kernel = self.put_plain(&it, body, None)?.0;
        let kernel = self.put_plain(&it, body, None)?.0;
        let lists = defines && names.is_empty();
        let mut all = Vec::new();
        let mut cx = top;
        let mut forward = None;
        let mut found = self.opened_fields(cx, value, (out, ty), (names, said))?;
        let mut group = None;
        let mut it = Shared {
        let mut out = self.check(reading, value, Goal::wanted(goal))?;
        let mut params = (self.tree[self.tree.blocks].iter()).flat_map(|it| &self.tree[it.params]);
        let mut passes_on = None;
        let mut types_at = Vec::new();
        let named = |d| all.get(&d).into_iter().flatten().copied();
        let of_a_type = matches!(first, DeclKind::Data { .. } | DeclKind::Record { .. });
        let open = (it.binders.iter()).position(|b| self.m.first_in_term(b.1).is_some());
        let other = |(it, found): &(&Listed, &Opened)| {
        let outer = self.lifts.steps.replace(Vec::new());
        let read = self.synth(reading, value, true);
        let reading = self.with_ambient(cx, |it| it.opens_a_name = !defines);
        let rows = |all: &[Opened]| Vec::from_iter(all.iter().map(|it| it.row));
        let said = record.map(|g| (Thing::Item(g), self.looks.row(g).kernel));
        let shared = self.shared()?;
        let stands = self.lifts_mark();
        let steps = std::mem::replace(&mut self.lifts.steps, outer).expect("steps");
        let t = self.with_computed_solutions(cx, out.tm, false);
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let ty = self.quote(shared.cx, ty);
        let unit = self.mk(Node::RecTy(Labels(0), &[]));
        made.rows = vec![self.row(&it, Kernel::Unadmitted)];
        made.rows = vec![self.row(&it, Kernel::Unadmitted)];
        made.rows[0].kernel = kernel;
        made.rows[0].kernel = kernel;
        made.signature = Signature::Admitted;
        made.signature = Signature::HasHoles;
        made.unsolved = self.unsolved(mark);
        made: &mut Made,
        mark: Mark,
        match asked && self.mode.ask == Ask::UpToTheOpen {
        match members.iter().filter(data).count() {
        match self.lifts.lines.iter().find(|it| it.0 == d) {
        match self.m.node(dom) {
        match tree[d].kind {
        mut here: (Out, Val),
        Ok(())
        Ok(())
        Ok((out, ty))
        Ok(it)
        Ok(Opened {
        Scope::MutualBlockOfDataAndDefinitions {
        self.ask_dropped()?;
        self.ask_dropped()?;
        self.binders.len()
        self.check_forms()?;
        self.check_forms()?;
        self.lift_solutions(body)?;
        self.lifts.for_a_twin = lists;
        self.lifts.opened = Some(found);
        self.lifts.steps = (!defines).then(Vec::new);
        self.m.meter.probe();
        self.m.out().app(f, &all)
        self.note_closed_type(body, it.ty, shared.cx.k.held());
        self.tell_opened(d.ix() + 1 == self.tree.decls(), found, self.tree.at(value))?;
        self.text_ends(mark)?;
        self.text_ends(mark)?;
        self.told.fields_opened.clear();
        self.told.fields_opened.push(here.0.tm);
        shared.binders.iter().rev().fold(t, |t, &(x, a)| {
        shared.binders.iter().rev().fold(t, |t, &(x, a)| {
        shared: &Shared,
        tree[names].iter().map(each).collect()
        value: TmId,
        while let Some(p) = pats.pop() {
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
        }
        }
        }
        } = decl.kind
        } = self.tree[d].kind
        })
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Res {
    ) -> Res<Opened> {
    ) -> Res<Vec<Opened>> {
    /// A block of data types and functions is refused by what its members name (s4 §4.12).
    /// A closed term at the blocks' variables, in their context.
    /// An `open` line among declarations (s4 §4.12).
    /// each with its type, under those before it
    /// Tells what a line names. A run that is made for this line alone ends here.
    /// The binder that a Π's domain asks of a λ.
    /// The blocks' parameters, which each group reads (s4 §4.12).
    /// The definition that takes the parameters of a `module` line, or lists the terms of a `use` line.
    /// The first `n` binders of a closed type or term, and what stands beneath them.
    /// the first that lies in no universe, with the place of its type
    /// the first whose type the headers leave open, with the place of its type
    /// The members that a declaration names, each with the place, and the constructor by which it does.
    /// The value of an `open` line and its type, a record type with the fields that are listed.
    /// What each listed name is, of a term in hand whose text is `e`. `said`: the record that a host names.
    /// What the labels lead to, with all the projections on the way.
    /// Where bodies are read: under the symbols of `top`, with the blocks' parameters at the types that the closed type `ty` gives them.
    /// where each type was read
    ArgKind, ArgPat, BinderKind, DeclId, DeclKind, List, Opened as Listed, Pat, PatHead,
    CannotInfer, DependsOnUnadmitted, ExpectedRecord, ExpectedType, Mark as Told, Matter,
    fn listing(
    fn members_named(&self, d: DeclId, all: &mut Vec<(DeclId, Place, Option<u32>)>) {
    fn mixed_block(&mut self, members: &[DeclId]) -> Finding {
    NotASignature, NotYetSupported, Scope, Thing, TypeMismatch,
    pub binders: Vec<(Var, Tm)>,
    pub cx: Cx,
    pub fn at_shared(&mut self, shared: &Shared, f: Tm) -> Tm {
    pub fn beneath(&self, mut t: Tm, n: usize) -> (Vec<Tm>, Tm) {
    pub fn binder_for(&self, dom: Tm) -> Binder {
    pub fn lam_shared(&mut self, shared: &Shared, t: Tm) -> Tm {
    pub fn len(&self) -> usize {
    pub fn mutual(&mut self, block: DeclId, members: &[DeclId], made: &mut Made) -> Res {
    pub fn open_line(&mut self, d: DeclId, made: &mut Made) -> Res {
    pub fn opened_fields(
    pub fn opened_name(
    pub fn opened_value(&mut self, cx: Cx, d: DeclId) -> Res<(Out, Val)> {
    pub fn pi_shared(&mut self, shared: &Shared, t: Tm) -> Tm {
    pub fn shared(&mut self) -> Res<Shared> {
    pub fn tell_opened(&mut self, asked: bool, found: Vec<Opened>, at: Place) -> Res {
    pub fn under_guard(&mut self, shared: &Shared, top: Cx, ty: Tm) -> Cx {
    pub open: Option<(usize, Place)>,
    pub places: Places,
    pub read_in: Vec<Cx>,
    pub sortless: Option<(usize, Place, Sortless)>,
    Tm as Text, TmId, Var,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Blocks' parameters, `mutual` functions and `open` lines (s4 §4.12).
/// The parameters of the blocks around the group.
impl El<'_, '_> {
impl Shared {
pub struct Shared {
use antt_tree::finding::parts::{ClosedByAConstructor, FieldNamedBy, Sortless};
use antt_tree::finding::{
use antt_tree::made::{Ask, Made, Opened, Role, Signature};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::{
use antt_tree::{Finding, Place};
use antt_values::hash::Map;
use antt_values::{Binder, Labels, Lenv, Name, Node, Open, Tag, Tm, Val, View};
use crate::decl::{Places, Stated};
use crate::text::Rule;
use crate::wait::Mark;
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
}
}
}
};
};
