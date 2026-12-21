// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tuples, records, projections and updates (s4 §4.5, §4.6).

use crate::call::Infers;
use crate::hover::Noted;
use crate::lam::Part;
use crate::wait::{On, Role, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, told};
use antt_tree::finding::parts::FieldNamedBy;
use antt_tree::finding::{
    BlankOrigin, ExpectedRecord, Kind as Refused, Scope as OutOfScope, Shown, Thing, TypeMismatch,
};
use antt_tree::made::Hovered;
use antt_tree::rows::{Fixity, Kernel};
use antt_tree::syntax::{Label, List, Pat, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Kind, Labels, Name, Node, RecId, Tm, Val, View};

#[derive(Default)]
pub struct State {
    /// the data declarations that have literals (literal.rs)
    pub bound: [Option<Option<u32>>; 3],
    /// the numerals that are written out in constructors, by the successor (literal.rs)
    pub unary: antt_values::hash::Map<ConId, Vec<Tm>>,
    /// the types of binder groups, each in its context (former.rs)
    pub groups: Vec<(Out, crate::Sort, Cx)>,
    /// of a declared record's field: whether it is hidden here, and its skeleton
    fields: antt_values::hash::Map<(RecId, usize), (bool, u32)>,
}

/// A record type in head form.
#[derive(Clone, Copy)]
struct Shape<'h> {
    ty: Val,
    tele: &'h [Tm],
    labels: Labels,
    names: &'h [Name],
    declared: Option<RecId>,
}

/// A field that an update gives: the labels that lead to it, and where they are written.
type Given = (Vec<Name>, Label, TmId);

fn bare(name: Name) -> Thing {
    Thing::Bare(told::sym(name))
}

fn not_a_field(
    label: Thing,
    of: Shown,
    declared: Option<RecId>,
    updated: Option<Shown>,
) -> TypeMismatch {
    match declared {
        Some(_) => TypeMismatch::NotAFieldOfTheRecord {
            label,
            expected: of,
            updated,
        },
        None => TypeMismatch::NotAField { label, of },
    }
}

type Way = (Vec<Name>, Option<Fixity>);

impl<'h> El<'_, 'h> {
    /// The label that is this number.
    fn number(&mut self, k: usize) -> Name {
        self.m.out().position(k)
    }

    pub fn product_labels(&mut self, n: usize) -> Labels {
        self.m.out().positions(n)
    }

    fn shape(&mut self, ty: Val) -> Option<Shape<'h>> {
        let (declared, labels, tele) = match self.m.view(ty) {
            View::RecTy(labels, tele) => (None, labels, tele),
            View::Record(r, ..) => {
                let it = self.m.record(r);
                (Some(r), it.labels, &*it.fields)
            }
            _ => return None,
        };
        let names = self.m.terms.labels(labels);
        Some(Shape {
            ty,
            tele,
            labels,
            names,
            declared,
        })
    }

    fn is_product(&mut self, s: Shape) -> bool {
        s.declared.is_none() && s.tele.len() >= 2 && s.labels == self.product_labels(s.tele.len())
    }

    /// How a finding names a declared record or data type.
    pub fn thing_of_type(&mut self, ty: Val) -> Thing {
        let it = match self.m.view(ty) {
            View::Data(d, sort, ..) => {
                let data = self.m.outer_id(d.0).1;
                Kernel::Sort(antt_tree::ids::Sort { data, sort })
            }
            View::Record(r, ..) => Kernel::Record(self.m.outer_id(r.0).1),
            _ => return Thing::None,
        };
        self.looks.row_of(it).map_or(Thing::None, Thing::Item)
    }

    fn field_row(&mut self, s: Shape, k: usize) -> (bool, u32) {
        let Some(r) = s.declared else {
            return (false, 0);
        };
        if let Some(&known) = self.records.fields.get(&(r, k)) {
            return known;
        }
        let (wire, params) = (self.m.outer_id(r.0).1, self.m.record(r).params.len() as u32);
        let row = self.looks.field(wire, k as u32);
        let skeleton = row.map_or(0, |row| self.skeleton_of_row(row, params + 1));
        let found = (self.looks.field_is_hidden(wire, k as u32), skeleton);
        self.records.fields.insert((r, k), found);
        found
    }

    fn has_private(&mut self, s: Shape) -> bool {
        s.declared.is_some() && (0..s.tele.len()).any(|k| self.field_row(s, k).0)
    }

    /// Field `k` of a record in hand, and its type.
    fn field(&mut self, cx: Cx, s: Shape, record: Out, k: usize) -> (Out, Val) {
        let named = self.m.names_inner(s.tele[k], k);
        let record = if named {
            self.valued(cx, record)
        } else {
            record
        };
        let (tm, ty) = (
            self.mk(Node::Proj(record.tm, s.names[k])),
            self.m.field_type(s.ty, record.val, k),
        );
        let val = (record.val.some()).map_or(Val::NONE, |r| self.m.proj(r, s.names[k]));
        (Out { tm, val }, ty)
    }

    /// The labels that lead to what `record.wanted` means, through the fields that a declared record opens; and the fixity that the line which lists it gives.
    fn way(&mut self, cx: Cx, s: Shape, record: Out, wanted: Name) -> Option<Way> {
        if s.names.contains(&wanted) {
            return Some((vec![wanted], None));
        }
        self.m.deeper();
        let (wire, text) = (self.m.outer_id(s.declared?.0).1, self.m.text_of(wanted));
        (0..s.tele.len()).find_map(|k| {
            let opened = self.looks.field_is_opened(wire, k as u32) == Some(true);
            let lends = &self
                .looks
                .row(self.looks.field(wire, k as u32).filter(|_| opened)?)
                .lends;
            let (rest, fixity) = if lends.is_empty() {
                let record = self.valued(cx, record);
                let (inner, ty) = self.field(cx, s, record, k);
                let ty = self.m.former(ty);
                let further = self.shape(ty)?;
                self.way(cx, further, inner, wanted)?
            } else {
                let lent = lends.iter().find(|it| it.name == text)?;
                (
                    lent.way.iter().map(|l| self.m.name(l)).collect(),
                    lent.fixity,
                )
            };
            Some(([vec![s.names[k]], rest].concat(), fixity))
        })
    }

    /// The projection `e` from a term in hand (s4 §4.5): the term, its type, and its skeleton. It does not wait.
    pub fn project(&mut self, cx: Cx, e: TmId, out: Out, ty: Val) -> Res<(Out, Val, u32)> {
        let at = self.tree.at(e);
        let (label, asked, written) = match self.tree[e] {
            Text::Proj(_, label) => (self.name(label.name), None, label.at),
            Text::ProjN(_, k, written) => (self.number(k as usize), Some(k), written),
            _ => unreachable!(),
        };
        let (by, noted) = (FieldNamedBy::Projection, self.told.hovers.len());
        let found = self.project_label(cx, (at, written), (out, ty), (label, asked), by);
        self.the_last_field_counts(noted, Some(e));
        found
    }

    /// Projects by a label, which may be a number; the places are those of the whole and of the label.
    pub fn project_label(
        &mut self,
        cx: Cx,
        (at, written): (Place, Place),
        (out, ty): (Out, Val),
        (label, asked): (Name, Option<u32>),
        named_by: FieldNamedBy,
    ) -> Res<(Out, Val, u32)> {
        self.m.meter.probe();
        let (out, ty) = self.unwrapped(cx, at, out, ty)?;
        let (head, field) = (self.m.former(ty), bare(label));
        let Some(s) = self.shape(head) else {
            use ExpectedRecord::*;
            let (open, actual) = (self.m.blocker(head), self.show(cx, ty));
            return Err(match (open.map(told::blank), asked) {
                (Some(undetermined), Some(asked)) => PositionAtAnOpenType {
                    asked,
                    undetermined,
                },
                (Some(undetermined), None) => ProjectionAtAnOpenType {
                    field,
                    undetermined,
                },
                (None, Some(asked)) => PositionAtNoProduct { asked, actual },
                (None, None) => ProjectionAtNoRecord { field, actual },
            }
            .at(at));
        };
        if let Some(k) = s.names.iter().position(|&l| l == label) {
            let (hidden, skeleton) = self.field_row(s, k);
            if hidden {
                let record = self.thing_of_type(head);
                return Err(OutOfScope::PrivateField { field, record }.at(written));
            }
            self.told.field = (s.declared)
                .filter(|_| skeleton != 0 || self.wording)
                .and_then(|r| self.looks.field(self.m.outer_id(r.0).1, k as u32));
            self.hover_field(cx, Hovered::Token(written), s.declared, k, false);
            if let Some(steps) = &mut self.lifts.steps {
                let row = |r: RecId| self.looks.field(self.m.outer_id(r.0).1, k as u32);
                steps.push((label, s.declared.and_then(row), None));
            }
            let (out, ty) = self.field(cx, s, out, k);
            return Ok((out, ty, skeleton));
        }
        if let Some((way, fixity)) = s.declared.and_then(|_| self.way(cx, s, out, label)) {
            let step = |(out, ty, _), &l| {
                self.project_label(cx, (at, written), (out, ty), (l, None), named_by)
            };
            let found = way.iter().try_fold((out, ty, 0), step)?;
            if let Some(last) = self.lifts.steps.as_mut().and_then(|it| it.last_mut()) {
                last.2 = fixity.or(last.2);
            }
            return Ok(found);
        }
        let of = self.show(cx, ty);
        Err(match (s.declared, self.is_product(s), asked) {
            (Some(_), ..) => {
                let (term, ty) = (self.show_tm(cx, out.tm), self.show(cx, head));
                TypeMismatch::RecordHasNoField { field, term, ty }.at(written)
            }
            (_, true, Some(asked)) => TypeMismatch::ProductHasFewerComponents { asked, of }.at(at),
            (_, true, None) if named_by != FieldNamedBy::Open => {
                TypeMismatch::FieldNameAtAProduct { field, of }.at(written)
            }
            _ => TypeMismatch::HasNoField {
                of,
                label: field,
                named_by,
            }
            .at(written),
        })
    }

    /// The parts of a tuple's or a record's pattern, at a type that is not open.
    pub fn parts_of(&mut self, cx: Cx, pat: Pat, whole: Out, ty: Val, at: Place) -> Res<Vec<Part>> {
        let head = self.m.former(ty);
        let shape = self.shape(head);
        let part = |el: &mut Self, s, pat, k| {
            let (whole, ty) = el.field(cx, s, whole, k);
            Part { pat, whole, cx, ty }
        };
        match (pat, shape) {
            (Pat::Tuple(parts), Some(s)) if self.is_product(s) && s.tele.len() == parts.len() => {
                let tree = self.tree;
                let each = |(k, &pat)| part(self, s, pat, k);
                Ok(tree[parts].iter().enumerate().map(each).collect())
            }
            (Pat::Tuple(parts), _) => {
                let expected = self.show(cx, ty);
                Err(match shape {
                    Some(s) if s.declared.is_some() => {
                        let record = self.thing_of_type(head);
                        TypeMismatch::TuplePatternAtADeclaredRecord { record }.at(at)
                    }
                    Some(s) if self.is_product(s) => TypeMismatch::TuplePatternOfAnotherLength {
                        written: parts.len() as u32,
                        expected,
                        wanted: s.tele.len() as u32,
                    }
                    .at(at),
                    Some(_) => ExpectedRecord::TuplePatternAtALabeledRecord { expected }.at(at),
                    None => ExpectedRecord::TuplePatternAtNoProduct { expected }.at(at),
                })
            }
            (Pat::Record { parts, rest }, Some(s)) => {
                if !rest && self.has_private(s) {
                    let record = self.thing_of_type(head);
                    return Err(OutOfScope::PatternOfARecordWithPrivateFields { record }.at(at));
                }
                let (mut found, mut met) = (Vec::new(), vec![false; s.tele.len()]);
                let mut binds = None;
                for &(label, pat) in &self.tree[parts] {
                    let (name, field) = (self.name(label.name), Thing::Text(label.name));
                    let Some(k) = s.names.iter().position(|&l| l == name) else {
                        return Err(TypeMismatch::HasNoField {
                            of: self.show(cx, ty),
                            label: field,
                            named_by: FieldNamedBy::PatternOfARecord,
                        }
                        .at(label.at));
                    };
                    let (hidden, skeleton) = self.field_row(s, k);
                    if skeleton != 0 && !matches!(self.tree[pat], Pat::Blank) {
                        binds = binds.or(Some(label));
                    }
                    if std::mem::replace(&mut met[k], true) {
                        return Err(TypeMismatch::FieldTwiceInAPattern { field }.at(label.at));
                    }
                    if hidden {
                        let record = self.thing_of_type(head);
                        return Err(OutOfScope::PrivateField { field, record }.at(label.at));
                    }
                    self.hover_field(cx, Hovered::Token(label.at), s.declared, k, false);
                    found.push(part(self, s, pat, k));
                }
                let Some(k) = met.iter().position(|&it| !it && !rest) else {
                    let refuse = |it: Label| {
                        let field = Thing::Text(it.name);
                        Err(TypeMismatch::PatternBindsAFieldWithImplicits { field }.at(it.at))
                    };
                    return binds.map_or(Ok(found), refuse);
                };
                Err(TypeMismatch::PatternOfARecordLeavesOutAField {
                    of: self.show(cx, ty),
                    field: bare(s.names[k]),
                }
                .at(at))
            }
            (Pat::Record { .. }, None) => {
                let expected = self.show(cx, ty);
                Err(ExpectedRecord::PatternOfARecordAtNoRecord { expected }.at(at))
            }
            _ => Err(Finding::internal(
                at,
                "a binder has a pattern that can fail; match on the variable in the body",
            )),
        }
    }

    /// Builds the fields in the type's order, field k by `one`. A run that words a refusal reads on past a wrong part
    /// (s4 §4.6); an outer `Err` ends it.
    fn fields(
        &mut self,
        (cx, e): (Cx, TmId),
        s: Shape<'h>,
        mut one: impl FnMut(&mut Self, usize, Goal) -> Res<Res<Out>>,
    ) -> Res<Res<Out>> {
        let named = self.m.named_later(s.tele);
        let mut at = self.m.record_fields(s.ty).expect("a record type").0;
        let mut terms = Vec::with_capacity(s.tele.len());
        let mut wrong = Vec::new();
        for (k, (&a, want)) in s.tele.iter().zip(named).enumerate() {
            let (ty, ahead) = (self.m.eval_in(at, a), self.field_row(s, k).1);
            let read = wrong.is_empty() || self.first_open(ty).is_none();
            let found = match read {
                true => Some(one(
                    self,
                    k,
                    Goal {
                        want,
                        ahead,
                        ..Goal::part(ty)
                    },
                )?),
                false => None,
            };
            let out = match found {
                Some(Ok(out)) => out,
                Some(Err(no)) if !self.wording || no.is_declined() => return Ok(Err(no)),
                // (what names an item that is not admitted is no fault of the text)
                Some(Err(no)) if no.kind() == Refused::DependsOnUnadmitted => {
                    wrong.extend(wrong.is_empty().then_some(no));
                    break;
                }
                no => {
