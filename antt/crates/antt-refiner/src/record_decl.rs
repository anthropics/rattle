// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `record` declarations (s4 §4.9).

use crate::data::Tele;
use crate::decl::Places;
use crate::determined::{Reads, Telescope};
use crate::{Called, Cx, El, Out, Res};
use antt_tree::finding::{ExpectedRecord, ExpectedType, Matter, Scope, Thing, TypeMismatch};
use antt_tree::ids::Table;
use antt_tree::made::{Ask, Made, Opened, Signature, What};
use antt_tree::rows::{self, How, Kernel};
use antt_tree::syntax::{DeclId, DeclKind, Field, FieldLine, Tm as Text};
use antt_values::hash::Map;
use antt_values::{Name, Node, RecId, Val, View};

/// The names of a record and those behind its lines, each with the record that has it.
type Met = Map<Name, Option<u32>>;

/// A field on the way that `open` lines lead.
struct Step {
    name: Name,
    field: u32,
    /// by which what lies behind it is ordered
    rank: u32,
    /// the value and its type, once they are wanted
    at: Option<(Out, Val)>,
}

impl El<'_, '_> {
    pub fn record(&mut self, d: DeclId, made: &mut Made) -> Res {
        let DeclKind::Record {
            params,
            ty,
            fields,
            lines,
        } = self.tree[d].kind
        else {
            unreachable!("only a record declaration comes here")
        };
        let (mark, at) = (self.mark(), self.tree[d].name.at);
        let shared = self.shared()?;
        let params = self.params(&shared, d, params, None)?;
        let Text::Type(l) = self.tree[ty] else {
            return Err(ExpectedType::TypeOfARecordDeclarationIsNoUniverse.at(self.tree.at(ty)));
        };
        self.mark_read(ty);
        let mut blank = None;
        let universe = self.level_over(params.cx, l, self.tree.at(ty), Some(&mut blank))?;
        let (mut cx, mut tele, mut levels, mut skeletons) =
            (params.cx, Tele::new(), Vec::new(), Vec::new());
        // The last field of a record that is cut off at a line is no field of the text.
        let written = fields.take(fields.len() - usize::from(self.mode.ask == Ask::UpToTheOpen));
        let names = self.tree[written]
            .iter()
            .map(|f| (self.name(f.label.name), None));
        let mut met = Met::from_iter(names);
        for (&f, &line) in self.tree[fields].iter().zip(&self.tree[lines]) {
            let mut places = Places::default();
            self.add_leading_places(f.ty, &mut places);
            let own = self.mark();
            let (ty, sort) = self.ty_declared(cx, f.ty)?;
            self.type_ends(cx, own)?;
            levels.push(sort.kan().map_err(|field_is| {
                let (field, ty) = (Thing::Text(f.label.name), self.show_tm(cx, ty.tm));
                ExpectedType::FieldOfARecordInNoUniverse {
                    field,
                    field_is,
                    ty,
                }
                .at(self.tree.at(f.ty))
            })?);
            tele.push((self.name(f.label.name), (cx.k, ty.tm)));
            self.field_has_skeleton(f.var, &places);
            skeletons.push((cx, places));
            let (inner, val) = self.bind(cx, Called::Var(f.var), ty.val);
            cx = inner;
            if line.opened.is_some() {
                let tm = self.mk(Node::Var(0));
                self.field_is_opened(
                    cx,
                    &self.tree[fields],
                    (f, line),
                    (Out { tm, val }, ty.val),
                    &mut met,
                )?;
            }
        }
        self.universe_is_joined(mark, blank, &levels)?;
        if !self.declaration_ends(mark, made)? {
            return Ok(());
        }
        let universe = self.m.solved_level(universe);
        made.rows.push(self.former_row(
            d,
            &params,
            (&Tele::new(), &Places::default()),
            universe,
        )?);
        for ((f, (cx, places)), &(_, ty)) in self.tree[fields].iter().zip(&skeletons).zip(&tele) {
            let it = Telescope {
                ty: self.settled(ty),
                places,
                reads: Reads::AFunction,
            };
            let determined = self.determined(*cx, &it, Thing::Text(f.label.name))?;
            made.rows
                .push(self.declared(f.label.at, Kernel::Unadmitted, places, &determined));
        }
        self.ask_dropped()?;
        self.check_forms()?;
        let (params, fields) = (
            self.named_params(&params.tele, &tele),
            self.all_settled(&tele),
        );
        let marked = |public| {
            let these = (fields.iter().zip(&self.tree[lines])).filter(|it| it.1.public == public);
            Vec::from_iter(these.map(|it| it.0.1))
        };
        let (mut shown, private) = (marked(true), marked(false));
        shown.extend(params.iter().map(|it| it.1));
        self.shows_nothing_hidden(d, (&shown, &private), None)?;
        let (whole, levels) = (self.decls.first.clone(), self.level_names());
        let wire = self.looks.new_item(Table::Record, &whole).0;
        let bytes = (self.items.writer).record(self.m, wire, (&levels, universe), &params, &fields);
        self.put_part(What::Record, &whole, bytes, at)?;
        let head = (levels.len() as u32, universe);
        self.is_kept(at, |m| m.record_is_kept(wire, head, &params, &fields))?;
        (made.signature, made.rows[0].kernel) = (Signature::Admitted, Kernel::Record(wire));
        let names = Vec::from_iter(params.iter().map(|it| self.m.text_of(it.0)));
        let n = names.len();
        let hidden = |name: &String| {
            Some(rows::Implicit {
                name: name.clone(),
                instance: false,
            })
        };
        let told = |k: usize| {
            Some(How::ByArguments(
                1u64.checked_shl((n - 1 - k) as u32).unwrap_or(0),
            ))
        };
        for row in &mut made.rows[1..] {
            row.telescope
                .splice(..0, names.iter().map(hidden).chain([None]));
            row.determined.splice(..0, (0..n).map(told).chain([None]));
        }
        self.nothing_is_passed_over()?;
        let put = self.projections(wire, &whole, at, &mut made.rows[1..]);
        put.inspect_err(|_| self.decls.stands = true)?;
        Ok(())
    }

    /// The line `open f use …` under a field, which is the innermost variable.
    fn field_is_opened(
        &mut self,
        cx: Cx,
        own: &[Field],
        (f, line): (Field, FieldLine),
        (out, ty): (Out, Val),
        met: &mut Met,
    ) -> Res {
        let head = self.m.former(ty);
        let View::Record(id, ..) = self.m.view(head) else {
            let actual = self.show(cx, ty);
            return Err(
                ExpectedRecord::OpenedFieldOfNoDeclaredRecord { actual }.at(self.tree.at(f.ty))
            );
        };
        let (r, listed) = (self.m.outer_id(id.0).1, line.opened.expect("a line").1);
