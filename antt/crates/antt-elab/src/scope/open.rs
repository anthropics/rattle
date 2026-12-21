// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `open` lines.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// `open t use {a [as b], f.{…}, …}` (docs/surface-syntax.md §2.2 "record", open). The value is scoped here, once, before the line's own names are bound. Each name is
    /// fresh like a declaration's, and not spelled like a variable in scope, which would hide it. The names leave with the block and are never exported.
    ///
    /// A value that is more than a variable or a definition with projections is admitted as a definition. In a `where` block,
    /// `of_a_clause`, it is made a function of the block.
    pub(super) fn open_line(
        &mut self,
        o: &cst::OpenDecl,
        of_a_clause: bool,
    ) -> SResult<OpenLine<'t>> {
        self.uncover(o.using.items.iter().map(cst::UsingItem::local));
        let recorded = self.written_so_far();
        let at = self.cst.expr_span(self.toks, o.value);
        let g = self.new_group(None, !of_a_clause);
        let (mut g, term) = self.guest_term(o.value, g);
        let mut term = term?;
        let mut value = self.projected_from_a_name(g.raw_ast_ref(), g.raw_ref(&term), of_a_clause);
        self.may_be_opened(&o.using, of_a_clause)?;
        let item = o.using.items[0].local();
        // (as `recovering` does for a group, and before a name is bound)
        if let Some(first) = self.names_one_declared_twice(recorded) {
            return Err(ScopeError {
                span: self.span(item),
                message: self
                    .not_checked_for("its `open`", first, "this block declares twice")
                    .into(),
                kind: ScopeErrorKind::NotChecked,
            });
        }
        let of = crate::names::NameRef::of_name_tok;
        if of_a_clause && value.is_none() {
            let name = self.a_function_of_the_block(g, term, at);
            g = self.new_group(None, false);
            term = g.where_ref(of(name), at);
            g.made_for_no_text(0);
            value = Some((OpenedHead::Where(name), Vec::new()));
        }
        Self::list_for(&mut g, &o.using);
        assert_eq!(
            g.raw_levels(),
            self.levels.as_slice(),
            "a group's level names are not the ones in scope where it closes"
        );
        let built = match value {
            Some(value) if of_a_clause => {
                let line = (g.open_in_a_where_block(term))
                    .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
                return Ok(OpenLine::OfAClause(Box::new(line), value));
            }
            Some(_) => g.open_record(None, term, &[]),
            None => g.open_value(None, term, &[], of(self.name_for_an_opened_value(item, at))),
        };
        let built = built.unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
        Ok(OpenLine::OfABlock(Box::new(built.into_scoped()), value))
    }

    /// Gives `list` to the group `g`.
    pub(super) fn list_for(g: &mut crate::build::Group<'t>, list: &cst::UsingList) {
        let of = crate::names::NameRef::of_name_tok;
        for run in list.items.chunk_by(|a, b| a.under == b.under) {
            let under: Vec<_> = run[0].under.iter().map(|field| of(*field)).collect();
            let name = |it: &cst::UsingItem| b::Opened {
                field: of(it.name),
                name: of(it.local()),
            };
            g.opens_under(&under, &run.iter().map(name).collect::<Vec<_>>());
        }
    }

    /// Whether the names of `list` may be bound here. `in_a_group`: in a `where` block or a record's body.
    pub(super) fn may_be_opened(&mut self, list: &cst::UsingList, in_a_group: bool) -> SResult<()> {
        // every item checked before any is bound: the open takes effect whole or not at all
        let mut listed = crate::hash::TextSet::default();
        for ltok in list.items.iter().map(cst::UsingItem::local) {
            let lname = self.text(ltok);
            if self.lookup_local(lname).is_some() {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedNameIsAVariable {
                        name: s.named_at(ltok),
                    }
                });
            }
            // (the functions that the block hides are back for the clause's right side, where they would be meant)
            if in_a_group && self.hidden.why(lname).is_some() {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedNameIsBeingDeclared {
                        name: s.named_at(ltok),
                    }
                });
            }
            // fresh exactly as a declaration here would be: check_fresh also looks through the
            // enclosing blocks a `module _` body's names join, so an opened name cannot shadow a
            // constructor there and turn patterns below into variables
            // (an opened name is no row of the module's table, so it may hide what a `use` line brought)
            let fresh = match self.frames[self.frames.scope()].blocks.contains_key(lname) {
                true => Err(declared_already(lname, self.span(ltok))),
                false => self.check_fresh_in_its_block(ltok, false, true),
            };
            if let Err(e) = fresh {
                return self.err(
                    e.span,
                    format!("{}; open the field `as` another name", e.message.finding()),
                );
            }
            if !listed.insert(lname) {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedTwice {
                        name: s.named_at(ltok),
                    }
                });
            }
        }
        Ok(())
    }

    /// `t` as a variable, a definition or a function of a `where` block, with projections by name, if it is that. A name that an earlier `open` brought
    /// counts as what it stands for in a `where` block, `of_a_clause`, and elsewhere as neither.
    fn projected_from_a_name(
        &self,
        ast: &Ast,
        mut t: TmRef,
        of_a_clause: bool,
    ) -> Option<OpenedValue> {
        let mut projs = Vec::new();
        while let Tm::Proj(of, label) = ast.get(t) {
            projs.push(*label);
            t = *of;
        }
        projs.reverse();
        let head = match ast.get(t) {
            _ if !of_a_clause && ast.stands_in_no_text(t) => return None,
            Tm::Head(Head::Global(g, passes)) if passes.is_empty() => OpenedHead::Global(*g),
            Tm::Head(Head::Where(f)) => OpenedHead::Where(*f),
            Tm::Head(Head::Local(x)) => {
                OpenedHead::Local(self.locals.iter().rposition(|l| l.var.id() == *x)?)
            }
            _ => return None,
        };
        Some((head, projs))
    }

    /// A name generated to declare the value of an `open` by: `hint.@generated`. The hint is
    /// the first opened name, `item`; a file's later `open`s of that name number theirs.
    fn name_for_an_opened_value(&mut self, item: TokIx, at: Span) -> TokIx {
        (self.name_for_a_value(self.text(item), at)).tok()
    }

    pub(super) fn name_for_a_value(&mut self, first: &str, at: Span) -> crate::names::NameRef<'t> {
        let first = first.to_string();
        let numbered = |k: u32| format!("{first}{k}");
        let hint = (std::iter::once(first.clone()).chain((2..).map(numbered)))
            .find(|n| !self.opened_values.contains(n) && n != "module")
            .expect("some number is free");
        self.opened_values.insert(hint.clone());
        crate::names::NameRef::of_name_tok(self.generated_for_an_open(&hint, at))
    }

    /// `term`, which `g` holds, joins the `where` block in hand as a function under a generated name. Its type is the elaborator's to synthesize.
    fn a_function_of_the_block(
        &mut self,
        mut g: crate::build::Group<'t>,
        term: Node,
        at: Span,
    ) -> TokIx {
        let name = self.generated_for_an_open("opened", at);
        let from = g.nodes();
        let ty = g.placeholder(at);
        g.made_for_no_text(from);
        g.clause(b::Lhs::Alias, term, Vec::new(), at);
        let function = (g.where_function(crate::names::NameRef::of_name_tok(name), ty))
            .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
        (self.around.last_mut().expect("its clause").above).push(function);
        name
    }

    /// A token that spells `name` and stands in no text.
    pub(super) fn given_for_an_open(&mut self, name: &str, at: Span) -> TokIx {
        let tok = TokIx(self.toks.end());
        let by = AN_OPEN.into();
        let one = crate::token::one_unwritten(self.src, name, &by, at, true, self.lines());
        self.toks.grow(one);
        tok
    }

    pub(super) fn generated_for_an_open(&mut self, hint: &str, at: Span) -> TokIx {
        let tok = TokIx(self.toks.end());
        let mut one = crate::token::one_unwritten(
            self.src,
            &antt_text::names::Made::Generated.below(hint),
            &AN_OPEN.into(),
            at,
            false,
            self.lines(),
        );
        one.generated[0].hint_len = hint.len() as u32;
        self.toks.grow(one);
        tok
    }

    /// The group `g` of the block's line `o` goes to the session, which checks the value, admits it if there is no `value` to project from, and says which fields the names
    /// are. Then they are bound.
    pub(super) fn admit_an_open(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        g: Scoped,
        value: Option<OpenedValue>,
    ) -> SResult<Option<Scoped>> {
        let (back, value) = match value {
            Some(value) => {
                self.offering_an_open = true;
                let back = self.admit_and_declare(admit, g);
                self.offering_an_open = false;
                (back?, value)
            }
            None => {
                let (tok, names) = (g.declared_names()[0], shown::bodies_of(&g, true));
                let (back, defined) = self.admit_unnamed(admit, g)?;
                self.note_definitions(&[(tok, defined)], &Sealing::default(), false, names);
                (back, (OpenedHead::Global(defined), Vec::new()))
            }
        };
        let first = self.opened.len();
        self.bind_opened(&o.using, &value, admit.fields_of_the_open());
        if admit.refused_the_open() {
            self.opened_came_to_nothing(admit, o, first);
        }
        Ok(back)
    }

    /// The first operator of `list` for which the block in hand declares no fixity.
    pub(super) fn operator_with_no_fixity(&self, list: &cst::UsingList) -> Option<TokIx> {
        (list.items.iter().map(cst::UsingItem::local)).find(|name| self.wants_a_fixity(*name))
    }

    fn wants_a_fixity(&self, name: TokIx) -> bool {
        let name = self.text(name);
        fixity::is_operator_name(name)
            && (atoms::begins_with_a_hole(name) || atoms::ends_with_a_hole(name))
            && self.frames.fixity(self.frames.len() - 1, name).is_none()
    }

    /// [`OpenedName::ahead`] of each name of `list`, which is not bound yet. `fields`: what [`Admit::fields_ahead`] said.
    pub(super) fn told_ahead(
        &self,
        list: &cst::UsingList,
        fields: &Option<FieldsOpened>,
    ) -> Vec<Option<RowOpened>> {
        let told = |(it, f): (&cst::UsingItem, &FieldOpened)| {
            (self.wants_a_fixity(it.local())).then_some((f.row, f.fixity))
        };
        (list.items.iter().zip(fields.iter().flatten()).map(told)).collect()
    }

    /// The fields that `o`, the line `line` of a `where` block, names, if the text below cannot be read without them: the list has an operator for which the block declares no
    /// fixity. The session is given the function with its marks, its left sides and no right side, likewise each function that the line
    /// stands in, the instances above, and the functions above that these or the line name ([`crate::build::Group::cut`]).
    #[inline(never)]
    pub(super) fn fields_in_a_clause(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        line: &Scoped,
    ) -> SResult<Option<FieldsOpened>> {
        let Some(operator) = self.operator_with_no_fixity(&o.using) else {
            return Ok(Some(vec![Default::default(); o.using.items.len()]));
        };
        let not_told = self.finds_cold::<()>(self.span(operator), |s| {
            crate::matter::scope::Finding::RecordOfAnOpenIsNotTold {
                operator: s.named_at(operator),
            }
        });
