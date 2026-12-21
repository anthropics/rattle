// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns, and the left sides of clauses.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    pub(super) fn tuple_pat(&mut self, elems: &[ExprId]) -> SResult<Vec<TuplePattern<'t>>> {
        let mut out = Vec::new();
        for &e in elems {
            out.push(self.tuple_pat_elem(e)?);
        }
        Ok(out)
    }

    /// The fields of a record's pattern, `record { x = p; y = q }`: each label, which binds nothing, and its part. One label twice is refused here.
    fn fields_of_a_pattern<P>(
        &mut self,
        fields: &[cst::RecField],
        part: fn(&mut Self, ExprId) -> SResult<P>,
    ) -> SResult<Vec<(TokIx, P)>> {
        let mut out = Vec::with_capacity(fields.len());
        for (k, f) in fields.iter().enumerate() {
            let label = self.text(f.name);
            if fields[..k].iter().any(|g| self.text(g.name) == label) {
                return self.finds_cold(self.span(f.name), |s| {
                    crate::matter::scope::Finding::FieldStandsTwiceInAPattern {
                        field: s.named_at(f.name),
                    }
                });
            }
            out.push((f.name, part(self, f.val)?));
        }
        Ok(out)
    }

    /// A record's pattern in a clause or a case. Never inlined: the frame of its caller is paid once per level of a nested term.
    #[inline(never)]
    pub(super) fn record_pat_to_match(
        &mut self,
        (fields, close): (&[cst::RecField], TokIx),
        span: Span,
    ) -> SResult<SeqItem> {
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_component)?;
        let (written, parts) = fields.into_iter().unzip();
        let rest = self.toks.rest_before(close).is_some();
        let whole = Pat::Record(span, crate::ast::Labels { written, rest }, parts);
        Ok(SeqItem::Operand(self.nested_pat(span, whole)))
    }

    /// The transient node that holds `p` until the sequence around it is resolved.
    pub(super) fn nested_pat(&mut self, span: Span, p: Pat) -> TmRef {
        self.node(span, Tm::PatNest(p))
    }

    /// A record's pattern after a `λ`, before a `←` or in a `let`. `close`: its closing brace.
    pub(super) fn record_pat(
        &mut self,
        fields: &[cst::RecField],
        close: TokIx,
    ) -> SResult<b::RecordPattern<'t>> {
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_elem)?;
        let named = |(label, p)| (crate::names::NameRef::of_name_tok(label), p);
        Ok(b::RecordPattern {
            fields: fields.into_iter().map(named).collect(),
            rest: self.toks.rest_before(close).is_some(),
        })
    }

    fn tuple_pat_elem(&mut self, e: ExprId) -> SResult<TuplePattern<'t>> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        // a tuple pattern nests tuple_pat → tuple_pat_elem → tuple_pat without `term`
        self.probe(span)?;
        match cst.expr(e) {
            cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
                Item::Name(t) => {
                    self.binds_no_constructor(
                        *t,
                        &crate::matter::scope::OnlyBindsNames::PatternOfALambdaOrALet,
                    )?;
                    Ok(TuplePattern::name(self.bind_in_a_pattern(*t)?))
                }
                Item::Underscore(t) => {
                    let x = self.push_local(None, *t, self.span(*t), LocalKind::Term, false);
                    Ok(TuplePattern::anon(Blank::of_underscore(x)))
                }
                Item::Tuple { elems, .. } => {
                    let ps = self.tuple_pat(elems)?;
                    Ok(grp!(self).tuple_tuple(ps, span))
                }
                Item::RecordLit { fields, close, .. } => {
                    let ps = self.record_pat(fields, *close)?;
                    Ok(grp!(self).tuple_record(ps, span))
                }
                _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
            },
            _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
        }
    }

    /// Refuses one of antt's marks that is pasted into a pattern, `‹out of reach a.b.c› ↦ …`. Its first word would bind a variable, and what follows would be
    /// refused in words that do not say what a mark is. So the first word is refused, in the words that it gets in a term
    /// ([`Self::not_in_scope_at`]). Not where the word means something here: a constructor, the function whose clause this is, a part of an operator.
    /// And only where a `›` follows: one can bind a variable of that spelling. Never inlined: [`Self::pat_seq`]'s frame is paid once per level
    /// of a nested pattern.
    #[inline(never)]
    fn no_mark_is_pasted(&self, items: &[Item]) -> SResult<()> {
        let word = |it: &Item| match it {
            Item::Name(t) | Item::QName(t) => Some(*t),
            _ => None,
        };
        let first = (items.iter().enumerate()).find_map(|(k, it)| match it {
            Item::Name(t)
                if matches!(self.text(*t), "‹private" | "‹out" | "‹where-bound")
                    && !self.is_pattern_head(self.text(*t))
                    && !self.ops_at(self.locals.len()).is_part(self.text(*t)) =>
            {
                Some((k, *t))
            }
            _ => None,
        });
        match first {
            Some((k, t))
                if (items[k + 1..].iter().filter_map(word)).any(|t| self.text(t).contains('›')) =>
            {
                let at = self.span(t);
                self.err(
                    at,
                    self.not_in_scope_at(self.text(t), self.locals.len(), at),
                )
            }
            _ => Ok(()),
        }
    }

    /// What to say of the dotted name at `span`: `refusal`, or, if that name ends antt's mark on a private field (`r.‹private a.R.f›`), the words for a pasted mark.
    #[cold]
    #[inline(never)]
    pub(super) fn or_a_pasted_mark(&self, span: Span, refusal: ScopeError) -> ScopeError {
        const MARK: &str = "‹private";
        let before = self.src.get(..span.start as usize).map(str::trim_end);
        match before.filter(|it| it.ends_with(MARK) && span.text(self.src).contains('›')) {
            Some(before) => {
                let at = Span::new(before.len() - MARK.len(), before.len());
                let said = self.err::<()>(at, self.not_in_scope_at(MARK, self.locals.len(), at));
                said.err().unwrap_or(refusal)
            }
            None => refusal,
        }
    }

    /// A pattern sequence (a case's left side, a clause's left side, a parenthesized
    /// sub-pattern): resolved like an expression with unbound names becoming pattern variables,
    /// then read back as a pattern tree. Leaves the pattern's variables in scope.
    pub(super) fn pat_seq(&mut self, items: &'a [Item], span: Span) -> SResult<TmRef> {
        // a parenthesized pattern nests pat_seq → seq_item → pat_paren → pat_seq without `term`
        self.probe(span)?;
        self.no_mark_is_pasted(items)?;
        let was = std::mem::replace(&mut self.pattern_mode, true);
        let start = self.locals.len();
        let generation = self.ops.generation();
        self.check_ops(items.len());
        let r = self.a_sequence(|s| {
            let mut out = ReadSoFar::with_room(items.len());
            let mut rest = items.iter();
            let read = s.reader_of_items();
            while let Some(it) = rest.next() {
                let item = read(s, it, &mut rest, Some(&out), start)?;
                out.items.push(item);
            }
            assert_eq!(
                generation,
                s.ops.generation(),
                "only binders can enter scope inside a pattern"
            );
            match s.resolve_seq(start, out, span) {
                Err(refusal) if s.passes_a_grouping(&refusal) => {
                    s.went_on = true;
                    Ok(s.anonymous_pattern(NO_NAME, span))
                }
                resolved => resolved,
            }
        });
        self.pattern_mode = was;
        r
    }

    /// A parenthesized item inside a pattern: `(x → h)`, or a nested pattern.
    pub(super) fn pat_paren(&mut self, inner: ExprId, span: Span) -> SResult<SeqItem> {
        let cst = self.cst;
        match cst.expr(inner) {
            cst::Expr::Arrow { dom, cod, .. } => {
                let name_of = |e: ExprId| match cst.expr(e) {
                    cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
                        Item::Name(t) | Item::Underscore(t) => Some(*t),
                        _ => None,
                    },
                    _ => None,
                };
                match (name_of(*dom), name_of(*cod)) {
                    (Some(x), Some(h)) => {
                        for t in [x, h] {
                            self.binds_no_constructor(
                                t,
                                &crate::matter::scope::OnlyBindsNames::HypothesisPattern,
                            )?;
                        }
                        self.bind_tok(x, LocalKind::Term)?;
                        self.bind_tok(h, LocalKind::Term)?;
                        Ok(SeqItem::Operand(self.node(span, Tm::PatHyp(x, h))))
                    }
                    _ => self.err(span, Plain::HypothesisPatternOfAnotherForm),
                }
            }
            cst::Expr::Seq(items) => {
                let inner_span = cst.expr_span(self.toks, inner);
                let t = self.pat_seq(items, inner_span)?;
                Ok(SeqItem::Operand(t))
            }
            _ => self.err(span, Plain::PatternExpected),
        }
    }

    /// One component of a tuple's or a record's pattern in a clause or case: any pattern (matches §4.1) — except
    /// `(x → h)`, which names the induction hypothesis of a recursive constructor field, and a
    /// record's component is not one.
    pub(super) fn tuple_pat_component(&mut self, e: ExprId) -> SResult<Pat> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        // a tuple pattern nests seq_item → tuple_pat_component → pat_seq without `term`
        self.probe(span)?;
        match cst.expr(e) {
            cst::Expr::Seq(items) => {
                let t = self.pat_seq(items, span)?;
                match ast!(self).get(t) {
                    Tm::PatHyp(..) => self.err(span, Plain::HypothesisPatternInATuple),
                    _ => self.tm_to_pat(t),
                }
            }
            cst::Expr::Arrow { .. } => self.err(span, Plain::HypothesisPatternInATuple),
            _ => self.err(span, Plain::ComponentOfATuplePatternIsNoPattern),
        }
    }

    /// `{x = p}`'s `p`.
    pub(super) fn pat_of_expr(&mut self, e: ExprId) -> SResult<Pat> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        match cst.expr(e) {
            cst::Expr::Seq(items) => {
                let t = self.pat_seq(items, span)?;
                self.tm_to_pat(t)
            }
            _ => self.err(span, Plain::PatternExpected),
        }
    }

    /// Read a resolved pattern term back as a pattern. A tuple's or a record's pattern, already read back when
    /// its transient node was made, is MOVED out of that node: read twice, it would be empty.
    fn tm_to_pat(&mut self, t: TmRef) -> SResult<Pat> {
        let span = ast!(self).span(t);
        self.probe(span)?;
        let ast = grp!(self).raw_ast();
        if let Some(p) = (ast.take_tuple_pattern(t)).or_else(|| ast.take_nested_pattern(t)) {
            return Ok(p);
        }
        match ast!(self).get(t) {
            Tm::PatVar(x) => Ok(Pat::Var(*x)),
            Tm::PatAnon(x) => Ok(Pat::Anon(*x)),
            Tm::PatHyp(x, h) => Ok(Pat::Hyp(*x, *h)),
            Tm::Head(Head::Global(g, _)) if self.globals.looks().is_a_pattern(*g) => {
                let (con, pats) = (PatHead::Def(*g), Vec::new());
                Ok(Pat::Con { con, span, pats })
            }
            Tm::Head(Head::Con(_) | Head::Sibling(_)) | Tm::App(..) | Tm::OpApp { .. } => {
                let (head, head_span, args) = match self.spine(t) {
                    Ok(spine) => spine,
                    Err(_) if self.applies_a_placeholder(t) => return Ok(Pat::Anon(NO_NAME)),
                    Err(refusal) => {
                        return self.no_pattern(self.unless_a_sign_was_bound(refusal, span));
                    }
                };
                let con = match head {
                    Head::Con(cs) => PatHead::Con(cs),
                    Head::Global(g, _) if self.globals.looks().is_a_pattern(g) => PatHead::Def(g),
                    Head::Sibling(tok)
                        if self
                            .pending
                            .named(self.text(tok))
                            .any(|p| p.tok == tok && p.kind == ResKind::Con) =>
                    {
                        PatHead::Sibling(tok)
                    }
                    Head::Sibling(_) if args.is_empty() => {
                        return self.is_no_pattern(head_span, Plain::NameBeingDeclaredInAPattern);
                    }
                    _ => return self.is_no_pattern(head_span, Plain::ConstructorExpectedAtTheHead),
                };
                let mut pats = Vec::new();
                for a in args {
                    pats.push(self.arg_to_pat(a)?);
                }
                if let (PatHead::Con(cons), true) = (&con, pats.is_empty())
                    && !ast!(self).stands_in_no_text(t)
                {
                    self.note_a_constructor_pattern(head_span, cons);
                }
                Ok(Pat::Con {
                    con,
                    span: head_span,
                    pats,
                })
            }
            Tm::Head(Head::Local(_)) => self.is_no_pattern(span, Plain::BoundVariableInAPattern),
            Tm::Head(Head::Global(..) | Head::FromOutside(_)) => {
                self.is_no_pattern(span, Plain::ItemInAPattern)
            }
            _ => self.is_no_pattern(span, Plain::NotAPattern),
        }
    }

    /// [`Self::no_pattern`] of the refusal that finds `why` at `at`.
    #[inline(never)]
    pub(super) fn is_no_pattern(
        &mut self,
        at: Span,
        why: impl Into<crate::message::Message>,
    ) -> SResult<Pat> {
        self.err(at, why)
            .or_else(|refusal| self.no_pattern(refusal))
    }

    /// `refusal`, of something that is no pattern. In a reading that goes on ([`Self::reading_on`]) an anonymous pattern stands for it, so that a
    /// constructor whose module is still to be fetched does not hide the right side: the variables of its arguments are bound already.
    #[inline(never)]
    fn no_pattern(&mut self, refusal: ScopeError) -> SResult<Pat> {
        match self.goes_on_past(&refusal) {
            true => Ok(Pat::Anon(NO_NAME)),
