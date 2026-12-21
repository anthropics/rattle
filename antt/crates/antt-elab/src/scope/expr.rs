// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Expressions, and the items of an application sequence.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// Whether this reading goes on past `refusal` ([`Self::reading_on`]). If so, that is noted. (Never inlined: its callers' frames are
    /// paid once per level of a nested term in every reading.)
    #[inline(never)]
    pub(super) fn goes_on_past(&mut self, refusal: &ScopeError) -> bool {
        self.at_a_limit |= refusal.kind == ScopeErrorKind::ResourceLimit;
        let goes_on = self.reads_on
            && !self.a_plugin_was_at_fault
            && self.use_at_fault.is_none()
            && !matches!(
                refusal.kind,
                ScopeErrorKind::ResourceLimit | ScopeErrorKind::Internal
            );
        if goes_on {
            self.went_on = true;
            self.refusals_passed.push(refusal.clone());
        }
        goes_on
    }

    /// Whether nobody is told of a refusal here: so in a reading that goes on, except in a term that a plug-in asked for.
    pub(super) fn refusals_are_untold(&self) -> bool {
        self.reads_on && std::ptr::eq(self.cst, self.whole)
    }

    /// Whether `refusal`, of a sequence's operators, is only that one of them came by an `open` line and its fixity comes with a type, which this reading does not have.
    #[inline(never)]
    pub(super) fn wants_a_type_to_be_read(&self, refusal: &ScopeError) -> bool {
        use crate::matter::{Matter, scope::Finding};
        left_unparsed(&refusal.message)
            || (self.reads_on || self.passes_unknown_members)
                && matches!(refusal.message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::OperatorOfARefusedOpen { .. }))
    }

    /// Whether this reading goes on past `refusal`, which [`Self::resolve_seq`] gave: every item has been read by then. If not, notes that a grouping was refused.
    /// Under `open p use *` a reading that elaborates nothing does not know the operators, so there it goes on in a probe's contents too.
    #[inline(never)]
    pub(super) fn passes_a_grouping(&mut self, refusal: &ScopeError) -> bool {
        let ahead_in_a_probe = self.passes_unknown_members;
        let under_a_star = ahead_in_a_probe
            && self.names_may_be_lent.is_some()
            && refusal.kind == ScopeErrorKind::Scope;
        self.went_on |= under_a_star;
        let passes = (self.reads_on || ahead_in_a_probe) && self.wants_a_type_to_be_read(refusal)
            || under_a_star
            || self.goes_on_past(refusal);
        self.refused_a_grouping |= !passes;
        passes
    }

    /// What reads the items of a sequence: [`Self::seq_item`], or in a reading that goes on [`Self::seq_item_or_a_placeholder`]. (Chosen
    /// here, so that a sequence's reader calls one function in one place, and its frame holds one result.)
    #[allow(clippy::type_complexity)]
    pub(super) fn reader_of_items(
        &self,
    ) -> fn(
        &mut Self,
        &'a Item,
        &mut std::slice::Iter<'a, Item>,
        Option<&ReadSoFar>,
        usize,
    ) -> SResult<SeqItem> {
        match self.reads_on {
            false => Self::seq_item,
            true => Self::seq_item_or_a_placeholder,
        }
    }

    /// [`Self::seq_item`] in a reading that goes on: for an item that is refused a placeholder stands, and what is in scope is what it was
    /// before the item, as after a probe's contents ([`Self::a_probes_contents`]). Never inlined: the frames of [`Self::seq`] and
    /// [`Self::pat_seq`] are paid once per level of a nested term in every reading.
    #[inline(never)]
    fn seq_item_or_a_placeholder(
        &mut self,
        it: &'a Item,
        rest: &mut std::slice::Iter<'a, Item>,
        before: Option<&ReadSoFar>,
        start: usize,
    ) -> SResult<SeqItem> {
        let (nf, nl, np, nv) = (
            self.frames.len(),
            self.locals.len(),
            self.pending.len(),
            self.levels.len(),
        );
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        let refusal = match self.seq_item(it, rest, before, start) {
            Err(refusal) if self.goes_on_past(&refusal) => refusal,
            read => return read,
        };
        self.frames.truncate(nf, &mut self.ops);
        self.truncate_locals(nl);
        self.truncate_pending(np);
        self.levels.truncate(nv);
        self.pattern_mode = pattern_mode;
        self.skip_fresh = skip_fresh;
        let span = self.item_span(it);
        Ok(match pattern_mode {
            true => SeqItem::Operand(self.anonymous_pattern(NO_NAME, span)),
            false => {
                let n = grp!(self).refused(refusal);
                self.operand(n, span)
            }
        })
    }

    /// The pattern `_`, whose token is `t`.
    pub(super) fn anonymous_pattern(&mut self, t: TokIx, span: Span) -> TmRef {
        self.node(span, Tm::PatAnon(t))
    }

    // (The λ, let, Π and arrow arms are functions of their own marked `#[inline(never)]`: `term`
    // is paid once per level of a nested term, and written inline it would carry the locals of its
    // largest arm, the Π arm's, at every level.)
    pub(super) fn term(&mut self, e: ExprId) -> SResult<Node> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        self.probe(span)?;
        // (A nested action is lifted out of a sequence, and out of an arrow `A → B`, which binds nothing. Every other form binds, assumes, or is a block of its own.)
        if self.may_lift && !matches!(cst.expr(e), cst::Expr::Seq(_) | cst::Expr::Arrow { .. }) {
            self.may_lift = false;
            let read = self.term(e);
            self.may_lift = true;
            return read;
        }
        match cst.expr(e) {
            cst::Expr::Seq(items) => self.seq(items, span),
            cst::Expr::Lam { binders, body, .. } => self.expr_lam(binders, *body, span),
            cst::Expr::Let {
                lhs, ty, val, body, ..
            } => self.expr_let(lhs, ty.map(|(_, t)| t), *val, *body, span),
            cst::Expr::Unfold { names, body, .. } => self.expr_unfold(names, *body, span),
            cst::Expr::Do(block) => self.expr_do(block),
            cst::Expr::Pi { binders, cod, .. } => self.expr_pi(binders, *cod, span),
            cst::Expr::Arrow { dom, arrow, cod } => self.expr_arrow(*dom, *arrow, *cod, span),
        }
    }

    /// `unfold ḡ in e`. (Never inlined: see [`Self::term`].)
    #[inline(never)]
    fn expr_unfold(&mut self, names: &[TokIx], body: ExprId, span: Span) -> SResult<Node> {
        let unfolding = self.unfolded(crate::matter::scope::UnfoldWord::Unfold, names, &[])?;
        let body = self.term(body)?;
        // (in a reading that goes on past a refusal: each of the names has been refused)
        if unfolding.is_empty() {
            return Ok(body);
        }
        Ok(grp!(self).unfold_in(unfolding, body, span))
    }

    /// [`Self::term`] as a raw reference, for a caller that writes its own node into the arena
    /// directly and not through one of the builder's formers. Inlined, so that a term nested
    /// through a sequence pays for no frame of it.
    #[inline(always)]
    pub(super) fn expr(&mut self, e: ExprId) -> SResult<TmRef> {
        let n = self.term(e)?;
        Ok(grp!(self).raw_take_here(n))
    }

    /// [`Self::expr`] with the locals it binds popped afterward. The raw reference is made outside
    /// the scope's closure, so that the closure hands [`Self::term`]'s result straight on.
    #[inline(always)]
    pub(super) fn expr_scoped(&mut self, e: ExprId) -> SResult<TmRef> {
        let n = self.scoped(|s| s.term(e))?;
        Ok(grp!(self).raw_take_here(n))
    }

    /// `refusal`, of a tuple's component, with a note if the name that it misses is bound by a λ or `let` that ends one of the components `before`.
    #[cold]
    #[inline(never)]
    fn past_a_comma(&self, before: &[ExprId], mut refusal: ScopeError) -> ScopeError {
        use crate::matter::{Matter, scope::Finding, scope::Note};
        let binds = |mut e: ExprId, name: &str| loop {
            let is_it = |t: &TokIx| self.text(*t) == name;
            let (found, body) = match self.cst.expr(e) {
                cst::Expr::Lam { binders, body, .. } => {
                    let has = |b: &cst::LamBinder| match b {
                        cst::LamBinder::Name(t) => is_it(t),
                        cst::LamBinder::Typed(b) => b.names.iter().any(is_it),
                        _ => false,
                    };
                    (binders.iter().any(has), *body)
                }
                cst::Expr::Let { lhs, body, .. } => {
                    (matches!(lhs, cst::LetLhs::Name(t) if is_it(t)), *body)
                }
                _ => return false,
            };
            if found {
                return true;
            }
            e = body;
        };
        if let Some(Matter::Scope(found)) = refusal.message.matter()
            && let Finding::NotInScope { what } = &**found
            && refusal.message.added().is_empty()
            && before.iter().any(|e| binds(*e, what.name.spelled()))
        {
            found::noting(&mut refusal.message, Note::ACommaEndsABinder);
        }
        refusal
    }

    /// A probe's contents, `e` of `{! e !}`. A probe is a question about the text and no part of it (spec §4.7), so a scope error in `e` does
    /// not refuse the declaration here: it is kept in `e`'s place ([`Tm::Refused`]), and whoever elaborates the contents gets it as
    /// the error. What is in scope goes back to what it was at entry, as in [`Self::recovering`]; the editor's rows for the names
    /// that were resolved before the error stay, and so do the nodes made, which nothing refers to. Not caught: the refusal of text
    /// that is nested too deep; and a refusal that comes once a use of imported syntax has been met in the contents, since a plug-in
    /// at fault can leave the group in a state in which the declaration cannot go on ([`Self::syntax_use`]).
    #[inline(never)]
    pub(super) fn a_probes_contents(&mut self, e: ExprId, start: usize) -> SResult<Node> {
        let (nf, nl, np, nv) = (
            self.frames.len(),
            self.locals.len(),
            self.pending.len(),
            self.levels.len(),
        );
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        let uses_met = self.uses_met;
        // (the check that elaborates leaves the contents at the first refusal and goes on behind them: a reading that goes on reads no more)
        let reads_on = std::mem::take(&mut self.reads_on);
        // (but it does not leave them where only it refuses; a probe within a probe's contents is read likewise)
        let passes = self.passes_unknown_members;
        self.passes_unknown_members |= reads_on;
        let in_a_probe = std::mem::replace(&mut self.in_a_probe, true);
        // (read as between parentheses)
        let read = match self.escaped_part(e, start) {
            Some(t) => {
                let at = self.span(t);
                match self.name(t, at) {
                    Ok(None) => self.err(at, self.not_in_scope_at(self.text(t), start, at)),
                    Ok(Some(n)) => Ok(n),
                    Err(refusal) => Err(refusal),
                }
            }
            None => self.scoped(|s| s.term(e)),
        };
        self.reads_on = reads_on;
        self.passes_unknown_members = passes;
        self.in_a_probe = in_a_probe;
        let refusal = match read {
            // (or it writes an operator that a refused `open` would have brought: the hole stands all the same)
            Err(refusal)
                if refusal.kind != ScopeErrorKind::ResourceLimit
                    && self.uses_met == uses_met
                    && self.use_at_fault.is_none() =>
            {
                refusal
            }
            read => return read,
        };
        self.frames.truncate(nf, &mut self.ops);
        self.truncate_locals(nl);
        self.truncate_pending(np);
        self.levels.truncate(nv);
        self.pattern_mode = pattern_mode;
        self.skip_fresh = skip_fresh;
        // (what stands behind the refusal was not read)
        self.uses.unread.set(true);
        Ok(grp!(self).refused(refusal))
    }

    /// The name that `e` is, if `e` is a single name that spells a name part of an operator in scope: between parentheses, or as a
    /// probe's contents, such a name is the identifier (R1's escape).
    fn escaped_part(&self, e: ExprId, start: usize) -> Option<TokIx> {
        match self.cst.expr(e) {
            cst::Expr::Seq(items) => match items.as_slice() {
                [Item::Name(t)] if self.ops.is_part(self.text(*t), start as u32) => Some(*t),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(never)]
    fn expr_lam(
        &mut self,
        binders: &'a [cst::LamBinder],
        body: ExprId,
        span: Span,
    ) -> SResult<Node> {
        self.scoped(|s| {
            let base = s.locals.len();
            // (the binders are read in a function of its own, so that its locals are off the stack
            // before the body, where a nested λ continues, is scoped)
            let bs = s.lam_binders(binders)?;
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Lambda)?;
            let body = s.term(body)?;
            Ok(grp!(s).lam(bs, body, span))
        })
    }

    #[inline(never)]
    fn lam_binders(&mut self, binders: &'a [cst::LamBinder]) -> SResult<Vec<LamBind<'t>>> {
        let s = self;
        let mut bs = Vec::new();
        for b in binders {
            match b {
                cst::LamBinder::Name(t) => {
                    let x = s.bind_in_a_pattern(*t)?;
                    bs.push(LamBind::Name(x));
                }
                cst::LamBinder::Underscore(t) => {
                    let x = s.push_local(None, *t, s.span(*t), LocalKind::Term, false);
                    bs.push(LamBind::Anon(Blank::of_underscore(x)));
                }
                cst::LamBinder::Implicit {
                    open, name, rename, ..
                } => {
                    let bound = rename.map_or(*name, |(_, y)| y);
                    if rename.is_some() {
                        use crate::matter::scope::OnlyBindsNames::PatternOfALambdaOrALet;
                        s.binds_no_constructor(bound, &PatternOfALambdaOrALet)?;
                    }
                    let field = crate::names::NameRef::of_name_tok(*name);
                    let name = s.bind_tok(bound, LocalKind::Term)?;
                    bs.push(match s.kind_opened_by(*open) {
                        BinderKind::Instance => LamBind::Instance { field, name },
                        _ => LamBind::Implicit { field, name },
                    });
                }
                cst::LamBinder::Typed(tb) => {
                    // scoped once, under none of the names; the first name carries the shared type
                    let mut ty = Some(s.term(tb.ty)?);
                    for &n in &tb.names {
                        let x = s.bind_tok(n, LocalKind::Term)?;
                        bs.push(match ty.take() {
                            Some(ty) => LamBind::Typed { name: x, ty },
                            None => LamBind::TypedAgain { name: x },
                        });
                    }
                }
                cst::LamBinder::Tuple { elems, .. } => {
                    let p = s.tuple_pat(elems)?;
                    bs.push(LamBind::Tuple(p));
                }
                cst::LamBinder::Record { fields, close, .. } => {
                    let p = s.record_pat(fields, *close)?;
                    bs.push(LamBind::Record(p));
                }
                // (the type is scoped first, under none of the pattern's names)
                cst::LamBinder::Annotated { pat, ty, .. } => {
                    let ty = s.term(*ty)?;
                    bs.push(match pat {
                        cst::AnnotatedPat::Tuple { elems, .. } => {
                            LamBind::AnnotatedTuple(s.tuple_pat(elems)?, ty)
                        }
                        cst::AnnotatedPat::Record { fields, close, .. } => {
                            LamBind::AnnotatedRecord(s.record_pat(fields, *close)?, ty)
                        }
                    });
                }
            }
        }
        Ok(bs)
    }

    #[inline(never)]
    fn expr_let(
        &mut self,
        lhs: &'a cst::LetLhs,
        ty: Option<ExprId>,
        val: ExprId,
        body: ExprId,
        span: Span,
    ) -> SResult<Node> {
        let ty = match ty {
            Some(t) => Some((self.term(t)).map_err(|e| self.noting_a_clause_in_a_let(lhs, e))?),
            None => None,
        };
        let value = self.term(val)?;
        self.scoped(|s| {
            let base = s.locals.len();
            let pat = match lhs {
                cst::LetLhs::Name(t) => LetBind::Name(s.bind_in_a_pattern(*t)?),
                cst::LetLhs::Instance(t) => LetBind::Instance(s.bind_tok(*t, LocalKind::Term)?),
                cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pat(elems)?),
                cst::LetLhs::Record { fields, close, .. } => {
                    LetBind::Record(s.record_pat(fields, *close)?)
                }
            };
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
            let body = s.term(body)?;
            Ok(s.let_node(pat, ty, value, body, span))
        })
    }

    /// `refusal`, of a `let`'s type, with a note if the name that it misses begins a line and is the one that `lhs` binds.
    #[cold]
    #[inline(never)]
    fn noting_a_clause_in_a_let(&self, lhs: &cst::LetLhs, mut refusal: ScopeError) -> ScopeError {
        use crate::matter::{Matter, scope::Finding, scope::Note};
        if let Some(Matter::Scope(found)) = refusal.message.matter()
            && let Finding::NotInScope { what } = &**found
            && matches!(lhs, cst::LetLhs::Name(t) if self.text(*t) == what.name.spelled())
            && let Some(before) = self.src.get(..refusal.span.start as usize)
            && before.trim_end_matches(' ').ends_with('\n')
            // (not twice, under two `let`s of one name)
            && refusal.message.added().is_empty()
        {
            found::noting(&mut refusal.message, Note::ALetHasNoClauses);
        }
        refusal
    }

    /// A `do` block (spec §2.3 "`do`") is sugar, and is gone from here on: `b ← e` then REST is
    /// `◌>>=◌ e (λ b. REST)`, `e` then REST is `◌>>◌ e REST`, `let p = e` then REST is
    /// `let p = e in REST`, and the last statement is itself. The two names mean what they mean
    /// where the block stands: no binder of a statement hides them.
    #[inline(never)]
    pub(super) fn expr_do(&mut self, block: &'a cst::Block<cst::Stmt>) -> SResult<Node> {
        let outside = self.locals.len();
        let around = std::mem::replace(&mut self.in_a_do_block, true);
        let made = self.do_from(&block.items, outside);
        self.in_a_do_block = around;
        if let (Ok(made), Some(last)) = (&made, block.items.last()) {
            let at = (self.span(block.kw)).join(self.span(self.cst.stmt_toks(last).1));
            grp!(self).stands_for_a_block(made, at);
        }
        made
    }

    /// What the statements `stmts` stand for, the last ones of a block that stands under `outside`
    /// locals. Each node that the sugar makes is placed at the text of its own statement, so that is
    /// where an error in it is reported.
    ///
    /// The nested actions `(← t)` of the first statement come before it, in the order in which they were met: `(← t)` then REST is
    /// `◌>>=◌ t (λ x. REST)`, where `x` is the variable that stands in the action's place ([`Self::nested_action`]).
    pub(super) fn do_from(&mut self, stmts: &'a [cst::Stmt], outside: usize) -> SResult<Node> {
        let known = self.lifts.len();
        let made = self.do_statement(stmts, outside);
        // (the statements after the first have taken theirs away)
        let mine = self.lifts.split_off(known);
        let mut made = made.map_err(|refusal| self.noting_a_part_below(stmts, refusal))?;
        for lift in mine.into_iter().rev() {
            let rest = grp!(self).lam(vec![LamBind::Name(lift.x)], made, lift.at);
            made = self.do_apply(lift.op, lift.val, rest, lift.at);
        }
        Ok(made)
    }

    /// `refusal`, with a note if the first of `stmts` lacks a part of an operator with which the second begins.
    #[cold]
    #[inline(never)]
    fn noting_a_part_below(&self, stmts: &[cst::Stmt], mut refusal: ScopeError) -> ScopeError {
        use crate::matter::scope::{Finding, Note};
        if let Some(crate::matter::Matter::Scope(found)) = refusal.message.matter()
            && let Finding::PartExpectedToContinue { expected, .. } = &**found
            && let Some(next) = stmts.get(1).map(|it| self.cst.stmt_toks(it).0)
            && self.toks.kind(TokIx(next.0 - 1)) == TokKind::VSep
            && refusal.message.added().is_empty()
            && refusal.span.start < self.span(next).start
            && expected.iter().any(|part| part.text() == self.text(next))
        {
            found::noting(&mut refusal.message, Note::ThePartBeginsAStatement);
        }
        refusal
    }

    /// The expression `e` of a statement of a block that stands under `outside` locals. A nested action in it can be lifted.
    pub(super) fn statement_term(&mut self, e: ExprId, outside: usize) -> SResult<Node> {
        let around = (self.may_lift, self.lift_from);
        (self.may_lift, self.lift_from) = (true, (self.locals.len(), outside));
        let read = self.term(e);
        (self.may_lift, self.lift_from) = around;
        read
    }

    /// `(← t)` where it can be lifted ([`Self::may_lift`]), at `at`: `t` is noted, to run before the statement, and what stands here is a variable that no text
    /// names. Its hint is a plain name, for whoever writes its binder. Its maker's name has the action's words, which a goal or a refusal inside the
    /// statement shows for it. An action inside `t` has been noted by then, so it runs first.
    #[inline(never)]
    fn nested_action(
        &mut self,
        (open, arrow, close): (TokIx, TokIx, TokIx),
        t: ExprId,
        at: Span,
    ) -> SResult<Node> {
        let outside = self.lift_from.1;
        let op = self.do_operator(DO_BIND, Some(self.span(arrow)), true, at, outside)?;
        let val = self.scoped(|s| s.term(t))?;
        // (The action's words, token by token: one space where the source has a gap, none inside a round bracket's ends or before a comma. So comments and
        // line breaks go, and a quoted text stays as it is.)
        let (mut words, mut end) = (String::new(), at.start);
        let last = close.0.min(open.0 + ACTION_WORDS_CAP as u32);
        let shown = self.span(open).join(self.span(TokIx(last)));
        let mut marks = self.toks.layout_on_one_line(shown).into_iter().peekable();
        for k in open.0..=close.0 {
            let (kind, span) = (self.toks.kind(TokIx(k)), self.span(TokIx(k)));
            if span.start == span.end {
                continue;
            }
            let tight = words.ends_with('(') || matches!(kind, TokKind::RParen | TokKind::Comma);
            if span.start > end && !tight {
                words.push(' ');
            }
            words.extend(marks.next_if_eq(&(span.start, "(")).map(|m| m.1));
            words.push_str(span.text(self.src));
            while let Some((_, mark)) = marks.next_if(|m| m.0 == span.end && m.1 != "(") {
                words.push_str(mark);
            }
            end = span.end;
            // (an action's words hold those of the actions inside it: without a cap, nested deep, they would be quadratic in the text)
            if words.len() > ACTION_WORDS_CAP || (last..close.0).contains(&k) {
                let mut keep = ACTION_WORDS_CAP.min(words.len());
                while !words.is_char_boundary(keep) {
                    keep -= 1;
                }
                words.truncate(keep);
                words.push_str(" …)");
                break;
            }
        }
        let by: std::sync::Arc<str> = format!("{A_NESTED_ACTION}{words}`").into();
        let tok = match self.syntax_unwritten("x", &by, at, false) {
            Ok(tok) => tok,
            Err(refused) => return self.err(at, refused.why),
        };
        let x = Var::unwritten(tok, self.syntax_binder_id(tok));
        self.lifts.push(Lift { op, val, x, at });
        Ok(self.group_mut().local(x, at))
    }

    /// [`Self::do_from`] without the first statement's nested actions.
    fn do_statement(&mut self, stmts: &'a [cst::Stmt], outside: usize) -> SResult<Node> {
        let (first, rest) = stmts.split_first().expect("a block ends in an expression");
        let (from, to) = self.cst.stmt_toks(first);
        let at = self.span(from).join(self.span(to));
        self.probe(at)?;
        match first {
            cst::Stmt::Expr(e) => {
                let mut read = (|| -> SResult<(Option<Node>, Node)> {
                    let op = match rest.is_empty() {
                        true => None,
                        false => Some(self.do_operator(DO_THEN, None, false, at, outside)?),
                    };
                    Ok((op, self.statement_term(*e, outside)?))
                })();
                if let Err(refusal) = &mut read {
                    self.at_an_ascii_arrow(*e, refusal);
                }
                match read? {
                    (None, e) => Ok(e),
                    (Some(op), e) => {
                        let rest = self.do_from(rest, outside)?;
                        Ok(self.do_apply(op, e, rest, at))
                    }
                }
            }
            cst::Stmt::Bind { binder, arrow, val } => {
                let op = self.do_operator(DO_BIND, Some(self.span(*arrow)), false, at, outside)?;
                let val = self.statement_term(*val, outside)?;
                // (where Agda's `do` would match)
                if let cst::LamBinder::Name(x) = binder {
                    self.binds_no_constructor(
                        *x,
                        &crate::matter::scope::OnlyBindsNames::LeftOfABind,
                    )?;
                }
                let rest = self.scoped(|s| {
                    let base = s.locals.len();
                    let bs = s.lam_binders(std::slice::from_ref(binder))?;
                    s.check_distinct(base, &crate::matter::scope::BindsTogether::Bind)?;
                    let body = s.do_from(rest, outside)?;
                    Ok(grp!(s).lam(bs, body, at))
                })?;
                Ok(self.do_apply(op, val, rest, at))
            }
            cst::Stmt::Let { lhs, ty, val, .. } => {
                let ty = match ty {
                    Some((_, t)) => Some(self.term(*t)?),
                    None => None,
                };
                let value = self.statement_term(*val, outside)?;
                self.scoped(|s| {
                    let base = s.locals.len();
                    let pat = match lhs {
                        cst::LetLhs::Name(t) => LetBind::Name(s.bind_in_a_pattern(*t)?),
                        cst::LetLhs::Instance(t) => {
                            LetBind::Instance(s.bind_tok(*t, LocalKind::Term)?)
                        }
                        cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pat(elems)?),
                        cst::LetLhs::Record { fields, close, .. } => {
                            LetBind::Record(s.record_pat(fields, *close)?)
                        }
                    };
                    s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
                    let body = s.do_from(rest, outside)?;
                    Ok(s.let_node(pat, ty, value, body, at))
                })
            }
        }
    }

    /// Replaces `refusal`, made in the statement `e` of a `do` block, by the refusal of the statement's `<-`, if `e` is `a <- b`, nothing
    /// in scope is spelled `<-`, and `refusal` is a scope refusal that stands no further on. Read in order, such a statement is refused
    /// at `a`, or for want of a `◌>>◌`, and neither refusal leads to the hint for `<-` ([`crate::habits`]).
    #[cold]
    #[inline(never)]
    fn at_an_ascii_arrow(&self, e: ExprId, refusal: &mut ScopeError) {
        let (arrow, here) = ("<-", self.locals.len());
        if refusal.kind == ScopeErrorKind::Scope
            && let cst::Expr::Seq(items) = self.cst.expr(e)
            && let [_, Item::Name(t), ..] = items.as_slice()
            && self.text(*t) == arrow
            // (a refusal further on has read the `<-`: the first item may bind it, or be a tactic that takes the word)
            && refusal.span.start <= self.span(*t).start
            && !self.ops_at(here).is_part(arrow)
            && self.lookup_local(arrow).is_none()
            && self.lookup_pending(arrow).is_none()
            && self.lookup_frames(arrow).is_none()
        {
            refusal.span = self.span(*t);
            refusal.message = self.not_in_scope_at(arrow, here, refusal.span);
        }
    }

    /// `◌>>=◌` or `◌>>◌` as the name is resolved under the first `outside` locals, for the statement
    /// at `at`. `written` is the statement's `←`, which stands for the name in the editor's tables
    /// (`◌>>◌` has no token). `nested`: the `←` is a nested action's, and `at` its place.
    fn do_operator(
        &mut self,
        name: &'static str,
        written: Option<Span>,
        nested: bool,
        at: Span,
        outside: usize,
    ) -> SResult<Node> {
        let recorded = self.resolutions.len();
        let place = written.unwrap_or(at);
        let from = self.group_mut().nodes();
        let found = self.name_spelled(name, place, place, outside)?;
        self.group_mut().made_for_no_text(from);
        match written {
            // (to the editor `←` is a part of the operator, as `>>=` would be)
            Some(_) => {
                for row in &mut self.resolutions[recorded..] {
                    row.kind = ResKind::OperatorPart;
                }
            }
            None => self.resolutions.truncate(recorded),
        }
        match found {
            Some(n) => Ok(n),
            None if let Some(why) = self.names_may_be_lent.clone() => Ok(grp!(self).refused(why)),
            None => self.finds_cold(at, |_| {
                crate::matter::scope::Finding::NoOperatorForADoBlock {
                    operator: Self::name_spelling(name),
                    wanted_by: match written {
                        Some(_) if nested => crate::matter::scope::WantsAnOperator::NestedAction,
                        Some(_) => crate::matter::scope::WantsAnOperator::Binding,
                        None => crate::matter::scope::WantsAnOperator::Sequence,
                    },
                }
            }),
        }
    }

    /// `[ a, b ]`, in a term or a pattern: `a ∷ b ∷ []`, by what the two names mean at the opening bracket (spec §2.3 "Lists").
    #[inline(never)]
    fn list(
        &mut self,
        (open, close): (TokIx, TokIx),
        elems: &'a [ExprId],
        span: Span,
    ) -> SResult<TmRef> {
        let (outside, mut read) = (self.locals.len(), Vec::with_capacity(elems.len()));
        for &e in elems {
            read.push(match self.pattern_mode {
                true => match self.pat_paren(e, self.cst.expr_span(self.toks, e))? {
                    SeqItem::Operand(pattern) => pattern,
                    _ => unreachable!("a pattern in brackets is an operand"),
                },
                false => (self.expr_scoped(e))
                    .map_err(|refusal| self.past_a_comma(&elems[..read.len()], refusal))?,
            });
        }
        // (a cofibration is no element: `[ φ ∧ ψ ]` is the type of its proofs)
        if let [one] = read[..]
            && matches!(ast!(self).get(one), Tm::Cof(_))
            && let Some(face) = grp!(self).raw_cof(one)
        {
            let proofs = grp!(self).prf(face, span);
            return Ok(self.placed(proofs, span));
        }
        self.list_of((open, close), elems, read, (span, outside))
    }

    /// What [`Self::list`] builds of the elements that it has `read`. (A function of its own: the other's frame is paid at each level of a nest of lists.)
    #[inline(never)]
    fn list_of(
        &mut self,
        (open, close): (TokIx, TokIx),
        elems: &[ExprId],
        read: Vec<TmRef>,
        (span, outside): (Span, usize),
    ) -> SResult<TmRef> {
        let end = self.span(close);
        let mut rest = self.named_by_a_list(LIST_NIL, end, end, outside)?;
        for (k, element) in read.into_iter().enumerate().rev() {
            // (each `∷` is placed at the bracket or the comma before its element)
            let first = self.cst.expr_toks(elems[k]).0;
            let (sign, whole) = match k {
                0 => (self.span(open), span),
                _ => (self.span(TokIx(first.0 - 1)), self.span(first).join(end)),
            };
            let cons = self.named_by_a_list(LIST_CONS, sign, whole, outside)?;
            let op = match ast!(self).get(cons) {
                Tm::Head(head) => head.clone(),
                Tm::Proj(of, field) => Head::ProjOf {
                    of: *of,
                    field: *field,
                },
                Tm::Refused(_) => return Ok(cons),
                _ => return self.no_name_for_a_list(LIST_CONS, sign, outside),
            };
            let (parts, args) = (vec![sign], vec![Some(element), Some(rest)]);
            (self.group_mut().raw_ast()).replace(cons, Tm::OpApp { op, parts, args });
            rest = cons;
        }
        Ok(rest)
    }

    /// The node of `name` as it is resolved under the first `outside` locals. It is looked up at `sign` and placed at `at`.
    fn named_by_a_list(
        &mut self,
        name: &'static str,
        sign: Span,
        at: Span,
        outside: usize,
    ) -> SResult<TmRef> {
        let (recorded, from) = (self.resolutions.len(), self.group_mut().nodes());
        let found = self.name_spelled(name, sign, at, outside)?;
        self.group_mut().made_for_no_text(from);
        // (to the editor a bracket or a comma is a part of the operator)
        for row in &mut self.resolutions[recorded..] {
            row.kind = ResKind::OperatorPart;
        }
        let lent = || {
            self.names_may_be_lent
                .clone()
                .filter(|_| !self.pattern_mode)
        };
        let n = match found.ok_or_else(lent) {
            Ok(n) => n,
            Err(Some(why)) => grp!(self).refused(why),
            Err(None) => return self.no_name_for_a_list(name, sign, outside),
