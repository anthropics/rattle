



















































                            LamBind::AnnotatedRecord(s.record_pat(fields, *close)?, ty)
                            LamBind::AnnotatedTuple(s.tuple_pat(elems)?, ty)
                            LetBind::Instance(s.bind_tok(*t, LocalKind::Term)?)
                            LetBind::Record(s.record_pat(fields, *close)?)
                            None => LamBind::TypedAgain { name: x },
                            self.item_unbound(t, start, span)
                            Some(ty) => LamBind::Typed { name: x, ty },
                        &crate::matter::scope::OnlyBindsNames::LeftOfABind,
                        *x,
                        .then_some(Plain::NestedActionCannotBeLifted)
                        _ => false,
                        _ => LamBind::Implicit { field, name },
                        BinderKind::Instance => LamBind::Instance { field, name },
                        bs.push(match ty.take() {
                        crate::matter::scope::Finding::AtomicExpressionExpected
                        cst::AnnotatedPat::Record { fields, close, .. } => {
                        cst::AnnotatedPat::Tuple { elems, .. } => {
                        cst::LamBinder::Name(t) => is_it(t),
                        cst::LamBinder::Typed(b) => b.names.iter().any(is_it),
                        cst::LetLhs::Instance(t) => {
                        cst::LetLhs::Name(t) => LetBind::Name(s.bind_in_a_pattern(*t)?),
                        cst::LetLhs::Record { fields, close, .. } => {
                        cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pat(elems)?),
                        false => Some(self.do_operator(DO_THEN, None, false, at, outside)?),
                        grp!(self).refused(why)
                        kind: BinderKind::Cof,
                        kind: BinderKind::Explicit,
                        let _ = self.scoped(|s| s.term(*inner))?;
                        let digits = read.expect("the lexer read it").decimal();
                        let read = crate::token::Numeral::read(written).and_then(Result::ok);
                        let rest = self.do_from(rest, outside)?;
                        let written = self.toks.text(self.src, *t);
                        let x = s.bind_tok(n, LocalKind::Term)?;
                        marker: None,
                        marker: self.span(*open),
                        ms.push(self.expr(m)?);
                        name: Some(n),
                        None => crate::matter::scope::WantsAnOperator::Sequence,
                        None => self.err(span, self.not_in_scope_at(self.text(t), start, span)),
                        None if self.names_may_be_lent.is_some() => {
                        Ok(self.do_apply(op, e, rest, at))
                        Plain::ImplicitPatternOfAnotherForm,
                        ps.push(self.tuple_pat_component(e)?);
                        read.map_err(|refusal| self.past_a_comma(&elems[..ts.len()], refusal))?,
                        repeats: k > 0,
                        return Ok(SeqItem::Operand(self.node(span, Tm::PatVar(*t))));
                        return self.err(span, Plain::NumeralInAPattern);
                        return self.pun(*open, *t, span);
                        s.binds_no_constructor(bound, &PatternOfALambdaOrALet)?;
                        self.bind_in_a_pattern(*t)?;
                        self.group_mut().numeral(&digits, span)
                        self.no_table_hides_a_constructor(text, span)?;
                        self.note_what_a_pattern_hides(text, span);
                        self.span(*open).join(self.span(*close)),
                        self.tactic_call(tactic, text, span, (before, start), rest)?
                        Some(_) => crate::matter::scope::WantsAnOperator::Binding,
                        Some(_) if nested => crate::matter::scope::WantsAnOperator::NestedAction,
                        Some(n) => Ok(self.operand(n, span)),
                        span,
                        text: text.to_string(),
                        true => None,
                        ty,
                        ty,
                        use crate::matter::scope::OnlyBindsNames::PatternOfALambdaOrALet;
                        | Item::Action { .. }
                        | Item::Elim { .. }
                        | Item::List { .. }
                        | Item::NamedArg { .. }
                        | Item::RecordLit { .. }
                        | Item::RecordUpdate { .. }
                        | Item::Tuple { .. }
                        }
                        }
                        }
                        }
                        }
                        });
                    && let [it] = &items[..]
                    && self.is_no_atom(it)
                    && self.use_at_fault.is_none() =>
                    && self.uses_met == uses_met
                    (!self.may_lift || here != self.lift_from.0)
                    (binders.iter().any(has), *body)
                    (matches!(lhs, cst::LetLhs::Name(t) if is_it(t)), *body)
                    (None, _) => self.nested_action((*open, *arrow, *close), *inner, span)?,
                    (None, e) => Ok(e),
                    (Some(_), Some(why)) => {
                    (Some(op), e) => {
                    (Some(refused), None) => return self.err(span, refused),
                    );
                    );
                    )?;
                    ..
                    .map_err(noting_how_far_a_tail_reaches)?;
                    .map_err(|refusal| self.past_a_comma(&elems[..read.len()], refusal))?,
                    .scoped(|s| s.term(*e))
                    // (a Σ's binder earlier in a sequence on the way binds to that sequence's end)
                    // (it may be the list of a call that [`Self::tactic_call`] left unread)
                    // (the node stands at the parentheses' span; the name's own token is where its
                    // `{n}`: an implicit pun pattern
                    // a tuple PATTERN: each component a pattern again (a name, `_`, a
                    // constructor applied to patterns, a tuple), its names bound left to right
                    // in a pattern every other name binds afresh, shadowing what it may
                    // resolution is recorded)
                    // scoped once, under none of the names; the first name carries the shared type
                    _ => Coercion::Coe,
                    _ => unreachable!("a pattern in brackets is an operand"),
                    _ => {
                    _ if self.pattern_mode => {
                    agains = 0;
                    Bind::Domain { .. } => unreachable!("a dimension's binder is named"),
                    Bind::Named { name, .. } | Bind::Again { name } => name.tok(),
                    bs.push(Binder {
                    bs.push(LamBind::Anon(Blank::of_underscore(x)));
                    bs.push(LamBind::Name(x));
                    bs.push(LamBind::Record(p));
                    bs.push(LamBind::Tuple(p));
                    bs.push(match pat {
                    bs.push(match s.kind_opened_by(*open) {
                    cs.push(self.case(c, cs.is_empty())?);
                    Err(refusal) => Err(refusal),
                    field: *field,
                    for &e in elems.iter() {
                    for &m in es {
                    for &n in &tb.names {
                    fs.push((f.name, self.expr_scoped(f.val)?));
                    fs.push((f.name, self.expr_scoped(f.val)?));
                    here = s.locals.len();
                    if let [cst::Level::Var(t)] = levels.as_slice() {
                    if rename.is_some() {
                    if self.ops_at(start).sections_of(text).is_empty() {
                    it,
                    Item::Paren { .. }
                    keep -= 1;
                    kind: BinderKind::Explicit,
                    let base = s.locals.len();
                    let base = s.locals.len();
                    let body = s.do_from(rest, outside)?;
                    let body = s.do_from(rest, outside)?;
                    let bound = rename.map_or(*name, |(_, y)| y);
                    let bs = s.lam_binders(std::slice::from_ref(binder))?;
                    let field = crate::names::NameRef::of_name_tok(*name);
                    let has = |b: &cst::LamBinder| match b {
                    let kind = self.kind_opened_by(tb.open);
                    let mut ps = Vec::with_capacity(elems.len());
                    let mut ty = Some(s.term(tb.ty)?);
                    let n = self.group_mut().placeholder(span);
                    let name = s.bind_tok(bound, LocalKind::Term)?;
                    let op = match rest.is_empty() {
                    let p = s.record_pat(fields, *close)?;
                    let p = s.tuple_pat(elems)?;
                    let p = self.nested_pat(span, p);
                    let p = self.pat_of_expr(*val)?;
                    let pat = match lhs {
                    let read = self.expr_scoped(e);
                    let sp = self.span(*open).join(self.span(*close));
                    let ty = s.term(*ty)?;
                    let ty = self.proof_type(cof, sp)?;
                    let ty = self.term(tb.ty)?;
                    let x = s.bind_in_a_pattern(*t)?;
                    let x = s.push_local(None, *t, s.span(*t), LocalKind::Term, false);
                    LetBind::Record(s.record_pat(fields, *close)?)
                    ndims += agains + 1;
                    None => None,
                    None => None,
                    None => None,
                    None => self.item_unbound(*t, start, span)?,
                    of: *of,
                    Ok((op, self.statement_term(*e, outside)?))
                    Ok(grp!(s).lam(bs, body, at))
                    Ok(None) => self.err(at, self.not_in_scope_at(self.text(t), start, at)),
                    Ok(s.let_node(pat, ty, value, body, at))
                    Ok(Some(n)) => Ok(n),
                    open, name, rename, ..
                    operator: Self::name_spelling(name),
                    out.closing.take();
                    out.push(Bind::Domain {
                    return match self.name(t, span)? {
                    return Ok(SeqItem::Named(self.arg_label(*open, *name), p, span));
                    return Ok(SeqItem::Operand(self.node(span, Tm::PatTuple(ps))));
                    return Ok(SeqItem::Part {
                    return self.err(
                    return self.err(span, Plain::NestedActionInAPattern);
                    return self.err(span, Plain::NotAPattern);
                    return self.err(span, Plain::QuotedTextInAPattern);
                    return self.finds_cold(self.item_span(it), |_| {
                    return self.pat_paren(*inner, span);
                    row.kind = ResKind::OperatorPart;
                    s.check_distinct(base, &crate::matter::scope::BindsTogether::Bind)?;
                    s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
                    self.at_an_ascii_arrow(*e, refusal);
                    self.bind_group(&mut out, &tb.names, kind, ty, module_params)?;
                    self.bind_tok(n, LocalKind::Term)?;
                    self.binds_no_constructor(
                    self.operand(n, span)
                    self.push_local(None, *t, span, LocalKind::Term, false);
                    self.tactic_call(tactic, self.text(*t), span, (before, start), rest)?
                    self.uses_the_operators_with_the_part(text);
                    SeqItem::Operand(pattern) => pattern,
                    SeqItem::Operand(self.anonymous_pattern(*t, span))
                    Some((_, t)) => Some(self.term(*t)?),
                    Some(e) => Some(self.a_probes_contents(*e, start)?),
                    Some(e) => Some(self.expr(*e)?),
                    Some(Named::Part) => unreachable!("no module stands before it"),
                    Some(Named::Tactic(tactic)) => {
                    Some(Named::Term(n)) => self.operand(n, span),
                    Some(Plain::NestedActionWhereTheArrowIsAName)
                    Some(Plain::NestedActionWithNoDoBlock)
                    span,
                    text: self.text(*t).to_string(),
                    TokKind::Numeral(0) => self.group_mut().dim(crate::build::Dim::ZERO, span),
                    TokKind::Numeral(1) => self.group_mut().dim(crate::build::Dim::ONE, span),
                    TokKind::Rw(crate::token::Rw::Fcoe) => Coercion::Formal,
                    TokKind::Rw(crate::token::Rw::Tcoe) => Coercion::Total,
                    ts.push(
                    ty,
                    wanted_by: match written {
                    || self.lookup_frames(name).is_some()
                    || self.lookup_local(name).is_some()
                    || self.lookup_pending(name).is_some()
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
                    });
                    });
                    });
                    });
                    });
                    },
                    };
                    };
                    };
                    };
                "only binders can enter scope inside a sequence"
                && matches!(refusal.message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::OperatorOfARefusedOpen { .. }))
                (out.items).push(item.map_err(|refusal| s.or_of_a_line_above(items, refusal))?);
                (parts.skip(1)).any(|it| matches!(it, Part(part) if part == text))
                );
                ..
                ..
                .clone()
                .collect();
                .filter(|_| !self.pattern_mode)
                .iter()
                .map(|b| match b {
                .map_err(|refusal| self.or_a_pasted_mark(span, refusal))?
                // (a `?name` token is not a name token; only its token number is kept)
                // (a motive and a case bind, so no nested action is lifted out of them; [`Self::seq`] puts this back)
                // (A nested action is lifted through these items, which bind and assume nothing, and through no other item of a sequence: spec §2.3 "`do`". For an
                // (escaped or not: `«then»` and `then` are one atom)
                // (the type is scoped first, under none of the pattern's names)
                // (This text once applied the name. So where the name means something the reader is asked which is meant, and nothing changes
                // (where Agda's `do` would match)
                // `(then)`: a parenthesized single name is the identifier even when it spells a
                // `0` and `1` are also the interval's endpoints: which, the elaborator decides
                // `elim` this holds of the scrutinee alone: its arm clears `may_lift` after reading it. The arrow is a form of its own: [`Self::term`]. A tactic's
                // its meaning in silence.)
                // name is no such item, and its call's items are read with it, so nothing in a call is lifted.)
                // name part (R1's escape)
                // scoped once under none of its names; the names stay bound to the end of the
                // sequence (`seq` pops them; the resolver rejects items after the Σ's body)
                // the candidate is scoped (so its names resolve for the editor) and kept
                0 => (self.span(open), span),
                [Item::Name(t)] if self.ops.is_part(self.text(*t), start as u32) => Some(*t),
                _ => (self.span(TokIx(first.0 - 1)), self.span(first).join(end)),
                _ => break,
                _ => g.proj(whole, crate::names::NameRef::of_name_tok(t), span),
                _ => None,
                _ => return false,
                _ => return self.no_name_for_a_list(LIST_CONS, sign, outside),
                arrow,
                Bind::Again { .. } => agains += 1,
                Bind::Named {
                body,
                break;
                cap,
                cases,
                close,
                close,
                continue;
                continue;
                crate::matter::scope::Finding::NoOperatorForADoBlock {
                cst::Binder::Cof { open, cof, close } => {
                cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => {
                cst::Expr::Lam { binders, body, .. } => {
                cst::Expr::Let { lhs, body, .. } => {
                cst::LamBinder::Annotated { pat, ty, .. } => {
                cst::LamBinder::Implicit {
                cst::LamBinder::Name(t) => {
                cst::LamBinder::Record { fields, close, .. } => {
                cst::LamBinder::Tuple { elems, .. } => {
                cst::LamBinder::Typed(tb) => {
                cst::LamBinder::Underscore(t) => {
                cst::LetLhs::Instance(t) => LetBind::Instance(s.bind_tok(*t, LocalKind::Term)?),
                cst::LetLhs::Name(t) => LetBind::Name(s.bind_in_a_pattern(*t)?),
                cst::LetLhs::Record { fields, close, .. } => {
                cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pat(elems)?),
                false => (self.expr_scoped(e))
                for &e in elems {
                for (k, &n) in binder.names.iter().enumerate() {
                for c in &cases.cases {
                for f in fields {
                for f in fields {
                for row in &mut self.resolutions[recorded..] {
                generation,
                if !self.pattern_mode && crate::token::is_a_printed_blank(self.text(*t)) =>
                if bs.is_empty() { span } else { ext_span },
                if let cst::Expr::Seq(items) = self.cst.expr(*body)
                if let cst::LamBinder::Name(x) = binder {
                if let Err(refusal) = &mut read {
                if let Item::SigmaBinder { .. } = it {
                if let Some((_, es)) = motives {
                if let Some((_, g, at)) = self.head_of_a_line.clone().filter(|it| it.0 == *t) =>
                if let Some(t) = self.escaped_part(*inner, start) {
                if refusal.kind != ScopeErrorKind::ResourceLimit
                if self.ops_at(start).is_part(text) {
                if self.pattern_mode && !self.is_pattern_head(text) {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                if self.pattern_mode {
                inner,
                kw,
                let (name, here) = ("←", self.locals.len());
                let (of, mut fs) = (self.expr_scoped(*of)?, Vec::new());
                let at = self.span(t);
                let base = self.locals.len();
                let body = self.expr(*body)?;
                let cap = self.expr(*cap)?;
                let contents = match inner {
                let ends = [self.expr(*r)?, self.expr(*s)?];
                let ends = [self.expr(*r)?, self.expr(*s)?];
                let fs = self.record_type_fields(fields);
                let head = self.group_mut().global_at(g, at, span);
                let item = read(s, it, &mut rest, Some(&out), here);
                let kind = match self.toks.kind(*kw) {
                let line = self.line(line)?;
                let line = self.line(line)?;
                let may_lift = s.may_lift;
                let mut bs = Vec::new();
                let mut cs = Vec::new();
                let mut fs = Vec::new();
                let mut keep = ACTION_WORDS_CAP.min(words.len());
                let mut ms = Vec::new();
                let mut read = (|| -> SResult<(Option<Node>, Node)> {
                let mut ts = Vec::new();
                let n = grp!(self).hole(None, contents, span);
                let n = grp!(self).refused(refusal);
                let n = match (refused, self.names_may_be_lent.clone()) {
                let n = match self.toks.kind(*t) {
                let n = self
                let n = self.group_mut().cofibrations(span);
                let n = self.group_mut().hole(name, None, span);
                let n = self.group_mut().interval(span);
                let n = self.group_mut().placeholder(span);
                let n = self.group_mut().text(&text, span);
                let n = self.scoped(|s| s.term(*inner))?;
                let n = self.syntax_use(*open, *body, span)?;
                let name = (self.toks.kind(*t) == TokKind::NamedHole).then_some(*t);
                let name = name.map(crate::names::NameRef::of_name_tok);
                let op = self.do_operator(DO_BIND, Some(self.span(*arrow)), false, at, outside)?;
                let outside = self.locals.len();
                let parts = [self.expr(*r)?, self.expr(*s)?, self.expr(*cap)?];
                let parts = here.pattern(op).iter().filter(|it| matches!(it, Part(_)));
                let refused = if self.ops_at(here).is_part(name)
                let rest = self.scoped(|s| {
                let s = self.site(span);
                let s = self.site(span);
                let scrut = match scrut {
                let text = antt_text::quoted::read(written).expect("the lexer read it");
                let text = self.text(*t);
                let through = matches!(
                let tubes = self.tubes(tubes)?;
                let tubes = self.tubes(tubes)?;
                let ty = match ty {
                let ty = self.expr(binder.ty)?;
                let v = self.expr_scoped(*val)?;
                let val = self.statement_term(*val, outside)?;
                let value = self.statement_term(*val, outside)?;
                let written = self.toks.text(self.src, *t);
                levels,
                lhs, ty, val, body, ..
                line,
                line,
                match read? {
                match self.name(t, at) {
                match self.named_spelled(text, span, span, usize::MAX)? {
                motives,
                Named::Part => SeqItem::Part {
                Named::Tactic(tactic) => {
                Named::Term(n) => self.operand(n, span),
                None => Bind::Again { name },
                Ok(self.do_apply(op, val, rest, at))
                open,
                open,
                open, name, val, ..
                r,
                r,
                r, s, cap, tubes, ..
                refusal
                refusal.kind,
                return Ok(ext);
                return Ok(grp!(self).refused(refusal));
                return self.err(self.span(*name), Plain::GoesOnBehindADoBlock);
                return self.err(self.span(at), Plain::RestInARecordsValue);
                return self.err(span, Plain::NotAPattern);
                return self.pun(*open, *name, span);
                return self.record_pat_to_match((fields, *close), span);
                return true;
                s,
                s,
                s.may_lift = may_lift && through;
                s.may_lift = may_lift;
                s.ops.generation(),
                s.takes_its_projections(out.items.last_mut().expect("just pushed"), &mut rest);
                ScopeErrorKind::ResourceLimit | ScopeErrorKind::Internal
                scrut,
                self.a_printed_blank_is_read(*t);
                self.behind_a_block.clear();
                self.check_distinct(base, &crate::matter::scope::BindsTogether::SigmaBinder)?;
                self.item_levels(levels, span)?
                self.item_sys(sys, before.is_none_or(|it| it.items.is_empty()), span)?
                self.may_lift = false;
                self.operand(head, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.operand(n, span)
                self.record(span, s, ResKind::Hole);
                self.record(span, s, ResKind::Hole);
                self.scoped(|s| {
                self.truncate_locals(outside);
                self.uses.unread.set(true);
                self.uses.unread.set(true);
                SeqItem::Named(self.arg_label(*open, *name), v, span)
                SeqItem::Operand(self.finish_coe(kind, ends, line, body, span))
                SeqItem::Operand(self.finish_com(ends, line, cap, tubes, span))
                SeqItem::Operand(self.finish_elim(scrut, ms, cs, span)?)
                SeqItem::Operand(self.finish_hcom(parts, tubes, span))
                SeqItem::Operand(self.finish_record(None, fs, span))
                SeqItem::Operand(self.finish_record(Some(of), fs, span))
                SeqItem::Operand(self.finish_record_type(fs?, span))
                SeqItem::Operand(self.finish_tuple(ts, span))
                SeqItem::Operand(self.list((*open, *close), elems, span)?)
                SeqItem::SigmaBinder(bs, self.locals.len() as u32, self.span(*times), span)
                Some(ty) => Bind::Named { name, kind, ty },
                Tm::Ext(dims, inner, faces),
                Tm::Head(head) => head.clone(),
                Tm::Proj(of, field) => Head::ProjOf {
                Tm::Refused(_) => return Ok(cons),
                TokKind::ProjNum(k) => g.proj_n_written(whole, k, t, span),
                true => match self.pat_paren(e, self.cst.expr_span(self.toks, e))? {
                tubes,
                while !words.is_char_boundary(keep) {
                words.push(' ');
                words.push_str(" …)");
                words.push_str(mark);
                words.truncate(keep);
                {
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
                } => {
                } else if !self.in_a_do_block {
                } else {
                } else {
                } if grp!(s).sort_of(ty) == NodeSort::Interval => {
                })
                })
                })();
                })?;
                },
                },
                },
                };
                };
                };
                };
                };
                };
                };
            && !matches!(
            && !self.a_plugin_was_at_fault
            && !self.ops_at(here).is_part(arrow)
            && before.iter().any(|e| binds(*e, what.name.spelled()))
            && before.trim_end_matches(' ').ends_with('\n')
            && expected.iter().any(|part| part.text() == self.text(next))
            && let [_, Item::Name(t), ..] = items.as_slice()
            && let cst::Expr::Seq(items) = self.cst.expr(e)
            && let Finding::NotInScope { what } = &**found
            && let Finding::NotInScope { what } = &**found
            && let Finding::PartExpectedToContinue { expected, .. } = &**found
            && let Some(before) = self.src.get(..refusal.span.start as usize)
            && let Some(face) = grp!(self).raw_cof(one)
            && let Some(next) = stmts.get(1).map(|it| self.cst.stmt_toks(it).0)
            && let Tm::Sub(inner, faces) = ast!(s).get(cod_r)
            && matches!(ast!(self).get(one), Tm::Cof(_))
            && matches!(lhs, cst::LetLhs::Name(t) if self.text(*t) == what.name.spelled())
            && refusal.kind == ScopeErrorKind::Scope;
            && refusal.message.added().is_empty()
            && refusal.message.added().is_empty()
            && refusal.message.added().is_empty()
            && refusal.span.start < self.span(next).start
            && refusal.span.start <= self.span(*t).start
            && self.lookup_frames(arrow).is_none()
            && self.lookup_local(arrow).is_none()
            && self.lookup_pending(arrow).is_none()
            && self.names_may_be_lent.is_some()
            && self.text(*t) == arrow
            && self.toks.kind(TokIx(next.0 - 1)) == TokKind::VSep
            && self.use_at_fault.is_none()
            && written_sub
            (self.group_mut().raw_ast()).replace(cons, Tm::OpApp { op, parts, args });
            );
            );
            );
            *item = self.operand(projection, span);
            // (a refusal further on has read the `<-`: the first item may bind it, or be a tactic that takes the word)
            // (an action's words hold those of the actions inside it: without a cap, nested deep, they would be quadratic in the text)
            // (each `∷` is placed at the bracket or the comma before its element)
            // (in a term the item before it has taken it: [`Self::takes_its_projections`])
            // (not twice, under two `let`s of one name)
            // (or it writes an operator that a refused `open` would have brought: the hole stands all the same)
            // (still pushed raw: its parts are copied out of the restriction the operator resolver
            // (the binders are read in a function of its own, so that its locals are off the stack
            // (to the editor `←` is a part of the operator, as `>>=` would be)
            // (whether the telescope and the codomain make a Π or an extension type is decided in a
            // `?12`, as antt prints a blank, is read as `_` is
            // before the body, where a nested λ continues, is scoped)
            // function of its own, whose locals are not on the stack while the codomain, where a
            // nested Π continues, is scoped)
            // placed, and faces built again through the builder would bind their `∀`s twice. The
            // restriction and the dimensions' `𝕀` are left in the arena with nothing holding them)
            // the depth at which a name is told from an operator's part: the sequence's own, and behind a Σ binder its body's
            _ => BinderKind::Explicit,
            _ => None,
            assert_eq!(
            BinderKind::Cof
            BinderKind::Explicit
            body,
            cst::Expr::Arrow { dom, arrow, cod } => self.expr_arrow(*dom, *arrow, *cod, span),
            cst::Expr::Do(block) => self.expr_do(block),
            cst::Expr::Lam { binders, body, .. } => self.expr_lam(binders, *body, span),
            cst::Expr::Let {
            cst::Expr::Pi { binders, cod, .. } => self.expr_pi(binders, *cod, span),
            cst::Expr::Seq(items) => match items.as_slice() {
            cst::Expr::Seq(items) => self.seq(items, span),
            cst::Expr::Unfold { names, body, .. } => self.expr_unfold(names, *body, span),
            cst::Stmt::Bind { binder, arrow, val } => {
            cst::Stmt::Expr(e) => {
            cst::Stmt::Let { lhs, ty, val, .. } => {
            e = body;
            end = span.end;
            Err(None) => return self.no_name_for_a_list(name, sign, outside),
            Err(refusal)
            Err(refusal) if left_unparsed(&refusal.message) || self.passes_a_grouping(&refusal) => {
            Err(refusal) if self.goes_on_past(&refusal) => refusal,
            Err(refused) => return self.err(at, refused.why),
            Err(Some(why)) => grp!(self).refused(why),
            false => Self::seq_item,
            false => {
            found::noting(&mut refusal.message, Note::ACommaEndsABinder);
            found::noting(&mut refusal.message, Note::ALetHasNoClauses);
            found::noting(&mut refusal.message, Note::ThePartBeginsAStatement);
            grp!(self).stands_for_a_block(made, at);
            if !here.with_part(text).into_iter().any(is_later) {
            if bs.is_empty() {
            if found {
            if span.start == span.end {
            if span.start > end && !tight {
            if words.len() > ACTION_WORDS_CAP || (last..close.0).contains(&k) {
            Item::Action {
            Item::Coe {
            Item::CofBrack { cof, .. } => SeqItem::Operand(self.item_cof(cof, true, span)?),
            Item::CofParen { cof, .. } => SeqItem::Operand(self.item_cof(cof, false, span)?),
            Item::Com {
            Item::Elim {
            Item::F(_) => {
            Item::Hcom {
            Item::Hole(t)
            Item::Hole(t) => {
            Item::HoleFilled { inner, .. } => {
            Item::I(_) => {
            Item::InstancePun { .. } => return self.err(span, Plain::InstanceArgumentWithNoValue),
            Item::InstancePun { open, name, .. } if self.pattern_mode => {
            Item::Levels {
            Item::List { open, elems, close } => {
            Item::Name(t) => {
            Item::Name(t) | Item::QName(t)
            Item::NamedArg {
            Item::Numeral(t) => {
            Item::Paren { inner, .. } => {
            Item::Proj(_) => return self.err(span, Plain::NotAPattern),
            Item::QName(t) => match (self.item_qname(*t, span))
            Item::RecordLit { close, .. } if let Some(at) = self.toks.rest_before(*close) => {
            Item::RecordLit { fields, .. } => {
            Item::RecordLit { fields, close, .. } if self.pattern_mode => {
            Item::RecordUpdate { .. } if self.pattern_mode => {
            Item::RecordUpdate { of, fields, .. } => {
            Item::RecTy { fields, .. } => {
            Item::SigmaBinder { binder, times } => {
            Item::Syntax { open, body, .. } => {
            Item::Sys(sys) => {
            Item::Tail(e) => {
            Item::Text(t) => {
            Item::Times(_) => SeqItem::Times(span),
            Item::Tuple { elems, .. } => {
            Item::Type { level, .. } => SeqItem::Operand(self.item_type(level, span)?),
            Item::Underscore(t) => {
            kind,
            let (found, body) = match self.cst.expr(e) {
            let (inner, faces) = (*inner, faces.clone());
            let (kind, span) = (self.toks.kind(TokIx(k)), self.span(TokIx(k)));
            let (label, kind) = (self.span(t), self.toks.kind(t));
            let (parts, args) = (vec![sign], vec![Some(element), Some(rest)]);
            let (sign, whole) = match k {
            let (span, whole) = (g.raw_ast_ref().span(*of).join(label), g.raw_node(*of));
            let (text, here) = (self.text(*name), self.ops_at(self.locals.len()));
            let [Item::Tail(_), Item::Name(name)] = pair else {
            let at = (self.span(block.kw)).join(self.span(self.cst.stmt_toks(last).1));
            let base = s.locals.len();
            let base = s.locals.len();
            let body = s.term(body)?;
            let body = s.term(body)?;
            let bs = s.lam_binders(binders)?;
            let bs = s.telescope(binders)?;
            let cod_t = s.term(cod)?;
            let cons = self.named_by_a_list(LIST_CONS, sign, whole, outside)?;
            let dims: Vec<TokIx> = suffix
            let ext = grp!(s).raw_node(ext);
            let ext = s.node(
            let ext_span = s.toks.span(dims[0]).join(ast!(s).span(cod_r));
            let first = self.cst.expr_toks(elems[k]).0;
            let g = self.group_mut();
            let generation = s.ops.generation();
            let is_it = |t: &TokIx| self.text(*t) == name;
            let is_later = |op| {
            let mut here = start;
            let mut out = ReadSoFar::with_room(items.len());
            let mut rest = items.iter();
            let name = self.bind(n, local_kind, module_params)?;
            let op = match ast!(self).get(cons) {
            let pat = match lhs {
            let projection = match kind {
            let proofs = grp!(self).prf(face, span);
            let read = s.reader_of_items();
            let read = self.term(e);
            let rest = grp!(self).lam(vec![LamBind::Name(lift.x)], made, lift.at);
            let start = s.locals.len();
            let suffix = bs.split_off(bs.len() - ndims);
            let tight = words.ends_with('(') || matches!(kind, TokKind::RParen | TokKind::Comma);
            made = self.do_apply(lift.op, lift.val, rest, lift.at);
            marker: self.span(arrow),
            match b {
            match b {
            match b {
            NodeSort::Cofibrations => LocalKind::Cof,
            NodeSort::Interval => LocalKind::Dim,
            NodeSort::Prf | NodeSort::Other => LocalKind::Term,
            None => None,
            None => self.finds_cold(at, |_| {
            None => self.resolutions.truncate(recorded),
            None => self.scoped(|s| s.term(e)),
            None if let Some(why) = self.names_may_be_lent.clone() => Ok(grp!(self).refused(why)),
            Ok(grp!(s).lam(bs, body, span))
            Ok(n) => n,
            Ok(s.let_node(pat, ty, value, body, span))
            Ok(tok) => tok,
            out.push(match ty.take() {
            pat,
            read => return read,
            read => return read,
            read.push(match self.pattern_mode {
            refusal.message = self.not_in_scope_at(arrow, here, refusal.span);
            refusal.span = self.span(*t);
            resolved => resolved?,
            rest = cons;
            rest.next();
            return Ok(body);
            return Ok(grp!(s).pi(bs, ext, span));
            return Ok(self.placed(proofs, span));
            return read;
            return refusal;
            row.kind = ResKind::OperatorPart;
            s.a_later_part_follows_each_block(items)?;
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Lambda)?;
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
            s.check_ops(items.len());
            s.pi_or_extension(bs, cod_t, cod, span)
            s.resolve_term(start, out, span)
            self.behind_a_block.push(self.span(*name));
            self.frames.len(),
            self.frames.len(),
            self.levels.len(),
            self.levels.len(),
            self.locals.len(),
            self.locals.len(),
            self.may_lift = false;
            self.may_lift = true;
            self.names_may_be_lent
            self.names_may_be_lent = None;
            self.pending.len(),
            self.pending.len(),
            self.refusals_passed.push(refusal.clone());
            self.went_on = true;
            Some(_) => {
            Some(n) => Ok(n),
            Some(t) => Some((self.term(t)).map_err(|e| self.noting_a_clause_in_a_let(lhs, e))?),
            Some(t) => {
            TokKind::LBrace => BinderKind::Implicit,
            TokKind::LInstance => BinderKind::Instance,
            true => Self::seq_item_or_a_placeholder,
            true => SeqItem::Operand(self.anonymous_pattern(NO_NAME, span)),
            ty,
            ty: dom_t,
            value,
            while let Some((_, mark)) = marks.next_if(|m| m.0 == span.end && m.1 != "(") {
            while let Some(it) = rest.next() {
            words.extend(marks.next_if_eq(&(span.start, "(")).map(|m| m.1));
            words.push_str(span.text(self.src));
            {
            {
            {
            {
            || (self.reads_on || self.passes_unknown_members)
            || self.goes_on_past(refusal);
            || under_a_star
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
            } => self.expr_let(lhs, ty.map(|(_, t)| t), *val, *body, span),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            }),
            });
            });
            },
            },
            };
            };
            };
            };
            };
            };
            };
        &'a Item,
        &mut Self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut std::slice::Iter<'a, Item>,
        &self,
        (above.filter(|it| it.span.start <= refusal.span.start)).unwrap_or(refusal)
        (open, arrow, close): (TokIx, TokIx, TokIx),
        (open, close): (TokIx, TokIx),
        (open, close): (TokIx, TokIx),
        (self.may_lift, self.lift_from) = (true, (self.locals.len(), outside));
        (self.may_lift, self.lift_from) = around;
        (span, outside): (Span, usize),
        );
        );
        // ([`Self::is_an_argument`] may have set it for this sequence)
        // (a cofibration is no element: `[ φ ∧ ψ ]` is the type of its proofs)
        // (A nested action is lifted out of a sequence, and out of an arrow `A → B`, which binds nothing. Every other form binds, assumes, or is a block of its own.)
        // (after a face the codomain assumes it, so no nested action is lifted out of there)
        // (but it does not leave them where only it refuses; a probe within a probe's contents is read likewise)
        // (in a reading that goes on past a refusal: each of the names has been refused)
        // (read as between parentheses)
        // (read before the type moves into the first name's binder)
        // (The action's words, token by token: one space where the source has a gap, none inside a round bracket's ends or before a comma. So comments and
        // (the check that elaborates leaves the contents at the first refusal and goes on behind them: a reading that goes on reads no more)
        // (the statements after the first have taken theirs away)
        // (to the editor a bracket or a comma is a part of the operator)
        // (what stands behind the refusal was not read)
        // `Bind::Named`, which carries the type, and a `Bind::Again` per later name
        // a system, not a parenthesized subtype) is the extension type (spec §4.3) — and
        // an `𝕀`-only telescope whose codomain is WRITTEN as `A [sys]` (a sequence ending in
        // B [sys]` being `(x : A) → (i j : 𝕀) → B [sys]`: a Π over the prefix into the
        // extension type (the spelling a constructor's type uses)
        // line breaks go, and a quoted text stays as it is.)
        // so is the trailing run of `𝕀` binders of a mixed telescope, `(x : A) (i j : 𝕀) →
        // the domain binds nothing: the codomain is scoped without a slot for it
        // the trailing run of explicit binders of type `𝕀`: a group `(i j : 𝕀)` is one
        ArgLabel { tok, instance }
        at: Span,
        at: Span,
        at: Span,
        before: Option<&ReadSoFar>,
        before: Option<&ReadSoFar>,
        binders: &'a [cst::Binder],
        binders: &'a [cst::LamBinder],
        body: ExprId,
        body: ExprId,
        body: Node,
        cod: ExprId,
        cod_t: Node,
        elems: &'a [ExprId],
        elems: &[ExprId],
        for &e in elems {
        for &n in names {
        for (k, element) in read.into_iter().enumerate().rev() {
        for b in binders {
        for b in binders {
        for b in bs.iter().rev() {
        for k in open.0..=close.0 {
        for lift in mine.into_iter().rev() {
        for pair in items.windows(2) {
        for row in &mut self.resolutions[recorded..] {
        found::noting(&mut why, crate::matter::scope::Note::AListAsksForIt);
        g.app(f, Explicit(b), at)
        goes_on
        grp!(self).let_(parts, span)
        if !lent {
        if goes_on {
        if let (Ok(made), Some(last)) = (&made, block.items.last()) {
        if let [one] = read[..]
        if let Some(crate::matter::Matter::Scope(found)) = refusal.message.matter()
        if let Some(Matter::Scope(found)) = refusal.message.matter()
        if let Some(Matter::Scope(found)) = refusal.message.matter()
        if ndims > 0
        if refusal.kind != crate::scope::ScopeErrorKind::Scope {
        if refusal.kind == ScopeErrorKind::Scope
        if self.may_lift && !matches!(cst.expr(e), cst::Expr::Seq(_) | cst::Expr::Arrow { .. }) {
        if unfolding.is_empty() {
        it: &'a Item,
        it: &'a Item,
        item: &mut SeqItem,
        kind: BinderKind,
        left_unparsed(&refusal.message)
        let (a, b) = self.cst.item_toks(it);
        let (arrow, here) = ("<-", self.locals.len());
        let (first, rest) = stmts.split_first().expect("a block ends in an expression");
        let (from, to) = self.cst.stmt_toks(first);
        let (mut words, mut end) = (String::new(), at.start);
        let (nf, nl, np, nv) = (
        let (nf, nl, np, nv) = (
        let (outside, mut read) = (self.locals.len(), Vec::with_capacity(elems.len()));
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        let (recorded, from) = (self.resolutions.len(), self.group_mut().nodes());
        let above = self.a_later_part_follows_each_block(items).err();
        let ahead_in_a_probe = self.passes_unknown_members;
        let around = (self.may_lift, self.lift_from);
        let around = std::mem::replace(&mut self.in_a_do_block, true);
        let at = self.span(from).join(self.span(to));
        let b = Bind::Domain {
        let base = self.locals.len();
        let binds = |mut e: ExprId, name: &str| loop {
        let body = self.term(body)?;
        let by: std::sync::Arc<str> = format!("{A_NESTED_ACTION}{words}`").into();
        let c = self.cof(cof, at)?;
        let cod_r = grp!(s).raw_ref(&cod_t);
        let cod_t = cod_t?;
        let cod_t = self.term(cod);
        let cst = self.cst;
        let dom_t = self.scoped(|s| s.term(dom))?;
        let end = self.span(close);
        let f = g.app(op, Explicit(a), at);
        let found = self.name_spelled(name, place, place, outside)?;
        let found = self.name_spelled(name, sign, at, outside)?;
        let from = self.group_mut().nodes();
        let g = self.group_mut();
        let goes_on = self.reads_on
        let in_a_probe = std::mem::replace(&mut self.in_a_probe, true);
        let instance = self.kind_opened_by(open) == BinderKind::Instance;
        let kind = if grp!(self).sort_of(&dom_t) == NodeSort::Prf {
        let known = self.lifts.len();
        let last = close.0.min(open.0 + ACTION_WORDS_CAP as u32);
        let lent = self.names_may_be_lent.is_some();
        let lent = || {
        let local_kind = match grp!(self).sort_of(&ty) {
        let made = self.do_from(&block.items, outside);
        let made = self.do_statement(stmts, outside);
        let may_lift = self.may_lift;
        let mine = self.lifts.split_off(known);
        let mut agains = 0;
        let mut bs = Vec::new();
        let mut made = made.map_err(|refusal| self.noting_a_part_below(stmts, refusal))?;
        let mut marks = self.toks.layout_on_one_line(shown).into_iter().peekable();
        let mut ndims = 0;
        let mut out: Vec<Bind<'t>> = Vec::new();
        let mut rest = self.named_by_a_list(LIST_NIL, end, end, outside)?;
        let mut ty = Some(ty);
        let mut why = self.not_in_scope_at(name, outside, at);
        let n = match found.ok_or_else(lent) {
        let n = self.scoped(|s| s.term(e))?;
        let n = self.term(e)?;
        let op = self.do_operator(DO_BIND, Some(self.span(arrow)), true, at, outside)?;
        let outside = self.lift_from.1;
        let outside = self.locals.len();
        let parts = crate::build::Let {
        let passes = (self.reads_on || ahead_in_a_probe) && self.wants_a_type_to_be_read(refusal)
        let passes = self.passes_unknown_members;
        let place = written.unwrap_or(at);
        let r = match self.resolve_seq(watermark, read, span) {
        let read = match self.escaped_part(e, start) {
        let read = self.scoped(|s| s.a_sequence(read));
        let read = self.term(e);
        let read = |s: &mut Self| {
        let reads_on = std::mem::take(&mut self.reads_on);
        let recorded = self.resolutions.len();
        let refusal = match read {
        let refusal = match self.seq_item(it, rest, before, start) {
        let s = self;
        let s = self;
        let shown = self.span(open).join(self.span(TokIx(last)));
        let span = cst.expr_span(self.toks, e);
        let span = self.item_span(it);
        let span = self.item_span(it);
        let tok = match self.syntax_unwritten("x", &by, at, false) {
        let ty = match ty {
        let under_a_star = ahead_in_a_probe
        let unfolding = self.unfolded(crate::matter::scope::UnfoldWord::Unfold, names, &[])?;
        let uses_met = self.uses_met;
        let v = self.node(span, Tm::PatVar(x));
        let val = self.scoped(|s| s.term(t))?;
        let value = self.term(val)?;
        let written_sub = matches!(s.cst.expr(cod), cst::Expr::Seq(items) if items.len() >= 2 && matches!(items.last(), Some(Item::Sys(_))));
        let x = Var::unwritten(tok, self.syntax_binder_id(tok));
        lhs: &'a cst::LetLhs,
        made
        match cst.expr(e) {
        match first {
        match found {
        match self.cst.expr(e) {
        match self.reads_on {
        match self.toks.kind(open) {
        match written {
        module_params: bool,
        module_params: bool,
        mut bs: Vec<Bind<'t>>,
        name: &'static str,
        name: &'static str,
        names: &[TokIx],
        nested: bool,
        Ok(())
        Ok(())
        Ok(bs)
        Ok(grp!(s).pi(bs, cod_t, span))
        Ok(grp!(self).pi(vec![b], cod_t, span))
        Ok(grp!(self).prf(c, at))
        Ok(grp!(self).raw_node(r))
        Ok(grp!(self).raw_take_here(n))
        Ok(grp!(self).raw_take_here(n))
        Ok(grp!(self).refused(refusal))
        Ok(grp!(self).unfold_in(unfolding, body, span))
        Ok(made)
        Ok(match it {
        Ok(match pattern_mode {
        Ok(out)
        Ok(rest)
        Ok(self.group_mut().local(x, at))
        Ok(self.placed(n, at))
        Ok(SeqItem::Named(self.arg_label(open, x), v, span))
        Option<&ReadSoFar>,
        out: &mut Vec<Bind<'t>>,
        outside: usize,
        outside: usize,
        passes
        pat: LetBind<'t>,
        read
        read
        read: ReadSoFar,
        read: Vec<TmRef>,
        refusal
        refusal
        refusal
        rest: &mut std::slice::Iter<'a, Item>,
        rest: &mut std::slice::Iter<'a, Item>,
        rest: &mut std::slice::Iter<'a, Item>,
        self.at_a_limit |= refusal.kind == ScopeErrorKind::ResourceLimit;
        self.behind_a_block.clear();
        self.bind_tok(x, LocalKind::Term)?;
        self.check_distinct(base, &crate::matter::scope::BindsTogether::Telescope)?;
        self.err(at, why)
        self.frames.truncate(nf, &mut self.ops);
        self.frames.truncate(nf, &mut self.ops);
        self.group_mut().made_for_no_text(from);
        self.group_mut().made_for_no_text(from);
        self.in_a_do_block = around;
        self.in_a_probe = in_a_probe;
        self.levels.truncate(nv);
        self.levels.truncate(nv);
        self.lifts.push(Lift { op, val, x, at });
        self.list_of((open, close), elems, read, (span, outside))
        self.may_lift = may_lift && kind != BinderKind::Cof;
        self.may_lift = may_lift;
        self.node(span, Tm::PatAnon(t))
        self.passes_unknown_members = passes;
        self.passes_unknown_members |= reads_on;
        self.pattern_mode = pattern_mode;
        self.pattern_mode = pattern_mode;
        self.probe(at)?;
        self.probe(span)?;
        self.reads_on && std::ptr::eq(self.cst, self.whole)
        self.reads_on = reads_on;
        self.refused_a_grouping |= !passes;
        self.scoped(|s| {
        self.scoped(|s| {
        self.scoped(|s| {
        self.skip_fresh = skip_fresh;
        self.skip_fresh = skip_fresh;
        self.span(a).join(self.span(b))
        self.telescope_as(binders, false)
        self.truncate_locals(nl);
        self.truncate_locals(nl);
        self.truncate_pending(np);
        self.truncate_pending(np);
        self.uses.unread.set(true);
        self.went_on |= under_a_star;
        sign: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        start: usize,
        start: usize,
        t: ExprId,
        ty: Node,
        ty: Option<ExprId>,
        ty: Option<Node>,
        use crate::build::Argument::Explicit;
        use crate::matter::scope::{Finding, Note};
        use crate::matter::{Matter, scope::Finding, scope::Note};
        use crate::matter::{Matter, scope::Finding, scope::Note};
        use crate::matter::{Matter, scope::Finding};
        use fixity::{Operators, PatElem::Part};
        usize,
        val: ExprId,
        value: Node,
        watermark: usize,
        while let (SeqItem::Operand(of), &[Item::Proj(t), ..]) = (&*item, rest.as_slice()) {
        written: Option<Span>,
        {
        {
        {
        {
        {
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
        }
        } else {
        })
        })
        })
        })
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[allow(clippy::type_complexity)]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> fn(
    ) -> Node {
    ) -> SResult<()> {
    ) -> SResult<Node> {
    ) -> SResult<Node> {
    ) -> SResult<Node> {
    ) -> SResult<Node> {
    ) -> SResult<Node> {
    ) -> SResult<Node> {
    ) -> SResult<SeqItem> {
    ) -> SResult<SeqItem> {
    ) -> SResult<SeqItem> {
    ) -> SResult<TmRef> {
    ) -> SResult<TmRef> {
    ) -> SResult<TmRef> {
    ) -> SResult<Vec<Bind<'t>>> {
    ) {
    // (The λ, let, Π and arrow arms are functions of their own marked `#[inline(never)]`: `term`
    // ---- application sequences
    // is paid once per level of a nested term, and written inline it would carry the locals of its
    // largest arm, the Π arm's, at every level.)
    ///
    /// (`◌>>◌` has no token). `nested`: the `←` is a nested action's, and `at` its place.
    /// [`Self::bind_group`] is.
    /// [`Self::do_from`] without the first statement's nested actions.
    /// [`Self::expr`] with the locals it binds popped afterward. The raw reference is made outside
    /// [`Self::pat_seq`] are paid once per level of a nested term in every reading.
    /// [`Self::resolve_seq`] for a term: the resolver writes the arena directly, and the raw
    /// [`Self::seq_item`] in a reading that goes on: for an item that is refused a placeholder stands, and what is in scope is what it was
    /// [`Self::term`] as a raw reference, for a caller that writes its own node into the arena
    /// `(← t)` where it can be lifted ([`Self::may_lift`]), at `at`: `t` is noted, to run before the statement, and what stands here is a variable that no text
    /// `[ a, b ]`, in a term or a pattern: `a ∷ b ∷ []`, by what the two names mean at the opening bracket (spec §2.3 "Lists").
    /// `[φ]` as a type, for a telescope. A function of its own, never inlined, as
    /// `let p = e in REST`, and the last statement is itself. The two names mean what they mean
    /// `op a b`, placed at `at`.
    /// `refusal`, of a `let`'s type, with a note if the name that it misses begins a line and is the one that `lhs` binds.
    /// `refusal`, of a tuple's component, with a note if the name that it misses is bound by a λ or `let` that ends one of the components `before`.
    /// `refusal`, or that of a name at or before it that cannot go on behind a `do` block, which is the likelier cause.
    /// `refusal`, with a note if the first of `stmts` lacks a part of an operator with which the second begins.
    /// `unfold ḡ in e`. (Never inlined: see [`Self::term`].)
    /// `{x}` or `⦃x⦄` as a pattern: it binds the argument under its own name.
    /// `◌>>=◌ e (λ b. REST)`, `e` then REST is `◌>>◌ e REST`, `let p = e` then REST is
    /// `◌>>=◌ t (λ x. REST)`, where `x` is the variable that stands in the action's place ([`Self::nested_action`]).
    /// `◌>>=◌` or `◌>>◌` as the name is resolved under the first `outside` locals, for the statement
    /// A `do` block (spec §2.3 "`do`") is sugar, and is gone from here on: `b ← e` then REST is
    /// A probe's contents, `e` of `{! e !}`. A probe is a question about the text and no part of it (spec §4.7), so a scope error in `e` does
    /// A Π/parameter telescope; leaves its named binders in scope. Names in one telescope are
    /// at `a`, or for want of a `◌>>◌`, and neither refusal leads to the hint for `<-` ([`crate::habits`]).
    /// at `at`. `written` is the statement's `←`, which stands for the name in the editor's tables
    /// at fault can leave the group in a state in which the declaration cannot go on ([`Self::syntax_use`]).
    /// before the item, as after a probe's contents ([`Self::a_probes_contents`]). Never inlined: the frames of [`Self::seq`] and
    /// caller, [`Self::term`], and, inlined there, would add a second result to its frame per level.
    /// directly and not through one of the builder's formers. Inlined, so that a term nested
    /// distinct.
    /// frame, which is paid once per level of a Π nested in a binder's type.
    /// here, so that a sequence's reader calls one function in one place, and its frame holds one result.)
    /// here.
    /// in scope is spelled `<-`, and `refusal` is a scope refusal that stands no further on. Read in order, such a statement is refused
    /// locals. Each node that the sugar makes is placed at the text of its own statement, so that is
    /// names. Its hint is a plain name, for whoever writes its binder. Its maker's name has the action's words, which a goal or a refusal inside the
    /// not refuse the declaration here: it is kept in `e`'s place ([`Tm::Refused`]), and whoever elaborates the contents gets it as
    /// One application sequence through mixfix resolution. A Σ binder in it binds to the end of
    /// One item of a sequence that began when `start` locals were in scope, classified. `rest`: the items after it, of
    /// paid once per level of a nested term in every reading.)
    /// probe's contents, such a name is the identifier (R1's escape).
    /// reference it returns is a node of this group. A function of its own: [`Self::seq`] has one
    /// Replaces `refusal`, made in the statement `e` of a `do` block, by the refusal of the statement's `<-`, if `e` is `a <- b`, nothing
    /// statement shows for it. An action inside `t` has been noted by then, so it runs first.
    /// that is nested too deep; and a refusal that comes once a use of imported syntax has been met in the contents, since a plug-in
    /// that were resolved before the error stay, and so do the nodes made, which nothing refers to. Not caught: the refusal of text
    /// The `let` of these parts. A function of its own: the former takes its parts as one value,
    /// The binders of one group `(x y : A)` of a telescope, added to `out`: the first name carries
    /// the error. What is in scope goes back to what it was at entry, as in [`Self::recovering`]; the editor's rows for the names
    /// The expression `e` of a statement of a block that stands under `outside` locals. A nested action in it can be lifted.
    /// The kind of binder or argument that stands in the brackets that `open` opens.
    /// The label `tok`, which stands in the brackets that `open` opens.
    /// The name that `e` is, if `e` is a single name that spells a name part of an operator in scope: between parentheses, or as a
    /// The nested actions `(← t)` of the first statement come before it, in the order in which they were met: `(← t)` then REST is
    /// The node of `name` as it is resolved under the first `outside` locals. It is looked up at `sign` and placed at `at`.
    /// The pattern `_`, whose token is `t`.
    /// the scope's closure, so that the closure hands [`Self::term`]'s result straight on.
    /// the sequence (the resolver rejects anything after the Σ's body), so its locals are popped
    /// the type. A function of its own, so that its locals are not in [`Self::telescope_as`]'s
    /// The Π over `bs` into `cod_t`, or the extension type it spells.
    /// through a sequence pays for no frame of it.
    /// Under `open p use *` a reading that elaborates nothing does not know the operators, so there it goes on in a probe's contents too.
    /// What [`Self::list`] builds of the elements that it has `read`. (A function of its own: the other's frame is paid at each level of a nest of lists.)
    /// What goes on behind a `do` block is a later part of an operator. That it is read so is seen when the sequence is resolved.
    /// What reads the items of a sequence: [`Self::seq_item`], or in a reading that goes on [`Self::seq_item_or_a_placeholder`]. (Chosen
    /// What the statements `stmts` stand for, the last ones of a block that stands under `outside`
    /// where an error in it is reported.
    /// where the block stands: no binder of a statement hides them.
    /// Whether `refusal`, of a sequence's operators, is only that one of them came by an `open` line and its fixity comes with a type, which this reading does not have.
    /// Whether nobody is told of a refusal here: so in a reading that goes on, except in a term that a plug-in asked for.
    /// Whether this reading goes on past `refusal` ([`Self::reading_on`]). If so, that is noted. (Never inlined: its callers' frames are
    /// Whether this reading goes on past `refusal`, which [`Self::resolve_seq`] gave: every item has been read by then. If not, notes that a grouping was refused.
    /// which a tactic's name takes those of its call ([`Self::tactic_call`]); the call is then the one item. `before`: the items before it, or `None` for an argument of a call.
    /// which would otherwise lie in [`Self::expr_let`]'s frame at every level of a nested `let`.
    /// Wraps `item` in the projections that touch it, and takes them off `rest`. Only a term in parentheses and a use of a plug-in's syntax have such projections.
    fn a_later_part_follows_each_block(&mut self, items: &[Item]) -> SResult<()> {
    fn arg_label(&self, open: TokIx, tok: TokIx) -> ArgLabel {
    fn at_an_ascii_arrow(&self, e: ExprId, refusal: &mut ScopeError) {
    fn bind_group(
    fn do_apply(&mut self, op: Node, a: Node, b: Node, at: Span) -> Node {
    fn do_operator(
    fn do_statement(&mut self, stmts: &'a [cst::Stmt], outside: usize) -> SResult<Node> {
    fn escaped_part(&self, e: ExprId, start: usize) -> Option<TokIx> {
    fn expr_arrow(&mut self, dom: ExprId, arrow: TokIx, cod: ExprId, span: Span) -> SResult<Node> {
    fn expr_lam(
    fn expr_let(
    fn expr_pi(&mut self, binders: &'a [cst::Binder], cod: ExprId, span: Span) -> SResult<Node> {
    fn expr_unfold(&mut self, names: &[TokIx], body: ExprId, span: Span) -> SResult<Node> {
    fn lam_binders(&mut self, binders: &'a [cst::LamBinder]) -> SResult<Vec<LamBind<'t>>> {
    fn let_node(
    fn list(
    fn list_of(
    fn named_by_a_list(
    fn nested_action(
    fn no_name_for_a_list(&self, name: &str, at: Span, outside: usize) -> SResult<TmRef> {
    fn noting_a_clause_in_a_let(&self, lhs: &cst::LetLhs, mut refusal: ScopeError) -> ScopeError {
    fn noting_a_part_below(&self, stmts: &[cst::Stmt], mut refusal: ScopeError) -> ScopeError {
    fn or_of_a_line_above(&mut self, items: &[Item], refusal: ScopeError) -> ScopeError {
    fn past_a_comma(&self, before: &[ExprId], mut refusal: ScopeError) -> ScopeError {
    fn pi_or_extension(
    fn proof_type(&mut self, cof: &'a cst::Cof, at: Span) -> SResult<Node> {
    fn pun(&mut self, open: TokIx, x: TokIx, span: Span) -> SResult<SeqItem> {
    fn seq_item_or_a_placeholder(
    pub(super) fn a_probes_contents(&mut self, e: ExprId, start: usize) -> SResult<Node> {
    pub(super) fn anonymous_pattern(&mut self, t: TokIx, span: Span) -> TmRef {
    pub(super) fn do_from(&mut self, stmts: &'a [cst::Stmt], outside: usize) -> SResult<Node> {
    pub(super) fn expr(&mut self, e: ExprId) -> SResult<TmRef> {
    pub(super) fn expr_do(&mut self, block: &'a cst::Block<cst::Stmt>) -> SResult<Node> {
    pub(super) fn expr_scoped(&mut self, e: ExprId) -> SResult<TmRef> {
    pub(super) fn goes_on_past(&mut self, refusal: &ScopeError) -> bool {
    pub(super) fn item_span(&self, it: &Item) -> Span {
    pub(super) fn kind_opened_by(&self, open: TokIx) -> BinderKind {
    pub(super) fn passes_a_grouping(&mut self, refusal: &ScopeError) -> bool {
    pub(super) fn reader_of_items(
    pub(super) fn refusals_are_untold(&self) -> bool {
    pub(super) fn resolve_term(
    pub(super) fn seq(&mut self, items: &'a [Item], span: Span) -> SResult<Node> {
    pub(super) fn seq_item(
    pub(super) fn statement_term(&mut self, e: ExprId, outside: usize) -> SResult<Node> {
    pub(super) fn takes_its_projections(
    pub(super) fn telescope(&mut self, binders: &'a [cst::Binder]) -> SResult<Vec<Bind<'t>>> {
    pub(super) fn telescope_as(
    pub(super) fn term(&mut self, e: ExprId) -> SResult<Node> {
    pub(super) fn wants_a_type_to_be_read(&self, refusal: &ScopeError) -> bool {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Expressions, and the items of an application sequence.
impl<'a, 't> Scoper<'a, 't> {
use super::*;
}
