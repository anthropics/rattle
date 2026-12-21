























                                &crate::matter::scope::OnlyBindsNames::HypothesisPattern,
                                .get(*g)
                                .name
                                .next()
                                .rsplit('.')
                                .to_string(),
                                .unwrap_or_default()
                                self.lookup_blocks(self.text(*w)),
                                Some(Visible::Global(g)) if self.globals.get(g).kind == GlobalKind::Def
                                t,
                                written.push(part);
                            "an operator in scope".to_string()
                            && matches!(
                            && self.globals.file_of(*g) == self.file =>
                            && self.text(*w) != self.text(fname)
                            ) =>
                            )?;
                            ..
                            .any(|p| p.tok == tok && p.kind == ResKind::Con) =>
                            .named(self.text(tok))
                            .pending
                            _ => None,
                            format!("; an operator's argument places are written `◌`: `{meant}`")
                            if !written.contains(&part) {
                            let part = format!("`{}`", crate::names::shown(part.text(self.src)));
                            msg.push_str(": the left side reads as an operator's application");
                            op: Head::Global(..) | Head::Sibling(_),
                            parts,
                            Pat::Var(x) => Some(s.named_at(*x)),
                            self.binds_no_constructor(
                            self.globals
                            || s.goes_on_past(&refusal) =>
                            }
                        ". If {parts} was meant as a variable, rename it: a name part of {whose} cannot be bound here"
                        "this clause follows the signature of `{0}` but does not define it (a clause is `{0}` applied to patterns, in prefix or operator form){1}",
                        "this is a clause of `{w}`, standing among `{0}`'s: a definition's clauses go directly below its own signature, so move it up to `{w}`'s (or move what stands between `{w}`'s signature and this clause out of the way)",
                        && !self.the_host_refuses(&i.spelling)
                        && (parts.first()).is_some_and(|first| *first != self.span(*w)) =>
                        && self.is_a_constructor(i.global)
                        && self.lookup_frames(&i.spelling).is_none()
                        &crate::matter::scope::OnlyBindsNames::PatternOfALambdaOrALet,
                        (PatHead::Con(Vec::new()), lhs_span, Vec::new())
                        )
                        *t,
                        .collect(),
                        .map(|a| (None, *a, a.map_or(hs, |a| ast!(self).span(a))))
                        // (each spelling once: `◌⁇◌⁇◌` has one)
                        _ => None,
                        crate::matter::scope::Finding::LevelArgumentsInAPattern
                        crate::names::shown(&self.text(fname)),
                        crate::names::shown(&self.text(fname)),
                        crate::names::with_holes(self.text(fname)).map_or(String::new(), |meant| {
                        field: s.named_at(f.name),
                        for part in parts {
                        for t in [x, h] {
                        if !matches!(ast!(self).get(t), Tm::OpApp { .. })
                        if matches!(p, Pat::Anon(it) if it == NO_NAME)
                        if self
                        if self.globals.get(*g).kind == GlobalKind::Def
                        Item::Name(t) | Item::Underscore(t) => Some(*t),
                        let mut written: Vec<String> = Vec::new();
                        name: match &p {
                        None => {
                        Ok(SeqItem::Operand(self.node(span, Tm::PatHyp(x, h))))
                        PatHead::Sibling(tok)
                        return self.is_no_pattern(head_span, Plain::NameBeingDeclaredInAPattern);
                        return self.no_pattern(self.unless_a_sign_was_bound(refusal, span));
                        self.bind_tok(h, LocalKind::Term)?;
                        self.bind_tok(x, LocalKind::Term)?;
                        Some(
                        Some(Item::Name(w)),
                        Some(self.text(*w).to_string())
                        Some(w) => format!("`{}`", crate::names::shown(w)),
                        Some(written.join(" or "))
                        Tm::OpApp {
                        w = crate::names::shown(&w)
                        }
                        }
                        }
                        })
                        },
                        },
                    && !ast!(self).stands_in_no_text(t)
                    && !self.is_pattern_head(self.text(*t))
                    && !self.ops_at(self.locals.len()).is_part(self.text(*t)) =>
                    (
                    (_, Some(Item::Name(w)))
                    (Ok((Head::Global(g, _), _, _)), _)
                    (Some(x), Some(h)) => {
                    ) if self.text(*w) == self.text(fname)
                    ));
                    ),
                    ),
                    )?;
                    // (the body is read all the same, under the variables that the side has bound)
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => return self.is_no_pattern(head_span, Plain::ConstructorExpectedAtTheHead),
                    _ => self.err(span, Plain::HypothesisPatternOfAnotherForm),
                    _ => self.tm_to_pat(t),
                    args.iter()
                    at,
                    con,
                    constructor: Self::name_spelling(op),
                    crate::matter::scope::Finding::ConstructorApplicationExpected
                    crate::matter::scope::Finding::FieldStandsTwiceInAPattern {
                    crate::matter::scope::Finding::HypothesisPatternAsAnArgument
                    crate::matter::scope::Finding::LeftSideOfACaseIsNoConstructor {
                    cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
                    Err(_) if self.applies_a_placeholder(t) => return Ok(Pat::Anon(NO_NAME)),
                    Err(refusal)
                    Err(refusal) => {
                    Head::Con(cs) => PatHead::Con(cs),
                    Head::Global(g, _) if self.globals.looks().is_a_pattern(g) => PatHead::Def(g),
                    Head::Sibling(_) if args.is_empty() => {
                    Head::Sibling(tok)
                    hs,
                    let ps = self.record_pat(fields, *close)?;
                    let ps = self.tuple_pat(elems)?;
                    let whose = match &other {
                    let x = self.push_local(None, *t, self.span(*t), LocalKind::Term, false);
                    msg.push_str(&format!(
                    name_part: found::name_part(part),
                    None => format!(
                    not_brought: Box::new(not_brought(q, op)),
                    Ok(grp!(self).tuple_record(ps, span))
                    Ok(grp!(self).tuple_tuple(ps, span))
                    Ok(s.anonymous_pattern(NO_NAME, span))
                    Ok(spine) => spine,
                    Ok(TuplePattern::anon(Blank::of_underscore(x)))
                    Ok(TuplePattern::name(self.bind_in_a_pattern(*t)?))
                    op.clone(),
                    pats,
                    pats.push(self.arg_to_pat(a)?);
                    refused => refused?,
                    return self.finds_cold(ast!(self).span(node), |_| {
                    s.went_on = true;
                    self.binds_no_constructor(
                    self.not_in_scope_at(self.text(t), self.locals.len(), at),
                    self.note_a_constructor_pattern(head_span, cons);
                    Some(w) => format!(
                    span: head_span,
                    spelled(&i.spelling)
                    Tm::PatHyp(..) => self.err(span, Plain::HypothesisPatternInATuple),
                    unlisted(&|s| atoms::has_a_hole(s) && atoms::atoms(s).any(|p| p == part))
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
                    });
                    },
                    };
                "only binders can enter scope inside a pattern"
                && let part = self.text(*y)
                && let Some((q, op)) =
                && let Tm::PatVar(y) = ast!(self).get(*a)
                (
                (con, *span, std::mem::take(pats))
                (PatHead::Rest, lhs_span, vec![ArgPat::Explicit(p)])
                )
                )
                .collect();
                .filter(|(_, i)| {
                .flat_map(|(q, rows)| rows.into_iter().map(move |i| (q, i)))
                .map(|(q, e)| (q, self.asked.all_of(e).some_names().at_hand()))
                .map(|(q, i)| (q, i.spelling.as_str()))
                // a bare name that is not a constructor in scope binds a variable, which a case
                // a clause of ANOTHER function this file declares, standing under this one's
                // cannot split on (`tt`, Prim.Unit's element, is such a name: Unit is a record
                // Not where the part that was read is the function's own name: then no variable is in question. And only for a global
                // operator's clause. Or one of its name parts was meant as a variable (R1).
                // or a sibling of its block: a constructor on a left side is most often a pattern that lacks its parentheses.
                // signature (typically its own is further up, with declarations in between): say
                // The function's own name stands first, and the side still reads as another operator's application. It may be that
                // whose — in operator form the resolved head, in prefix form the first item
                // with no fields, so there is nothing to match — the body alone will do)
                _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
                Arg::Explicit(a) => args.push((None, Some(*a), ast!(self).span(*a))),
                Arg::Levels(_) => {
                Arg::Named(x, a) => args.push((Some(*x), Some(*a), ast!(self).span(*a))),
                ArgPat::Explicit(Pat::Hyp(..)) | ArgPat::Named(_, Pat::Hyp(..))
                body,
                con,
                con_span: span,
                crate::matter::scope::Finding::LeftSideOfACaseIsNoConstructor { name: None }
                crate::matter::scope::Finding::LeftSideOfAClauseOfAnotherForm
                Err(refusal) if s.passes_a_grouping(&refusal) => {
                for a in args {
                generation,
                if (items[k + 1..].iter().filter_map(word)).any(|t| self.text(t).contains('›')) =>
                if let (PatHead::Con(cons), true) = (&con, pats.is_empty())
                if let Some(parts) = parts_written {
                if matches!(self.text(*t), "‹private" | "‹out" | "‹where-bound")
                Item::Name(t) => {
                Item::RecordLit { fields, close, .. } => {
                Item::Tuple { elems, .. } => {
                Item::Underscore(t) => {
                let (con, pats) = (PatHead::Def(*g), Vec::new());
                let (head, head_span, args) = match self.spine(t) {
                let at = self.span(t);
                let at = Span::new(before.len() - MARK.len(), before.len());
                let con = match head {
                let con = std::mem::replace(con, PatHead::Con(Vec::new()));
                let finding = Finding::NamePartOfAConstructorReadAsAVariable {
                let hs = parts.first().copied().unwrap_or(ast!(self).span(cur));
                let inner_span = cst.expr_span(self.toks, inner);
                let item = read(s, it, &mut rest, Some(&out), start)?;
                let mut msg = match &other {
                let mut pats = Vec::new();
                let name_of = |e: ExprId| match cst.expr(e) {
                let other = match (&spine, items.first()) {
                let parts_written = match (ast!(self).get(t), items.first()) {
                let refused = s.finds_cold(lhs_span, |s| {
                let said = self.err::<()>(at, self.not_in_scope_at(MARK, self.locals.len(), at));
                let t = self.pat_seq(items, inner_span)?;
                let t = self.pat_seq(items, span)?;
                let t = self.pat_seq(items, span)?;
                match (name_of(*dom), name_of(*cod)) {
                match ast!(self).get(t) {
                match refused {
                NoConstructor::ADefinitionHasTheName
                None => NoConstructor::NoneInScope,
                not_brought: not_brought(q, name),
                Ok(Pat::Con {
                Ok(Pat::Con { con, span, pats })
                Ok(SeqItem::Operand(t))
                out.items.push(item);
                p,
                pats,
                resolved => resolved,
                return ScopeError::of(ast!(self).span(*a), finding);
                return self.err(self.span(cst.expr_toks(lhs).0), msg);
                return self.finds_cold(ast!(self).span(cur), |_| {
                return self.finds_cold(self.span(f.name), |s| {
                return self.finds_cold(span, |_| {
                s.ops.generation(),
                s.patterns_read.retain(|p| !(p.there_only && p.at == span));
                said.err().unwrap_or(refusal)
                self.err(
                self.is_no_pattern(span, Plain::ItemInAPattern)
                self.tm_to_pat(t)
                Some((k, *t))
                Some(in_it) => NoConstructor::ABlockHasOne { in_it },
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
                })
                })
                });
                });
                });
                });
                };
                };
                };
                };
                };
                };
                };
            && self.text(*t) == self.text(fname)
            (None, None) => match self.a_block_that_has(name, true) {
            (None, Some((q, _))) => NoConstructor::AModuleHasOne {
            (Some(_), _) => NoConstructor::SomethingElseHasTheName,
            (Some(Visible::Global(g)), _) if self.globals.get(g).kind == GlobalKind::Def => {
            ) {
            );
            .or_else(|refusal| self.no_pattern(refusal))
            // (no variable can stand at the head of the first case, so nobody meant one)
            // a name that is no constructor was read as a pattern variable, which takes no arguments
            _ => None,
            _ => None,
            _ => Ok(()),
            _ => self.err(span, Plain::ComponentOfATuplePatternIsNoPattern),
            _ => self.err(span, Plain::PatternExpected),
            _ => self.err(span, Plain::PatternExpected),
            _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
            _ => self.is_no_pattern(span, Plain::NotAPattern),
            _ => self.op_head_parts(t),
            _ => vec![ast!(self).span(cur)],
            _ => {
            add: self.line_bringing(q, name),
            apps.push((cur, arg));
            assert_eq!(
            cst::Expr::Arrow { .. } => self.err(span, Plain::HypothesisPatternInATuple),
            cst::Expr::Arrow { dom, cod, .. } => {
            cst::Expr::Seq(items) => {
            cst::Expr::Seq(items) => {
            cst::Expr::Seq(items) => {
            cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
            cur = *f;
            cur = *f;
            false => Err(refusal),
            fields: fields.into_iter().map(named).collect(),
            found.first().copied()
            found.sort_unstable();
            if fields[..k].iter().any(|g| self.text(g.name) == label) {
            if first {
            if let Arg::Explicit(a) = arg
            if matches!(
            Item::Name(t)
            Item::Name(t) | Item::QName(t) => Some(*t),
            let (con, span, pats) = if let Pat::Con { con, span, pats } = &mut p {
            let base = s.locals.len();
            let body = s.expr(c.body)?;
            let label = self.text(f.name);
            let mut found: Vec<(&str, &str)> = (self.named_on_lines())
            let mut out = ReadSoFar::with_room(items.len());
            let mut p = s.tm_to_pat(t)?;
            let mut rest = items.iter();
            let p = self.arg_to_pat(a)?;
            let read = s.reader_of_items();
            let s = self.site(self.span(fname));
            let span = a.2;
            let t = s.pat_seq(items, lhs_span)?;
            match arg {
            match s.resolve_seq(start, out, span) {
            module: Self::name_spelling(&self.mounts.written(q)),
            name: Self::name_spelling(name),
            None => ArgPat::Explicit(p),
            None => refusal,
            None => self.tm_to_pat(tm)?,
            Ok((h, _, args)) if h == Head::Sibling(fname) => args,
            Ok(Case {
            out.push((f.name, part(self, f.val)?));
            out.push(self.tuple_pat_elem(e)?);
            pats.push(p);
            rest: self.toks.rest_before(close).is_some(),
            return Ok(ClauseLhs::Alias);
            return Ok(p);
            return self.finds_cold(lhs_span, |_| {
            return self.finds_cold(span, |_| crate::matter::scope::Finding::SectionAsAPattern);
            return self.finds_cold(span, |_| {
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
            self.record(self.span(*t), s, ResKind::Def);
            Some((k, t))
            Some(before) => {
            Some(p) => p,
            Some(x) => ArgPat::Named(x, p),
            spine => {
            t = *f;
            Tm::Head(h) => (h.clone(), ast!(self).span(cur), Vec::new()),
            Tm::Head(Head::Con(_) | Head::Sibling(_)) | Tm::App(..) | Tm::OpApp { .. } => {
            Tm::Head(Head::Global(..) | Head::FromOutside(_)) => {
            Tm::Head(Head::Global(g, _)) if self.globals.looks().is_a_pattern(*g) => {
            Tm::Head(Head::Local(_)) => self.is_no_pattern(span, Plain::BoundVariableInAPattern),
            Tm::OpApp { op, parts, args } => {
            Tm::OpApp { parts, .. } => parts.clone(),
            Tm::OpApp { parts, .. } => parts.clone(),
            Tm::PatAnon(x) => Ok(Pat::Anon(*x)),
            Tm::PatHyp(x, h) => Ok(Pat::Hyp(*x, *h)),
            Tm::PatVar(x) => Ok(Pat::Var(*x)),
            Tm::PatVar(x) => return Err(self.a_variable_is_applied(*x, cur, &apps)),
            true => Ok(Pat::Anon(NO_NAME)),
            while let Some(it) = rest.next() {
            why: Box::new(why),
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
            } else if !first && matches!(p, Pat::Var(_) | Pat::Anon(_)) {
            } else {
            })
            });
            });
            },
            },
            },
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (fields, close): (&[cst::RecField], TokIx),
        // (`x ∷ xs` as `x` applied to `∷` and `xs`): said where it is known to be so
        // a constructor of a module that a `use` line names, which no line brings in: its
        // a parenthesized pattern nests pat_seq → seq_item → pat_paren → pat_seq without `term`
        // a tuple pattern nests seq_item → tuple_pat_component → pat_seq without `term`
        // a tuple pattern nests tuple_pat → tuple_pat_elem → tuple_pat without `term`
        // an operator that is not in scope leaves its parts to be read as variables too
        // spelling, and the module as written (the first in the alphabet)
        // the application nodes outermost first, then the head, then the arguments innermost first
        at: Span,
        close: TokIx,
        const MARK: &str = "‹private";
        fields: &[cst::RecField],
        fields: &[cst::RecField],
        for &e in elems {
        for (_, arg) in apps.iter().rev() {
        for (k, f) in fields.iter().enumerate() {
        for (node, arg) in apps.into_iter().rev() {
        for a in args {
        if let [Item::Name(t)] = items.as_slice()
        if let Some(p) = (ast.take_tuple_pattern(t)).or_else(|| ast.take_nested_pattern(t)) {
        let (head, hs, mut args) = match ast!(self).get(cur) {
        let (named, tm, span) = a;
        let (written, parts) = fields.into_iter().unzip();
        let args = match self.spine(t) {
        let ast = grp!(self).raw_ast();
        let base = self.locals.len();
        let before = self.src.get(..span.start as usize).map(str::trim_end);
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst::Expr::Seq(items) = cst.expr(c.lhs) else {
        let cst::Expr::Seq(items) = cst.expr(lhs) else {
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_component)?;
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_elem)?;
        let finding = Finding::VariableAppliedInAPattern {
        let first = (items.iter().enumerate()).find_map(|(k, it)| match it {
        let generation = self.ops.generation();
        let head_parts = match ast!(self).get(t) {
        let lhs_span = cst.expr_span(self.toks, c.lhs);
        let mut apps = Vec::new();
        let mut cur = t;
        let mut cur = t;
        let mut out = Vec::new();
        let mut out = Vec::with_capacity(fields.len());
        let mut pats = Vec::new();
        let name = self.text(x);
        let named = |(label, p)| (crate::names::NameRef::of_name_tok(label), p);
        let not_brought = |q: &str, name: &str| NotBrought {
        let p = match grp!(self).raw_ast().take_nested_pattern(tm) {
        let r = self.a_sequence(|s| {
        let rest = self.toks.rest_before(close).is_some();
        let Some(tm) = tm else {
        let span = ast!(self).span(t);
        let span = cst.expr_span(self.toks, e);
        let span = cst.expr_span(self.toks, e);
        let span = cst.expr_span(self.toks, e);
        let span = cst.expr_span(self.toks, lhs);
        let start = self.locals.len();
        let t = self.pat_seq(items, span)?;
        let unlisted = |spelled: &dyn Fn(&str) -> bool| {
        let was = std::mem::replace(&mut self.pattern_mode, true);
        let whole = Pat::Record(span, crate::ast::Labels { written, rest }, parts);
        let why = match (self.lookup_frames(name), unlisted(&|s| s == name)) {
        let word = |it: &Item| match it {
        match ast!(self).get(cur) {
        match ast!(self).get(t) {
        match before.filter(|it| it.ends_with(MARK) && span.text(self.src).contains('›')) {
        match cst.expr(e) {
        match cst.expr(e) {
        match cst.expr(e) {
        match cst.expr(inner) {
        match first {
        match self.goes_on_past(&refusal) {
        matches!(ast!(self).get(t), Tm::PatAnon(it) if *it == NO_NAME)
        Ok((head, hs, args))
        Ok(b::RecordPattern {
        Ok(ClauseLhs::Patterns { pats, head_parts })
        Ok(match named {
        Ok(out)
        Ok(out)
        Ok(SeqItem::Operand(self.nested_pat(span, whole)))
        part: fn(&mut Self, ExprId) -> SResult<P>,
        r
        ScopeError::of(ast!(self).span(at), finding)
        self.check_distinct(base, &crate::matter::scope::BindsTogether::LeftHandSide)?;
        self.check_ops(items.len());
        self.err(at, why)
        self.no_mark_is_pasted(items)?;
        self.node(span, Tm::PatNest(p))
        self.pattern_mode = was;
        self.probe(span)?;
        self.probe(span)?;
        self.probe(span)?;
        self.probe(span)?;
        self.scoped(|s| {
        span: Span,
        t: TmRef,
        use crate::matter::scope::{Finding, NoConstructor, NotBrought};
        while let Tm::App(f, _) = ast!(self).get(cur) {
        while let Tm::App(f, _) = ast!(self).get(t) {
        while let Tm::App(f, arg) = ast!(self).get(cur) {
        why: impl Into<crate::message::Message>,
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
        })
        })
        })
        });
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
        };
        };
        };
    #[allow(clippy::type_complexity)]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> SResult<(Head, Span, Vec<(Option<ArgLabel>, Option<TmRef>, Span)>)> {
    ) -> SResult<b::RecordPattern<'t>> {
    ) -> SResult<Pat> {
    ) -> SResult<SeqItem> {
    ) -> SResult<Vec<(TokIx, P)>> {
    /// ([`Self::not_in_scope_at`]). Not where the word means something here: a constructor, the function whose clause this is, a part of an operator.
    /// [`Self::no_pattern`] of the refusal that finds `why` at `at`.
    /// `(x → h)`, which names the induction hypothesis of a recursive constructor field, and a
    /// `c p̄ ↦ body`; or, unless it is the `first` case, `x ↦ body`
    /// `refusal`, of something that is no pattern. In a reading that goes on ([`Self::reading_on`]) an anonymous pattern stands for it, so that a
    /// `{x = p}`'s `p`.
    /// A clause's left-hand side: the function (pending, as `Head::Sibling(fname)`) applied to
    /// A loop down the spine, not a recursion: a flat `c x₁ … xₙ` is n `App` nodes deep.
    /// A parenthesized item inside a pattern: `(x → h)`, or a nested pattern.
    /// A pattern sequence (a case's left side, a clause's left side, a parenthesized
    /// A record's pattern after a `λ`, before a `←` or in a `let`. `close`: its closing brace.
    /// A record's pattern in a clause or a case. Never inlined: the frame of its caller is paid once per level of a nested term.
    /// And only where a `›` follows: one can bind a variable of that spelling. Never inlined: [`Self::pat_seq`]'s frame is paid once per level
    /// constructor whose module is still to be fetched does not hide the right side: the variables of its arguments are bound already.
    /// Decompose an application (spine or operator node) into head, head span, and arguments
    /// in order: (label if `{x = …}`, term, span).
    /// its transient node was made, is MOVED out of that node: read twice, it would be empty.
    /// of a nested pattern.
    /// One argument read back. A `{x = p}`'s `p` is moved out of its transient node as a tuple's is.
    /// One component of a tuple's or a record's pattern in a clause or case: any pattern (matches §4.1) — except
    /// patterns, in prefix or operator form. Leaves the pattern variables in scope.
    /// Read a resolved pattern term back as a pattern. A tuple's or a record's pattern, already read back when
    /// record's component is not one.
    /// refused in words that do not say what a mark is. So the first word is refused, in the words that it gets in a term
    /// Refuses one of antt's marks that is pasted into a pattern, `‹out of reach a.b.c› ↦ …`. Its first word would bind a variable, and what follows would be
    /// sub-pattern): resolved like an expression with unbound names becoming pattern variables,
    /// The fields of a record's pattern, `record { x = p; y = q }`: each label, which binds nothing, and its part. One label twice is refused here.
    /// The refusal of a pattern whose head `at` is the variable `x`, applied to `apps`, outermost first.
    /// The span of the head name of an application spine (a loop down it, as [`Scoper::spine`]).
    /// The transient node that holds `p` until the sequence around it is resolved.
    /// then read back as a pattern tree. Leaves the pattern's variables in scope.
    /// What to say of the dotted name at `span`: `refusal`, or, if that name ends antt's mark on a private field (`r.‹private a.R.f›`), the words for a pasted mark.
    /// Whether the head of `t` stands for a pattern that this reading has gone on past.
    fn a_variable_is_applied(&self, x: TokIx, at: TmRef, apps: &[(TmRef, &Arg)]) -> ScopeError {
    fn applies_a_placeholder(&self, mut t: TmRef) -> bool {
    fn arg_to_pat(&mut self, a: (Option<ArgLabel>, Option<TmRef>, Span)) -> SResult<ArgPat> {
    fn fields_of_a_pattern<P>(
    fn no_mark_is_pasted(&self, items: &[Item]) -> SResult<()> {
    fn no_pattern(&mut self, refusal: ScopeError) -> SResult<Pat> {
    fn op_head_parts(&self, t: TmRef) -> Vec<Span> {
    fn spine(
    fn tm_to_pat(&mut self, t: TmRef) -> SResult<Pat> {
    fn tuple_pat_elem(&mut self, e: ExprId) -> SResult<TuplePattern<'t>> {
    pub(super) fn case(&mut self, c: &'a cst::Case, first: bool) -> SResult<Case> {
    pub(super) fn clause_lhs(&mut self, fname: TokIx, lhs: ExprId) -> SResult<ClauseLhs> {
    pub(super) fn is_no_pattern(
    pub(super) fn nested_pat(&mut self, span: Span, p: Pat) -> TmRef {
    pub(super) fn or_a_pasted_mark(&self, span: Span, refusal: ScopeError) -> ScopeError {
    pub(super) fn pat_of_expr(&mut self, e: ExprId) -> SResult<Pat> {
    pub(super) fn pat_paren(&mut self, inner: ExprId, span: Span) -> SResult<SeqItem> {
    pub(super) fn pat_seq(&mut self, items: &'a [Item], span: Span) -> SResult<TmRef> {
    pub(super) fn record_pat(
    pub(super) fn record_pat_to_match(
    pub(super) fn tuple_pat(&mut self, elems: &[ExprId]) -> SResult<Vec<TuplePattern<'t>>> {
    pub(super) fn tuple_pat_component(&mut self, e: ExprId) -> SResult<Pat> {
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
//! Patterns, and the left sides of clauses.
impl<'a, 't> Scoper<'a, 't> {
use super::*;
}
