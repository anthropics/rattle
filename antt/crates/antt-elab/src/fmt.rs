

















































































































                            .filter(|_| stays && self.ends_a_body)
                            .map(|kw| self.toks.span(kw).start),
                            let list = opened.as_ref().and_then(|line| line.list.as_ref());
                            list.into_iter().for_each(|list| self.using_list(list));
                            self.blank_line(0);
                            self.comments_on_lines(trivia, 0);
                            self.expr(*ty);
                            self.expr(*val);
                            self.lam_binder(binder);
                            || (self.groups.iter()).any(|g| g.ann.sep.is_some() && !g.shaped()));
                        && (self.around.iter().any(|a| a.stays)
                        (self.decl_indent, self.decl_col) = (around.decl_indent, around.decl_col);
                        ..
                        // (at column 0 a comment would stand outside the declaration that holds the term)
                        // …or still in that item
                        astray: kw
                        base: self.base,
                        close,
                        cof_toks(&f.cof).0,
                        ConDecl::Con { ty, .. } => self.expr(*ty),
                        ConDecl::Fixity(_) => {}
                        decl_col: self.decl_col,
                        decl_indent: self.decl_indent,
                        FieldDecl::Field { ty, opened, .. } => {
                        FieldDecl::Fixity(_) => {}
                        fields,
                        groups: self.groups.len(),
                        if trivia.iter().any(|x| matches!(x, Trivium::Comment(_))) {
                        k + 1 == cases.cases.len(),
                        k + 1 == s.faces.len(),
                        let file_col = self.toks.toks[0].col;
                        let trimmed = self.out.trim_end_matches([' ', '\n']).len();
                        let trivia = self.hanging_comments(&trivia, file_col, 0);
                        let width = (!several).then(|| body.chars().count());
                        of_do: kw.is_some(),
                        open,
                        self.base = around.base;
                        self.closed_astray = around.astray.or(self.closed_astray);
                        self.closed_do = Some(indent);
                        self.comments_on_lines(&trivia, indent + CONT_INDENT);
                        self.cst.expr_toks(c.body).1,
                        self.cst.expr_toks(c.lhs).0,
                        self.cst.expr_toks(f.body).1,
                        self.decl_indent
                        self.ends_a_body = !grown;
                        self.group(it.open, it.close, None, false);
                        self.item(name, name, k + 1 == names.len());
                        self.kw_line_indent + BLOCK_INDENT
                        self.lines.bodies.borrow_mut().insert(tok.span.start, width);
                        self.lines.grown.borrow_mut().insert(tok.span.start);
                        self.out.push('\n');
                        self.out.truncate(trimmed);
                        self.write(" ");
                        stays,
                        Stmt::Bind { binder, val, .. } => {
                        Stmt::Expr(e) => self.expr(*e),
                        Stmt::Let { lhs, ty, val, .. } => self.let_head(lhs, ty, *val),
                        }
                        }
                        }
                    && self.line_indent > self.decl_indent,
                    (self.bodies).push(self.out.len().saturating_sub(body.len())..self.out.len());
                    );
                    );
                    .any(|x| matches!(x, Trivium::Comment(_)));
                    .iter()
                    .pending
                    // (on several lines, inside what is being laid out on one: [`settled`])
                    // a term's first character; right behind `{` or a name of the caller's, `--` would not begin a comment
                    // back in the enclosing block, after the item that held this one
                    // members sit two past the line that the keyword counts as standing on (the file's own at the indentation that the printer was given)
                    // …unless one spanned lines: then this token starts a continuation line
                    _ if is_where => self.decl_indent + BLOCK_INDENT,
                    after: ends - from,
                    AnnotatedPat::Record {
                    AnnotatedPat::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
                    false => line.trim_end(),
                    for (k, &name) in names.iter().enumerate() {
                    if !self.out.is_empty() {
                    if around.of_do {
                    if it.open < cst.expr_toks(it.whole).0 {
                    if let Some(indent) = self.term_indent {
                    if self.lines.measuring.get() {
                    if self.term_indent.is_some_and(|i| i < self.start_column) {
                    if several {
                    let around = self.around.pop().expect("one for each block");
                    let grown = several
                    let indent = further(self.base);
                    let indent = if i == 0 {
                    let indent = self.blocks.pop().expect("a block was open");
                    let kw = (self.prev).filter(|&p| self.toks.kind(p) == TokKind::Rw(Rw::Do));
                    let mut trivia = std::mem::take(&mut self.pending);
                    let rest = std::mem::take(&mut self.pending);
                    let several = body.contains('\n');
                    let stays = kw.is_some() && self.stays;
                    let text = sp.text(self.src).trim_end();
                    match c {
                    match f {
                    match s {
                    None => further(self.base),
                    of: end - from,
                    saying: crate::token::said_of_a_use(e.message.finding()),
                    seen_comment = true;
                    self.after_comment = false;
                    self.ann.toks[cst.first_of_a_decl(*first).ix()].blank_before = true;
                    self.around.push(Around {
                    self.begins_a_piece(t, shape, indent);
                    self.blocks.push(indent);
                    self.cof(&f.cof);
                    self.cof(cof);
                    self.comments_on_lines(&rest, indent);
                    self.decl_block(&b.items);
                    self.expr(*e);
                    self.expr(*s);
                    self.expr(c.body);
                    self.expr(c.lhs);
                    self.expr(f.body);
                    self.expr(it.whole);
                    self.exprs(ms);
                    self.first_in_block = !stays;
                    self.first_in_block = false;
                    self.fresh_line(indent);
                    self.fresh_line(indent);
                    self.fresh_line(indent);
                    self.group(*open, *close, None, false);
                    self.group(*open, *close, None, false);
                    self.group(*open, *close, None, true);
                    self.group(open, close, None, false);
                    self.group(TokIx(names[0].0 - 1), *last, Some(Sep::Comma), false);
                    self.item(
                    self.item(
                    self.item_(it);
                    self.item_next = !stays;
                    self.item_next = false;
                    self.lam_binder(b);
                    self.newline(indent);
                    self.space();
                    self.space();
                    self.space();
                    self.toks.kind(p),
                    self.write(";");
                    self.write("| ");
                    self.write("|");
                    self.write(&body);
                    self.write(if self.at_tight_open() { " " } else { "  " });
                    self.write_comment(sp, text);
                    Some((_, margin)) => margin,
                    TokKind::LParen | TokKind::LBrace | TokKind::LInstance
                    trivia.extend_from_slice(self.toks.leading(t));
                    true => line,
                    work.push(inner);
                    work.push(inner);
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
                    } => self.record_fields(*open, fields, *close),
                    } else if grown {
                    } else {
                    } else {
                    });
                    };
                !tok.kind.opens_bracket(),
                "an opener the annotator did not register"
                && !self
                && !self.is_separator_here(tok.kind)
                && !self.lines.measuring.get()
                && !self.must_break
                && !tok.kind.closes_bracket()
                && let Some(block) = self.closed_astray.take()
                ) && !self.ann.toks[p.ix()].group.is_some_and(|g| g.spaced)
                ..
                ..
                ..
                ..
                ..
                ..
                ..
                ..
                ..
                ..Lines::default()
                .groups
                .is_some_and(|a| a.of_do && !a.stays && a.groups == self.groups.len());
                .is_some_and(|g| g.shaped() && g.ann.close == t);
                .last()
                .truncate(self.out.strip_suffix('\n').unwrap_or(&self.out).len());
                // (at the statements' own column it ends the block: a `where`, an `in`, a `let`'s `=`,
                // (not at the column of the block's own items)
                // an `open`'s `use` by §2.2 (5c), a closer by (5b); a name has to stand left of it)
                // block comments with no line break around them stay inline
                // what goes on after a `do` block must not be read as part of its last statement
                _ => further(indent),
                _ => self.real(t),
                again,
                again.iter().for_each(|it| self.lam_binder(it));
                ann: g,
                at = end + 1;
                base: self.base,
                Binder::Cof { open, cof, close } => {
                Binder::Typed(t) | Binder::Implicit(t) => self.typed_binder(t),
                body,
                brought: brought.to_vec(),
                cap,
                cases,
                close,
                close,
                close,
                close,
                close,
                close,
                close,
                code_point: c as u32,
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Forall { body, .. } => work.push(body),
                Cof::Joined(a, _, b) => work.extend([&**b, &**a]),
                Cof::Paren { open, inner, close } => {
                cof_toks(&tb.cof).0,
                column: self.column,
                continue;
                continue;
                crate::token::lex_stretch(src, at, syntax, map, guests)?
                deep: self.line_indent + ITEM_INDENT > DEEPEST
                Err(e) => self.refused = Some(e),
                Err(e) => Some(NotReadBack::Refused {
                false => refused_at_no_place(at.whole, import, &**plugin, &r),
                false => self.base,
                false => self.line_indent,
                fields,
                fields,
                fields,
                fields,
                fields,
                first = TokIx(first.0 - 2);
                first: crate::parse::quoted(first.encode_utf8(&mut [0; 4])),
                for (k, c) in cases.cases.iter().enumerate() {
                for (k, f) in s.faces.iter().enumerate() {
                for b in binders {
                for c in &dd.cons.items {
                for f in &rd.fields.items {
                for it in items {
                for s in &block.items {
                g.items_seen += 1;
                if !self.at_tight_open() {
                if first { None } else { g.ann.sep }
                if let Some((_, ms)) = motives {
                if let Some((open, close)) = bound.parentheses {
                if let Some((shape, _)) = joint {
                if let Some(b) = wh {
                if let Some(e) = inner {
                if let Some(first) = body.items.first().filter(|_| underscore.is_none()) {
                if let Some(it) = &u.applied {
                if let Some(s) = scrut {
                if self.must_break {
                if self.out.is_empty() {
                if self.toks.kind(*last) == TokKind::RParen {
                if sep_before == Some(Sep::Bar) {
                if sep_before == Some(Sep::Bar) {
                indent: self.line_indent,
                items_seen: 0,
                k + 1 == t.tubes.len(),
                let (first, last) = it.span_tokens();
                let end = at + line.len();
                let first = g.items_seen == 0;
                let first = self.cst.first_of_a_decl(d);
                let g = self.groups.last_mut().expect("inside a group");
                let indent = match joint {
                let indent = self.closed_do.map_or(indent, |c| indent.min(c - left));
                let it = line.item(*it);
                let left = usize::from(tok.kind == TokKind::Name);
                let line = self.line;
                let map = lines.map.get_or_init(|| crate::span::LineMap::new(src));
                let together = together(self.sort(items[k - 1]), self.sort(d));
                Level::Max(a, _, b) => work.extend([&**b, &**a]),
                Level::Num(_) | Level::Var(_) => {}
                Level::Paren { open, inner, close } => {
                Level::Plus(a, _, _) => work.push(a),
                levels,
                levels,
                lhs, ty, val, body, ..
                line,
                match bodies.peek().is_some_and(|body| body.start <= end) {
                match pat {
                matches!(
                motives,
                None
                of,
                Ok(_) => None,
                Ok(body) => {
                Ok(ends) if ends != end => Some(NotReadBack::EndsEarly {
                open,
                open,
                open,
                open,
                open,
                open,
                open,
                open, inner, close, ..
                open, val, close, ..
                opened: g.sep.and_then(|_| self.plan.opened(column, t, g.close)),
                opener_line_indent: self.line_indent,
                own,
                params,
                pat,
                r,
                r, s, cap, tubes, ..
                r, s, line, body, ..
                return;
                return;
                s,
                scrut,
                self.after_comment = true;
                self.ann.toks[body.kw.ix()].ends_a_head = underscore.or(*own).is_some();
                self.ann.toks[dd.cons.kw.ix()].ends_a_head = true;
                self.ann.toks[first.ix()].blank_before = !together;
                self.ann.toks[rd.fields.kw.ix()].ends_a_head = true;
                self.base = margin;
                self.binders(&dd.params);
                self.binders(&rd.params);
                self.binders(binders);
                self.binders(params);
                self.blank_line(indent);
                self.broken[run] = Some(Broken { margin, line });
                self.chained |= shape == Shape::Chain;
                self.cof(cof);
                self.cof(cof);
                self.comments_on_lines(&trivia, indent);
                self.comments_on_lines(&trivia, indent);
                self.comments_on_lines(&trivia, item_indent);
                self.cst.expr_toks(tb.body).1,
                self.decl_block(&body.items);
                self.decl_indent
                self.decl_indent + CONT_INDENT
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*cap);
                self.expr(*cod);
                self.expr(*cod);
                self.expr(*dom);
                self.expr(*inner);
                self.expr(*lhs);
                self.expr(*of);
                self.expr(*ty);
                self.expr(*ty);
                self.expr(*val);
                self.expr(dd.ty);
                self.expr(o.value);
                self.expr(rd.ty);
                self.exprs(&[*r, *s, *cap]);
                self.exprs(&[*r, *s]);
                self.exprs(&[*r, *s]);
                self.fresh_line(indent);
                self.fresh_line(indent);
                self.fresh_line(indent);
                self.fresh_line(indent);
                self.fresh_line(indent);
                self.fresh_line(item_indent);
                self.group(*open, *close, None, false);
                self.group(*open, *close, None, false);
                self.group(*open, *close, None, false);
                self.group(*open, *close, None, false);
                self.group(*open, *close, None, true);
                self.group(*open, *close, None, true);
                self.group(cases.open, cases.close, Some(Sep::Bar), true);
                self.group(s.open, s.close, Some(Sep::Bar), true);
                self.inline_comments(&trivia);
                self.inline_comments(self.toks.trailing(t));
                self.item(first, last, is_last);
                self.item(first, last, k + 1 == items.len());
                self.let_head(lhs, ty, *val);
                self.level(&bound.least);
                self.level_params(dd.levels.as_ref());
                self.level_params(levels.as_ref());
                self.level_params(levels.as_ref());
                self.level_params(rd.levels.as_ref());
                self.line(line);
                self.line(line);
                self.lines.grown.borrow_mut().insert(block);
                self.must_break = text.contains('\n');
                self.must_break = true;
                self.out.push(' ');
                self.pending.extend_from_slice(self.toks.trailing(t));
                self.pending.push(tr);
                self.record_fields(*open, fields, *close);
                self.space();
                self.tubes(tubes);
                self.tubes(tubes);
                self.tuple(*open, elems, *close)
                self.use_tree(line, it);
                self.use_tree(u, &u.tree)
                self.using_list(&o.using);
                self.write("| ");
                self.write_comment(sp, text);
                self.write_comment(sp, text.trim_end());
                Shape::Bound => margin == self.line_indent,
                Shape::Chain => first == t && !self.chained,
                Shape::Head | Shape::Opened | Shape::Spine => false,
                Shape::Row | Shape::Body => first == t,
                Some(Sep::Bar) => indent + STEP,
                tok.kind,
                TokKind::Eof => {
                TokKind::Rw(Rw::Bar) | TokKind::Semi | TokKind::Comma
                TokKind::VClose => {
                TokKind::VOpen => {
                TokKind::VSep => self.item_next = true,
                TokKind::VSep if self.around.last().is_some_and(|a| a.stays) => {
                Trivium::Blank(_) => true,
                Trivium::Blank(_) => {}
                Trivium::Blank(_) if seen_comment => self.blank_line(indent),
                Trivium::Comment(sp) => self.source_col(sp.start) > next_col,
                Trivium::Comment(sp) => {
                true => self.base.min(self.line_indent),
                true => self.decl_indent,
                true => SyntaxError::from(r),
                tubes,
                ty,
                underscore,
                while bodies.next_if(|body| body.end <= end).is_some() {}
                width: Some(width),
                || (has_comment && self.prev.is_some() && self.line_breaking_comment(&trivia));
                || self.must_break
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
                } else if !self.line_empty {
                } else if self.wants_space_before(t) {
                }),
                }),
                };
            !must && broken.line == self.line && self.plan.goes_on(self.room(0), broken.margin, t);
            && (g.shaped() || !ann.last_item)
            && (self.around.last())
            && brought == uses::brought_and_comments(src, &old, &cst)
            && let Some(broken) = &mut self.broken[run]
            && let Some(first @ ('-' | '!')) = new.chars().next()
            && let Some(g) = self.groups.last()
            && let Some(sep @ (Sep::Semi | Sep::Comma)) = g.ann.sep
            && r.opens_block()
            && self
            && self.out.ends_with(['(', '{', '⦃'])
            && self.prev.is_some_and(|p| {
            &Cst::default(),
            &toks,
            (before.trailing.1, sign.leading.0) = (sign.trailing.1, sign.trailing.1);
            (self.after_comment, self.prev) = (false, Some(t));
            (self.plugins.of_module(&import.module)).expect("asked before anything is printed");
            (Some(first), Some(last)) => (last.span.end - first.span.start) as usize,
            ) && self.is_separator_here(tok.kind)
            );
            );
            .and_then(|g| g.ann.sep)
            .and_then(|p| p.0.checked_sub(u32::from(kind(p) == TokKind::LParen)))
            .any(|tr| matches!(tr, Trivium::Comment(sp) if sp.text(self.src).starts_with("--")))
            .collect();
            .count();
            .expect("the lexer read the opener off this list")
            .expect("the lexer read the opener off this list");
            .find(|s| plugins.of_module(&s.module).is_none())
            .format(&at, &mut cx)
            .is_some_and(|s| s.kind() == kind)
            .iter()
            .iter()
            .iter()
            .iter()
            .last()
            .map(TokIx);
            .map(|line| {
            .map_err(|r| match r.at.holds_in(self.src) {
            .map_or(0, |k| k + 1);
            .opener())
            .position(|s| s.opens(open.text(self.src)))
            .rposition(|tr| matches!(tr, Trivium::Comment(_)))
            .take_while(|tr| match tr {
            // (Breaking a head does not move its block: a `where` that ends a head at the end of a continuation line counts as
            // (on a line that an operator leads, the body of a λ counts from the operator, so that a chain of continuations drifts by one step for each; but not out of a bracket)
            // (the `module` line may be the text's first)
            // (there is none: no copy is made of what may be a thousand times the text)
            // A `do` block's column matters only if a later line begins while it is open, so one that its bracket ends is not noted: [`crate::layout`],
            // a layout-block item (declaration, constructor, field, statement)
            // an item of a multi-line separated group: its own line
            // comments around a `|` belong to the item after it; a comment after `;`/`,` stays
            // inside a line, or at the head of a continuation line; on one line only `|` is
            // on the previous item's line when it can and nothing is waiting to precede it —
            // otherwise everything leads the next item, in source order
            // rule (5).
            // standing on the head's first line. One on a line of its own counts as that line.)
            // written between items (`;` and `,` went at the end of the previous item)
            _ => 0,
            _ => DeclSort::Other,
            _ => self.write(tok.span.text(self.src)),
            after_comment: false,
            ann,
            around: Vec::new(),
            at,
            base: at.indent + if alone { 0 } else { STEP },
            begun: 0,
            blank_lines: 0,
            blocks: Vec::new(),
            bodies: Vec::new(),
            body,
            braced.push(open > 0);
            broken.line = self.line;
            broken: vec![None; plan.runs()],
            brought,
            chained: false,
            closed_astray: None,
            closed_do: None,
            column: at.column,
            d = *inner;
            d = *inner;
            debug_assert!(
            Decl::Bundle { names, last, .. } => {
            Decl::Data(dd) => {
            Decl::Def { .. } => DeclSort::Def,
            Decl::Def { lhs, body, wh, .. } => {
            Decl::Fixity(_) => DeclSort::Fixity,
            Decl::Fixity(_) | Decl::Unfolding { .. } => {}
            Decl::Marked { .. } => unreachable!("followed at the head"),
            Decl::Mod { .. } => {}
            Decl::Module {
            Decl::Mutual(b) => self.decl_block(&b.items),
            Decl::Open(o) => {
            Decl::Record(rd) => {
            Decl::Ruleset { list, .. } => self.expr(*list),
            Decl::Sig { .. } => DeclSort::Sig,
            Decl::Sig { levels, ty, .. } => {
            Decl::Unfolding { .. } => DeclSort::Line,
            Decl::Use(_) | Decl::Mod { .. } | Decl::Open(_) => DeclSort::Import,
            Decl::Use(u) => {
            decl_col: 0,
            decl_indent: at.indent,
            end: r.at.end,
            ends_a_body: !file && at.column < at.indent,
            export: &import.export,
            Expr::Arrow { dom, cod, .. } => {
            Expr::Do(block) => {
            Expr::Lam { binders, body, .. } => {
            Expr::Let {
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(items) => {
            Expr::Unfold { body, .. } => self.expr(*body),
            false => next_col.max(self.decl_col),
            false => self.opener_line_indent + ITEM_INDENT,
            false => {
            file: None,
            first_in_block: false,
            for (k, it) in items.iter().enumerate() {
            for _ in 0..self.line_indent {
            for bound in &l.bounds {
            format_term_in(src, at, syntax, plugins, place, stack, &lines)
            fresh: alone.then_some((TokIx(0), at.indent)),
            from,
            g.items_seen += 1;
            groups: Vec::new(),
            guests,
            here: toks.toks.first().map_or(Span::at(0), |t| t.span),
            if !matches!(tok.kind, TokKind::VOpen | TokKind::VSep | TokKind::VClose)
            if !self.fits(self.line_indent) {
            if ann.blank_before && !self.first_in_block {
            if braced[first.ix() - u.open.ix()] {
            if filled && !self.plan.must_begin_a_line(t) && self.plan.fits_from(self.room(1), t) {
            if has_comment {
            if inline_ok {
            if k > 0 && self.cst.first_of_a_decl(d) > self.cst.first_of_a_decl(items[0]) {
            if must || joint.is_some() || (is_where && !ann.ends_a_head) {
            if self.must_break {
            if self.plan.is_broken(run, self.room(0), margin) {
            if self.refused.is_some() {
            if sep == Some(Sep::Bar) {
            if shape == Shape::Opened && leads {
            if text.starts_with("--") {
            it if it.is_the_module_line() || self.cst.is_scanned(d) => DeclSort::Import,
            Item::Coe {
            Item::CofBrack { open, cof, close } => {
            Item::CofParen { open, cof, close } => {
            Item::Com {
            Item::Elim {
            Item::Hcom {
            Item::HoleFilled { open, inner, close } => {
            Item::InstancePun { open, close, .. } => self.group(*open, *close, None, false),
            Item::Levels {
            Item::Name(_)
            Item::NamedArg {
            Item::Paren { open, inner, close }
            Item::Proj(t) => self.ann.toks[t.ix()].glued = true,
            Item::RecordLit {
            Item::RecordUpdate {
            Item::SigmaBinder { binder, .. } => self.typed_binder(binder),
            Item::Sys(s) => {
            Item::Tail(e) => self.expr(*e),
            Item::Tuple { open, elems, close } | Item::List { open, elems, close } => {
            Item::Type { level, .. } => self.level(level),
            item_next: false,
            kw_line_indent: 0,
            laid_out_file(&new.text, &toks, &cst, stack, plugins, brought, Some(width)).ok()
            LamBinder::Annotated {
            LamBinder::Implicit { open, close, .. } => self.group(*open, *close, None, false),
            LamBinder::Name(_) | LamBinder::Underscore(_) => {}
            LamBinder::Record {
            LamBinder::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            LamBinder::Typed(t) => self.typed_binder(t),
            let (first, last) = level_toks(l);
            let (first, last) = self.cst.expr_toks(e);
            let (indent, sep) = (g.item_indent(), g.ann.sep);
            let (item_indent, opener_indent) = (g.item_indent(), g.opener_line_indent);
            let after_a_comma = self.toks.kind(TokIx(last.0 + 1)) == TokKind::Comma && closes(2);
            let bare = |(first, _): (TokIx, usize)| !self.toks.kind(first).opens_bracket();
            let base = match lambda && self.fresh.is_some_and(bare) {
            let closes = |ahead: u32| self.toks.kind(TokIx(last.0 + ahead)) == TokKind::RBrace;
            let filled = g.opened == Some(Opens::Filled) && g.items_seen > 0;
            let g = self.groups.last().expect("closing an open group");
            let g = self.groups.last_mut().expect("inside a group");
            let indent = *self.blocks.last().expect("inside a block");
            let indent = if self.source_col(sp.start) > self.decl_col {
            let inline_ok = tok.kind != TokKind::Rw(Rw::Bar)
            let is_last = closes(1) || after_a_comma;
            let is_where = tok.kind == TokKind::Rw(Rw::Where);
            let joint = self.broken_at(t, must);
            let lambda = shape == Shape::Head && self.toks.kind(t) == TokKind::Rw(Rw::Lambda);
            let last = k + 1 == fields.len() && rest.is_none();
            let leads = begins_its_line || self.fresh.is_some_and(|(first, _)| first == t);
            let level = self.fresh.filter(|&(first, margin)| match shape {
            let lines = Lines {
            let margin = level.map_or(further(base), |(_, margin)| margin);
            let must = self.plan.must_begin_a_line(t)
            let sep_before = if ann.item_start {
            let shape = self.plan.shape(run);
            let t = TokIx(i as u32);
            let text = sp.text(self.src);
            let tok = *self.toks.get(t);
            let trivia = self.hanging_comments(&trivia, tok.col, indent);
            let Trivium::Comment(sp) = *tr else { continue };
            let Trivium::Comment(sp) = tr else { continue };
            LetLhs::Name(_) | LetLhs::Instance(_) => {}
            LetLhs::Record {
            LetLhs::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            line: 0,
            line_empty: file,
            line_indent: at.indent,
            lines,
            lines.width.unwrap_or(WIDTH)
            lines: self.lines,
            match *tr {
            match b {
            match c {
            match crate::plugin::extent(&again, Span::new(0, from), k, &self.toks.syntax, guests) {
            match l {
            match tok.kind {
            module: &import.module,
            must_break: false,
            None => self.column += s.chars().count(),
            open += i32::from(toks.kind(t) == TokKind::LBrace);
            open -= i32::from(toks.kind(t) == TokKind::RBrace);
            open, items, close, ..
            operators: Vec::new(),
            out: String::with_capacity(covered + covered / 8),
            pending: Vec::new(),
            place,
            place: Place {
            plan,
            plugin: crate::session::as_it_calls_itself(&plugin.describe()),
            plugin: crate::session::as_it_calls_itself(&plugin.describe()),
            plugins,
            plugins: self.plugins,
            prev: None,
            refused: None,
            return Err(crate::plugin::no_plugin_for(s).into());
            return Err(e);
            return Err(Refusal::no_place(at));
            return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
            return false;
            return Ok(new);
            return Ok(self.out);
            return printer.finished();
            return self.after_comment;
            return self.of_syntax(t);
            return trivia;
            return;
            return;
            return;
            return;
            return;
            rooted_tree: false,
            saying: crate::token::said_of_a_use(r.message.to_string()),
            self.ann.toks[open.ix()].glued = true;
            self.ann.toks[t.ix()].glued = behind_a_dot(t);
            self.base = g.base;
            self.base = indent + STEP;
            self.base = match sep {
            self.begun += 1;
            self.blank_lines += 1;
            self.blank_lines = 0;
            self.blank_lines = 0;
            self.cof(&tb.cof);
            self.column += 1;
            self.column = self.line_indent;
            self.comments_on_lines(std::slice::from_ref(tr), indent);
            self.comments_on_lines(trivia, indent);
            self.decl(d);
            self.decl_col = tok.col;
            self.decl_indent = indent;
            self.expr(*t);
            self.expr(e);
            self.expr(e);
            self.expr(f.val);
            self.expr(tb.body);
            self.first_in_block = false;
            self.fresh_line(indent);
            self.fresh_line(opener_indent);
            self.group(*open, *close, Some(Sep::Comma), false);
            self.group(g.open, g.close, Some(Sep::Comma), false);
            self.group(l.open, l.close, None, false);
            self.group(u.open, u.close, Some(Sep::Comma), false);
            self.groups.pop();
            self.groups.push(OpenGroup {
            self.here = tok.span;
            self.inline_comments(self.toks.trailing(t));
            self.item(
            self.item(f.name, self.cst.expr_toks(f.val).1, last);
            self.item(first, last, k + 1 == elems.len());
            self.item(first, last, k + 1 == levels.len());
            self.item(rest, rest, true);
            self.item_next = false;
            self.kw_line_indent = match ann.ends_a_head && !begins_its_line {
            self.level(l);
            self.line_empty = false;
            self.line_indent = indent;
            self.lines,
            self.newline(indent);
            self.newline(indent);
            self.newline(indent);
            self.out
            self.out.push(' ');
            self.out.push('\n');
            self.pending.extend_from_slice(self.toks.leading(t));
            self.plugins,
            self.refused = Some(indented_too_far(self.here, indent));
            self.src,
            self.src,
            self.stack,
            self.stays = r == Rw::Do && self.plan.fits_from(column, t);
            self.syntax,
            self.syntax,
            self.toks.span(t),
            self.toks.span(TokIx(t.0 + 1)),
            self.toks.span(TokIx(t.0 - 1)),
            self.too_deep = Some(first);
            self.write(";");
            self.write("package.");
            self.write(if sep == Sep::Semi { ";" } else { "," });
            Sep::Bar => TokKind::Rw(Rw::Bar),
            Sep::Comma => TokKind::Comma,
            Sep::Semi => TokKind::Semi,
            Shape::Chain => (further(margin), Some((TokIx(t.0 + 1), further(margin)))),
            Shape::Head | Shape::Body | Shape::Bound | Shape::Opened => (margin, Some((t, margin))),
            Shape::Spine | Shape::Row => (margin, None),
            Some((_, last)) => (self.line, self.column) = (self.line + 1, last.chars().count()),
            Some(NotReadBack::BeginsATokenWithTheBrace {
            Some(NotReadBack::HoldsAForbiddenCharacter {
            src,
            src, &toks, &cst, walk, plugins, stack, place, text, lines,
            src: self.src,
            src: self.src,
            stack,
            stack,
            stack: self.stack,
            start: r.at.start,
            start_column: at.column,
            stays: false,
            syntax: &self.toks.syntax,
            syntax: crate::token::imported(import),
            syntax: crate::token::imported(import),
            term_indent: (!file).then_some(at.indent),
            TokKind::Name | TokKind::Rw(Rw::Arrow | Rw::Times)
            TokKind::SyntaxBody => match self.syntax_body(t) {
            TokKind::VSep | TokKind::VClose | TokKind::Eof
            toks,
            toks.toks[k + 1].kind,
            toks.toks[k].kind,
            toks: vec![TokAnn::default(); toks.len()],
            true => crate::token::lex_stretch_for_spans(src, at, syntax, guests)?,
            true => next_col,
            true => self.opener_line_indent,
            unreachable!("a sign stands between two tokens")
            until,
            uses::with_no_brackets(text, &toks, &cst, None).text,
            usize::MAX / 2
            while behind_a_dot(first) {
            whole: open.join(close),
            why,
            written: self.src,
            written_at: vec![0; toks.len()],
            {
            | Item::Action {
            | Item::F(_) => {}
            | Item::Hole(_)
            | Item::I(_)
            | Item::Numeral(_)
            | Item::QName(_)
            | Item::RecTy {
            | Item::Syntax { .. }
            | Item::Text(_)
            | Item::Times(_)
            | Item::Underscore(_)
            |a| a.use_tree(&line, &line.tree),
            || (self.prev.is_none() && self.rooted_tree)
            || ends_a_bare_list(self.toks, t.ix())
            || matches!(
            || toks.leading(TokIx(k as u32 + 1)).iter().any(comment)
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
            }
            }
            }
            }
            } => self.levels((*open, *close), levels),
            } => self.record_fields(*open, fields, *close),
            } => self.record_fields(*open, fields, *close),
            } => self.record_fields(*open, fields, *close),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            })
            })
            })
            })
            })
            });
            });
            })?;
            },
            },
            };
            };
            };
            };
            };
            };
        !self.line_empty
        ",".into()
        && !after_comment)
        && (rest.is_empty() || rest.starts_with('.'))
        && cur.kind == TokKind::RBrace
        && cur_text.starts_with(antt_text::show::open_brace_needs_a_space_before))
        && matches!(
        && matches!(tok.kind, TokKind::Name | TokKind::QName)
        && prev_ann.group.is_some_and(|g| g.close == t);
        &mut self,
        &trivia[hanging..]
        (!goes_on).then_some((self.plan.shape(run), broken.margin))
        (import
        (self.base, self.fresh) = match shape {
        (self.line, self.column, self.fresh) = (self.line + 1, 0, None);
        (sign.leading.1, sign.trailing, operand.leading) = (end, (end, end), (end, end));
        )
        )
        )
        ))
        );
        )?)
        )?)
        )?;
        ..Lines::default()
        ..Lines::default()
        ..Lines::default()
        ..Lines::default()
        .into()
        // (a plug-in may have put the words of a refusal into what it answered)
        // (a quoted text has one spelling)
        // (a term that begins its line stands there as the body of a clause stands under its `=`)
        // (a term's first token: only a comment can stand before it on its line)
        // (an opener has one spelling: one space after its word, `quote {`)
        // (behind the name `b'` and one space the bare name `'` would close a byte literal)
        // (by token: whether it stands in braces)
        // (Every other token is written as it stands. A numeral is one of them: its base, its `_`s, its leading zeros and the case of its hexadecimal digits are its writer's.)
        // (in a block that stays, the comments behind a `;` go before it: they belong to the statement that it ends)
        // (it may stand at a `∷`: [`lists`])
        // (marks are followed by a loop)
        // (on a `use` line, the name of a syntax that stands behind a word, which has one spelling too: `quote {◌}`)
        // (Statements behind a `;` begin at any column. In one block a comment hangs only if it is deeper than both items: at their indentation it would lead the next.)
        // (the caller began a term's first line, so `write` never asks about its indentation)
        // (the caller has placed a term's first character)
        // (the lexer leaves `package.` out of the path's token right behind `use`)
        // (the line's indentation, if the token begins the line)
        // (the trivia stand in the order of the text, so the ranges of neighbors touch)
        // (what the tokens cover, which for a term is not the text)
        // (where pieces fill the lines, one that follows a piece of several lines begins its own)
        // `where` introduces what follows
        // a `;` between two statements, of a block that does not stay on its line, is dropped: each
        // blank lines among them neither stop the run nor survive it (they are inside the previous
        // declaration, where user blank lines are dropped); trailing ones front the next item
        // group was opened since.)
        // its plug-in gives it, and the closer right after it
        // no trailing whitespace, in block comments either, but in a body of imported syntax, which is its plug-in's
        // nothing hangs before the first item of a file or block: a comment right after
        // separators of separated groups are regenerated, not copied; their comments move on
        // statement gets a line of its own, which parts them as the `;` did. (It is the block's if no
        // the body of imported syntax is not antt's to lay out: it goes right after the opener as
        // the end of a field, component or list element: its `;`/`,` goes here, before any
        // trailing comment — always in the multi-line shape, between items on one line
        // what comes back must read as one body again, or the file would be another file
        _ => {
        again += &import.close;
        ann: &'a Ann,
        ann: Ann {
        antt_text::quoted::write(&spelled).into()
        at: Place,
        base
        base + STEP
        before[line_start..].chars().count() as u32
        brought: [&own, brought].concat(),
        brought: brought.to_vec(),
        column: 0,
        columns: indent,
        crate::matter::parse::Finding::PlugInFormatsABodyThatIsNotReadBack {
        crate::matter::parse::Finding::PlugInRefusesToFormatAtNoPlace {
        crate::token::syntax_name_spelled(text).into()
        cst,
        cur.kind,
        Err(not_read_back(at.whole, import, &**plugin, wrong))
        false => in_its_one_spelling(src, toks, t),
        for &e in es {
        for &tr in trivia {
        for (k, &d) in items.iter().enumerate() {
        for (k, &e) in elems.iter().enumerate() {
        for (k, f) in fields.iter().enumerate() {
        for (k, l) in levels.iter().enumerate() {
        for (k, tb) in t.tubes.iter().enumerate() {
        for (mut first, last) in names.chain(u.groups.iter().map(|g| (g.field, g.close))) {
        for b in bs {
        for g in &u.groups {
        for i in 0..self.toks.len() {
        for t in (u.open.0..=u.close.0).map(TokIx) {
        for tr in &trivia[..hanging] {
        for tr in trivia {
        format!("«'»{rest}").into()
        format_term_in(
        from_the_stretch: true,
        if !at.holds_in(src) {
        if !bare {
        if !before.kind.is_virtual() && !between.contains('\n') {
        if !self.line_empty && !self.out.is_empty() && !self.out.ends_with(' ') {
        if !self.line_empty {
        if !self.out.is_empty() {
        if !Span::at(from.min(u32::MAX as usize)).holds_in(self.src) {
        if (behind_use && crate::token::behind_package(self.src, tok.span))
        if (self.out.split('\n')).all(|line| line.len() == line.trim_end().len()) {
        if ann.item_end
        if indent > MAX_INDENT && self.refused.is_none() {
        if let Some((_, t)) = ty {
        if let Some(e) = self.refused.take() {
        if let Some(g) = ann.group {
        if let Some(l) = l {
        if let Some(rest) = rest {
        if let Some(run) = self.plan.joint(t)
        if let Some(s) = syntax
        if let TokKind::Rw(r) = tok.kind
        if let UseTree::Group {
        if line.from.is_some() || self.gives_out(tree.span_tokens().0) {
        if lines.grown.borrow().len() == noted || printer.refused.is_some() {
        if matches!(tok.kind, TokKind::SyntaxBody | TokKind::SyntaxClose) {
        if new_line_instead
        if self.blank_lines == 0 && !self.out.is_empty() {
        if self.gives_out(self.cst.expr_toks(e).0) {
        if self.gives_out(self.cst.first_of_a_decl(d)) {
        if self.item_next {
        if self.line_empty && !self.out.is_empty() {
        if self.line_empty {
        if self.line_empty {
        if self.line_empty {
        if self.prev.is_none() || self.first_in_block {
        if self.too_deep.is_none() && self.stack.exhausted() {
        if tok.kind == TokKind::Semi && !new_line_instead && !self.is_separator_here(tok.kind) {
        indent <= MAX_INDENT
        indent: 0,
        kind: SyntaxErrorKind::ResourceLimit,
        laid_out(Some(&map))
        laid_out_as_ordered((&it.text, &toks, &cst), stack, plugins, brought, width).ok()
        let (cst, e) = crate::parse::parse_term(src, &toks, 0, stack)?;
        let (cst, mut d) = (self.cst, d);
        let (mut bodies, mut at) = (self.bodies.iter().peekable(), 0);
        let (mut open, mut braced) = (0, Vec::new());
        let (open, body, close) = (
        let (toks, cst) = crate::parse_file_with(&it.text, stack, plugins).ok()?;
        let [before, sign, operand] = &mut moved.toks[k - 1..=k + 1] else {
        let a_list = self.toks.kind(open) != TokKind::LParen;
        let alone = !file && at.column == at.indent;
        let ann = annotate(
        let ann = annotate(&toks, stack, |a| a.decl(DeclId(0)), &cst)?;
        let ann = self.ann.toks[t.ix()];
        let ann = self.ann.toks[t.ix()];
        let at = Bracket {
        let bare = u.open == u.kw;
        let before = &self.src[..off as usize];
        let before = (self.prev)
        let begins_its_line = self.line_empty;
        let behind_a_dot = |t: TokIx| toks.kind(TokIx(t.0 - 1)) == TokKind::Dot;
        let behind_use = before.is_some_and(|p| matches!(kind(p), TokKind::Rw(Rw::Use | Rw::From)));
        let between = &src[before.span.end as usize..sign.span.start as usize];
        let broken = self.broken[run]?;
        let brought = uses::brought_and_comments(&new.text, &it.0, &it.1);
        let brought = uses::brought_and_comments(text, &toks, &cst);
        let closes_shaped = tok.kind.closes_bracket()
        let column = self.room(0);
        let covered = match (toks.toks.first(), toks.toks.last()) {
        let cst = crate::parse::parse_import_line(src, &toks, stack)?;
        let cst = crate::parse::parse_import_line(text, &toks, stack)?;
        let cst = self.cst;
        let end = again.len();
        let end = operand.leading.1;
        let file = text == Text::File;
        let from = opener.len();
        let goes_on =
        let guests = crate::token::Guests::new(plugins, stack);
        let guests = crate::token::Guests::new(self.plugins, self.stack);
        let guests = crate::token::Guests::new(self.plugins, self.stack);
        let hanging = trivia[..run]
        let has_comment = trivia.iter().any(|x| matches!(x, Trivium::Comment(_)));
        let import = &self.toks.syntax[k];
        let import = (toks.syntax.iter()).find(|s| s.opens(text));
        let k = (self.toks.syntax.iter())
        let kind = |p: TokIx| self.toks.get(p).kind;
        let line = crate::parse::parse_use_tree(src, &toks, stack)?;
        let line_start = before.rfind('\n').map_or(0, |k| k + 1);
        let map = crate::span::LineMap::new(src);
        let measured = run();
        let mut again = format!("{opener}{new}");
        let mut cx = FmtScope {
        let mut printer = Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines);
        let mut printer = Printer::new(src, toks, &ann, plugins, stack, at, text, lines);
        let mut seen_comment = false;
        let mut trivia = std::mem::take(&mut self.pending);
        let mut work = vec![c];
        let mut work = vec![l];
        let names = u.items.iter().map(|it| (it.name, it.local()));
        let new = plugin
        let new_line_instead = tok.kind == TokKind::Semi
        let next_col = match self.decl_indent > next_indent {
        let noted = lines.grown.borrow().len();
        let opener = import.opener();
        let plan = plan::plan(src, toks, ann, text, width, lines);
        let plugin =
        let rest = self.toks.rest_before(close);
        let run = self.plan.joint(t)?;
        let run = trivia
        let Some(p) = self.prev else {
        let Some(wrong) = wrong else {
        let spelled = antt_text::quoted::read(text).expect("the lexer read it");
        let text = Text::Term;
        let text = Text::UseTree;
        let text = Text::UseTree;
        let tok = *self.toks.get(t);
        let tok = *self.toks.get(t);
        let token = std::mem::replace(&mut self.here, at);
        let toks = crate::layout::layout_term(src, toks)?;
        let toks = crate::token::lex_import_line(src, at, map)?;
        let toks = crate::token::lex_import_line(text, Span::new(0, text.len()), None)?;
        let toks = crate::token::lex_use_tree(src, at, map)?;
        let toks = match lines.from_the_stretch {
        let toks = self.toks;
        let trimmed = self.out.trim_end_matches(' ').len();
        let trimmed: Vec<&str> = (self.out.lines())
        let walk = |a: &mut Annotator<'_>| a.expr(e);
        let width = if lines.measuring.get() {
        let wrong = if &*import.open == "{"
        lines.measuring.set(false);
        lines.measuring.set(true);
        lines: &'a Lines,
        match b {
        match cst.decl(d) {
        match cst.expr(e) {
        match it {
        match lhs {
        match s.rsplit_once('\n') {
        match self {
        match self.cst.decl(d) {
        match self.deep && self.ann.sep != Some(Sep::Bar) {
        match tok.kind {
        matches!(
        matches!(cur.kind, TokKind::Comma | TokKind::Semi | TokKind::Dot) || cur_ann.glued;
        measured?;
        message: Message::of(finding),
        most: MAX_INDENT,
        new.keeps_the_rest((src, &old), &it.0)
        next_col: u32,
        next_indent: usize,
        None => Ok((printer.out, printer.written_at)),
        None => Ok(a.ann),
        None => Some(new.text),
        Ok((
        Ok(crate::token::antt_end(
        Ok(laid_out) if !from_the_stretch.refused.get() => Ok(laid_out),
        Ok(printer.printed()?)
        Ok(Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines).printed()?)
        Ok(settled(
        Ok(trimmed.join("\n"))
        Ok,
        plugins: &'a Plugins,
        prev.kind,
        Printer {
        printer.rooted_tree = crate::token::rooted_in(src, at, toks.span(line.kw));
        printer.run();
        return Err(crate::plugin::no_plugin_for(s));
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(at));
        return false;
        return None;
        return Ok(None);
        self.after_comment = false;
        self.after_comment = false;
        self.after_comment = false;
        self.ann.toks[close.ix()].spaced_closer = spaced;
        self.ann.toks[first.ix()].item_start = true;
        self.ann.toks[last.ix()].item_end = true;
        self.ann.toks[last.ix()].last_item = is_last;
        self.ann.toks[open.ix()].group = Some(GroupAnn { close, sep, spaced });
        self.begin_runs(t, begins_its_line);
        self.chained = false;
        self.closed_do = None;
        self.ends_a_body = false;
        self.expr(l.body);
        self.expr(t.ty);
        self.expr(val);
        self.finished()
        self.fits(self.line_indent);
        self.group(l.open, l.close, None, false);
        self.group(open, close, Some(Sep::Comma), a_list);
        self.group(open, close, Some(Sep::Comma), false);
        self.group(open, close, Some(Sep::Semi), true);
        self.group(t.open, t.close, None, false);
        self.group(t.open, t.close, Some(Sep::Bar), true);
        self.groups
        self.here = token;
        self.inline_comments(self.toks.trailing(t));
        self.item_next |= new_line_instead;
        self.line_empty = true;
        self.line_indent = indent;
        self.line_indent = indent;
        self.lines.width.unwrap_or(WIDTH)
        self.must_break = false;
        self.opened.is_some()
        self.out.push_str(s);
        self.out.truncate(trimmed);
        self.place
        self.plan.room(self.line_indent, self.column + more)
        self.prev = Some(t);
        self.prev = Some(t);
        self.run();
        self.too_deep.is_some()
        self.write("");
        self.write(&spelled(self.src, self.toks, self.ann, t));
        self.write(text);
        self.written(t);
        self.written(t);
        self.written_at[t.ix()] = self.out.len() as u32;
        Some((brought, width)) => {
        Some(refused) => Err(refused),
        Some(t) => Err(SyntaxError::too_deep(toks.span(t), stack.bytes())),
        space_between(self.src, self.toks, self.ann, p, t, self.after_comment)
        span,
        src: &'a str,
        stack,
        stack: antt_terms::StackBudget,
        t.kind == TokKind::SyntaxBody && !lines.bodies.borrow().contains_key(&t.span.start)
        text.into()
        text: Text,
        TokKind::LParen | TokKind::LBrace | TokKind::LInstance
        TokKind::RParen | TokKind::RBrace | TokKind::RInstance
        toks,
        toks.trailing(TokIx(k as u32)).iter().any(ends_a_line)
        toks: &'a Tokens,
        too_deep: None,
        trivia
        trivia.extend_from_slice(self.toks.leading(t));
        trivia: &'t [Trivium],
        true => toks.span(t).text(src).into(),
        while let Decl::Marked { inner, .. } = cst.decl(d) {
        while let Decl::Marked { inner, .. } = self.cst.decl(d) {
        while let Some(c) = work.pop() {
        while let Some(l) = work.pop() {
        while let Some(run) = self.plan.begins(self.begun, t) {
        width,
        width: Some(width),
        width: Some(width),
        width: Some(width),
        {
        {
        {
        {
        {
        {
        {
        {
        {
        || (cur.kind == TokKind::RBrace && prev_text.ends_with('!'));
        || (cur_ann.as_it_stands && cur_text.starts_with(char::is_whitespace))
        || (p == DeclSort::Def && c == DeclSort::Def)
        || (p == DeclSort::Import && c == DeclSort::Import)
        || (p == DeclSort::Line && c == DeclSort::Def)
        || (p == DeclSort::Sig && c == DeclSort::Def)
        || (p == DeclSort::Sig && c == DeclSort::Line)
        || empty_group;
        || laid_out_as_ordered((src, toks, cst), stack, plugins, brought, width),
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
        } = tree
        } else if ann.item_start && self.groups.last().is_some_and(|g| g.shaped()) {
        } else if closes_shaped {
        } else if let Some(c) = new.chars().find(|&c| antt_text::lexer::is_forbidden(c)) {
        } else if tok.kind.closes_bracket() && self.groups.last().is_some_and(|g| g.ann.close == t)
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        },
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
    #[inline(always)]
    #[inline(never)]
    (src, own): (&str, Option<&str>),
    (src, toks, cst): (&str, &Tokens, &Cst),
    (src, toks, cst): (&str, &Tokens, &Cst),
    )
    ) && !cur_ann.spaced_closer;
    ) && !prev_ann.group.is_some_and(|g| g.spaced)
    ) -> &'t [Trivium] {
    ) -> Printer<'a> {
    // (A name ending `-` may touch its `}`: these are a file's own tokens, so none of them is inside a comment.)
    // (a refusal is told of the text as it was written)
    // (as in `format_term`: a map of `src`'s lines is made only to word a refusal)
    // (text that is written as it stands brings its own white space)
    // ---- output primitives
    // ---- the loop
    // `{` glued to a name beginning `!` or `-` would re-lex as `{!` or `{-`, and a name
    // a refusal, which may name a line.
    // an EMPTY group closes up even when spaced: `record {}`, the zero-field record literal
    // ending `!` glued to `}` as `!}` inside a hole: those keep their space even inside braces.
    // Lines are counted from the term's first: the layout pass asks only which tokens share a line. A map of `src`'s lines takes time in proportion to `src`, so it is made only to word
    /// (the blank-line rule between declarations has already spoken).
    /// 0-based code-point column of a byte offset in the source.
    /// [`crate::plugin::LexScope::antt`], for a plug-in that finds its way through a body again: where the
    /// [`crate::plugin::Plugin::format`] is called before this returns. What comes back may END in a `--`
    /// [`Plan::room`] of the current line, `more` columns further on.
    /// [`Self::write`] of the comment at `at`, where a refusal of the line that it begins is placed.
    /// `do` opened it, so the item that holds it may go on after it
    /// `let lhs (: A)? = e`
    /// `t` begins a line, at `margin`, as a piece of a run of this shape.
    /// `use {a, b as c, f.d, f.{…}}` of an `open`: comma groups, one item per entry.
    /// a `do` block has closed since the last token was written: its statements' indentation (of
    /// A `use` line's tree: each group a comma group, one item per entry. (A `from` line has none.)
    /// A block of declarations: one blank line between items, except that a fixity line, a
    /// a chain of operators has taken that margin
    /// a closer whose group is `spaced`
    /// a line comment (or a block comment spanning lines) was just printed: the next token must
    /// A printer of `toks`, whose output will stand at `at`: a whole file's, or one term's or tree's,
    /// a space after the opener and before the closer (`[ ]`, `{! !}`, `record { f = e }`; an
    /// a term was refused, the outermost or one inside a body
    /// A tuple, or a list.
    /// after it takes a space.
    /// an `unfolding` line
    /// and if it learned this anew each time, the cost would double with each level of bodies in bodies
    /// antt text that begins at `from` ends.
    /// are the next operand's operator, the next binder group and the body of a `let`.
    /// at `place`. It may hold uses of syntax again, for each of which
    /// being laid out on one ([`settled`]); and where a `do` stands whose block was being laid out on the last line of a body and was
    /// blank lines just emitted (to cap at one)
    /// braces, before `,` `;` and a dot, and between the dot and the brace of `use a.b.{c}`.
    /// by where a body begins: how wide its plug-in lays it out where lines have no width; `None` if it takes several lines even there
    /// Called on entry to each recursive function of the walk, with the first token of what it was
    /// clause `zero + n = n` does not even begin with the function's name, so nothing better
    /// comment of the term's: whatever is then written on the same line would be a part of the comment.
    /// comment): print that prefix of `trivia` now — as continuation lines of the previous item
    /// Comments on their own lines between two block items, indented deeper than the item they
    /// could not stay on their line)
    /// Decides of each run that begins with `t` whether it is broken.
    /// definition follows its signature, so consecutive clauses are one function's (an operator
    /// Does this trivia hold a line comment (which must stand on its own line when it does not
    /// EMPTY brace group closes up: `record {}`)
    /// End the current line and leave exactly one blank line.
    /// Everything printed, with no newline at the end.
    /// first token of a layout-block item that wants a blank line before it
    /// first token of an item of the innermost separated group
    /// for each open layout block, what stood around it
    /// for each token, the byte of `out` at which it was written
    /// given: whether the walk has run out of stack, here or earlier.
    /// head's first line ([`TokAnn::ends_a_head`])
    /// how it is opened over several lines, if it is a separated group that does not fit on one
    /// how many columns a line may hold, if not [`WIDTH`]
    /// How many columns a line of the text may hold.
    /// how many groups were open
    /// how many lines have been ended, and the column at which the next character will stand
    /// how many runs of the plan have begun, and those that are broken
    /// if set, no map is made: each term's tokens count their lines from the term's first ([`crate::token::lex_stretch_for_spans`])
    /// if they were also deeper than it, else at its own indentation — and return the rest,
    /// indentation of the current output line, and whether nothing is on it yet
    /// indentation of the output line holding the opener, and that line's [`Printer::base`]
    /// it stays on `do`'s line, where it fits
    /// its items would stand past [`DEEPEST`]
    /// last token of such an item, and whether the item is the group's last
    /// member indentation of each open layout block
    /// no token of antt's: text that is written as it stands, whatever it holds ([`laid_out`])
    /// not ended by its bracket (of several that end together, the outermost: [`Around::astray`]). It is kept for the whole text: a term inside a body is laid out anew each time the body is,
    /// One space between adjacent tokens on a line, except inside parentheses and argument
    /// precede, read as hanging off the item before ("-- …continued" under a clause's trailing
    /// Print comments within the current line: a block comment one space out, a line comment
    /// Print the comments of `trivia` each on its own line at `indent`; a blank-line run the
    /// refused at the token that the printer is at.
    /// several, the outermost's)
    /// signature and the clauses after it, and consecutive `use`, `mod` and `open` lines (in any mix) stay together. Every
    /// so once one is written the rest wait in `pending` to lead the next token on its own line
    /// stands tight against the token before it: the `{` of a `use` line's group, `a.b.{c}`, or a projection, `(g x).f`
    /// Start a fresh line unless the current one is still empty.
    /// start a line
    /// than adjacency is available before scope checking).
    /// that this run adds to [`Lines::grown`]: the next run breaks the line otherwise.) So does the first line of a term that stands on such a line, left of [`Place::indent`].
    /// the `where` that ends the head of a `module`, `data` or `record` declaration
    /// The antt term written at `at`, a range of the one text, formatted ([`format_term`]) to stand
    /// the block item (declaration) being printed: its output indentation and source column
    /// the block item that holds it ([`Printer::decl_indent`], [`Printer::decl_col`])
    /// The body `t` of imported syntax, whose opener was just written, as its plug-in formats it.
    /// The body or the closer `t` of a use of imported syntax.
    /// The braces of `record { … }`: a value's, a type's or a pattern's.
    /// the bytes of `out` that each body of imported syntax takes
    /// the column at which `out` begins (not 0 for a term formatted by itself)
    /// the column of its first character
    /// The current line began behind a `=`, a `:` or their like, or with an operator: the token that follows that, and the margin at which its equals stand, which
    /// the current output line is the last line of a body of imported syntax, so it begins at a column that the plug-in chose. (Not set behind a body
    /// the indentation of the line that its first character stands on (behind a body of several lines: of the line that the body began on)
    /// the indentation of the line that the term starts on; `None` for a file
    /// the indentation that the block of the last layout keyword counts from: that of the line that holds the keyword, or of the
    /// the last `do` block fits on its line
    /// the last real token printed, and whether an inline block comment is the last thing written
    /// the line on which the last of them began
    /// The line so far ends in a tight opener (`(`, `⦃` or a non-record `{`): nothing written right
    /// the margin from which pieces count that are broken off the current line ([`further`])
    /// the next real token starts a layout-block item
    /// the operators that are in scope though the tokens do not declare them
    /// the operators that hold in all of the text: those that it declares for its module, and those that its header brings
    /// The shape of the run that is broken before `t`, and the margin at which `t` then stands. `must`: `t` begins a line in any case.
    /// the source offset of its `do`, if it stays on a line that a plug-in began ([`Printer::ends_a_body`]): its column may be at or left of that of the block around it
    /// the source offset of such a block's `do`, if the block was [`Around::astray`] (of several, the outermost's)
    /// the text is being laid out with no width, to fill `bodies`
    /// the token that the printer is at, where a refusal for the layout itself is placed
    /// trail a token)? Used only when no line break precedes.
    /// trivia carried over to lead the next token (from skipped separators, or comments that
    /// two spaces out. Nothing can follow a line comment, or a block comment that spans lines,
    /// user left *after* a comment survives as one blank line, one before the first does not
    /// What [`Self::run`] has printed, with no newline at the end.
    /// What follows every token written, whoever laid it out.
    /// what is printed is the tree of a `use` line by itself, with no token `use`, and `package.` stands before its first token ([`format_use_tree`])
    /// where its pieces stand
    /// where the bodies begin that came back from their plug-ins on several lines while a separated group or a `do` around them was
    /// Where the body's first character will stand.
    /// where the walk ran out of stack, if it did: it has gone no further down since
    /// Whether a line may be indented by `indent` columns ([`MAX_INDENT`]). If not, the text is
    /// which goes on with a line already begun.
    /// which leads the next item, at `next_indent`.
    /// who formats the bodies of imported syntax
    /// why the text could not be formatted: nothing is printed after it
    /// — the same path they take when the output is formatted again.
    after_comment: bool,
    after_comment: bool,
    ann.operators = lines.brought.to_vec();
    ann: &'a Ann,
    ann: &Ann,
    ann: &Ann,
    ann: &Ann,
    ann: Ann,
    ann: GroupAnn,
    around: Vec<Around>,
    astray: Option<u32>,
    at: Place,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    Bar,
    base: usize,
    base: usize,
    base: usize,
    begun: usize,
    blank_lines: u32,
    blocks: Vec<usize>,
    bodies: std::cell::RefCell<crate::hash::Map<u32, Option<usize>>>,
    bodies: Vec<std::ops::Range<usize>>,
    broken: Vec<Option<Broken>>,
    brought: &[Operator],
    brought: &[Operator],
    brought: &[Operator],
    brought: &[Operator],
    brought: &[Operator],
    brought: Vec<Operator>,
    chained: bool,
    closed_astray: Option<u32>,
    closed_do: Option<usize>,
    column: usize,
    Comma,
    cst: &'a Cst,
    cst: &Cst,
    cst: &Cst,
    cst: &Cst,
    cst: &Cst,
    cst: &Cst,
    decl_col: u32,
    decl_col: u32,
    decl_indent: usize,
    decl_indent: usize,
    deep: bool,
    Def,
    digraph || !(tight_open || tight_close || attach_left)
    ends_a_body: bool,
    first_in_block: bool,
    Fixity,
    fn at_tight_open(&self) -> bool {
    fn begin_runs(&mut self, t: TokIx, begins_its_line: bool) {
    fn begins_a_piece(&mut self, t: TokIx, shape: Shape, margin: usize) {
    fn binders(&mut self, bs: &[Binder]) {
    fn blank_line(&mut self, indent: usize) {
    fn broken_at(&self, t: TokIx, must: bool) -> Option<(Shape, usize)> {
    fn cof(&mut self, c: &Cof) {
    fn comments_on_lines(&mut self, trivia: &[Trivium], indent: usize) {
    fn decl(&mut self, d: DeclId) {
    fn decl_block(&mut self, items: &[DeclId]) {
    fn expr(&mut self, e: ExprId) {
    fn exprs(&mut self, es: &[ExprId]) {
    fn finished(mut self) -> Result<String, SyntaxError> {
    fn fits(&mut self, indent: usize) -> bool {
    fn fresh_line(&mut self, indent: usize) {
    fn gives_out(&mut self, first: TokIx) -> bool {
    fn group(&mut self, open: TokIx, close: TokIx, sep: Option<Sep>, spaced: bool) {
    fn hanging_comments<'t>(
    fn inline_comments(&mut self, trivia: &[Trivium]) {
    fn is_separator_here(&self, kind: TokKind) -> bool {
    fn item(&mut self, first: TokIx, last: TokIx, is_last: bool) {
    fn item_(&mut self, it: &Item) {
    fn item_indent(&self) -> usize {
    fn kind(self) -> TokKind {
    fn lam_binder(&mut self, b: &LamBinder) {
    fn let_head(&mut self, lhs: &LetLhs, ty: &Option<(TokIx, ExprId)>, val: ExprId) {
    fn level(&mut self, l: &Level) {
    fn level_params(&mut self, l: Option<&LevelParams>) {
    fn levels(&mut self, (open, close): (TokIx, TokIx), levels: &[Level]) {
    fn line(&mut self, l: &Line) {
    fn line_breaking_comment(&self, trivia: &[Trivium]) -> bool {
    fn new(
    fn newline(&mut self, indent: usize) {
    fn of_syntax(&mut self, t: TokIx) {
    fn printed(mut self) -> Result<String, SyntaxError> {
    fn real(&mut self, t: TokIx) {
    fn record_fields(&mut self, open: TokIx, fields: &[RecField], close: TokIx) {
    fn room(&self, more: usize) -> Option<usize> {
    fn run(&mut self) {
    fn shaped(&self) -> bool {
    fn sort(&self, mut d: DeclId) -> DeclSort {
    fn source_col(&self, off: u32) -> u32 {
    fn space(&mut self) {
    fn syntax_body(&mut self, t: TokIx) -> Result<String, SyntaxError> {
    fn tubes(&mut self, t: &Tubes) {
    fn tuple(&mut self, open: TokIx, elems: &[ExprId], close: TokIx) {
    fn typed_binder(&mut self, t: &TypedBinder) {
    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
    fn using_list(&mut self, u: &UsingList) {
    fn wants_space_before(&self, t: TokIx) -> bool {
    fn write(&mut self, s: &str) {
    fn write_comment(&mut self, at: Span, text: &str) {
    fn written(&mut self, t: TokIx) {
    for &k in signs {
    format_cst_with(src, &toks, &cst, stack, plugins)
    format_cst_with(src, toks, cst, stack, &Plugins::default())
    format_import_line(&line, Span::new(0, line.len()), place, width, stack).map_err(at_the_tree)
    format_term_among(src, at, syntax, plugins, &[], place, WIDTH, stack)
    format_with(src, stack, &Plugins::default())
    fresh: Option<(TokIx, usize)>,
    from_the_stretch: bool,
    groups: usize,
    groups: Vec<OpenGroup>,
    grown: std::cell::RefCell<std::collections::BTreeSet<u32>>,
    here: Span,
    if !(1..toks.len().saturating_sub(1)).any(|k| may_be_a_sign(k) && parted(k)) {
    if !at.holds_in(src) {
    if !at.holds_in(src) {
    if !lines.measuring.get() && toks.toks.iter().any(unmeasured) {
    if (prev_ann.as_it_stands && prev_text.ends_with(char::is_whitespace))
    if base + STEP > DEEPEST {
    if let Some(s) = (toks.syntax.iter()).find(|s| plugins.of_module(&s.module).is_none()) {
    if tok.kind == TokKind::Text {
    Import,
    import: &SyntaxImport,
    import: &SyntaxImport,
    indent: usize,
    item_next: bool,
    items_seen: u32,
    kw_line_indent: usize,
    laid: Option<(&[Operator], usize)>,
    laid_out().inspect_err(|_| lines.refused.set(true))
    laid_out(None).or_else(|_| laid_out(Some(&crate::span::LineMap::new(src))))
    laid_out(None).or_else(|_| {
    laid_out_file(src, &toks, &cst, stack, plugins, brought, Some(width))
    laid_out_file(src, toks, cst, stack, plugins, &[], None)
    let (lines, plugins) = (Lines::default(), Plugins::default());
    let (new, brought) = read(&old).map_err(|e| at_the_tree(e.into()))?;
    let (old, cst) = crate::parse_file_with(src, stack, plugins)?;
    let (prev_text, cur_text) = (prev.span.text(src), cur.span.text(src));
    let (toks, cst) = bare.as_ref().map_or((toks, cst), |(toks, cst)| (toks, cst));
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    let (toks, cst) = listed.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
    let at = Place {
    let at = Place { column: 0, indent };
    let at_the_tree = |e: Refusal| Refusal { at, ..e };
    let attach_left =
    let bare = brackets::without_the_needless(src, toks, (cst, brought), stack);
    let comment = |x: &Trivium| matches!(x, Trivium::Comment(_));
    let cur = toks.get(t);
    let cur_ann = ann.toks[t.ix()];
    let digraph = (prev.kind == TokKind::LBrace
    let empty_group = prev.kind == TokKind::LBrace
    let ends_a_line = |x: &Trivium| matches!(x, Trivium::Comment(at) if at.text(src).starts_with("--") || at.text(src).contains('\n'));
    let finding = crate::matter::resource_limit::Finding::FormattingWouldIndentTooFar {
    let from_the_stretch = Lines {
    let holds = read(&new).is_ok_and(|it| it.1 == brought);
    let holds = |it: &(Tokens, Cst)| {
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
    let laid_out = || -> Result<String, Refusal> {
    let line = if holds { new } else { old };
    let lines = Lines {
    let lines = Lines {
    let lines = Lines {
    let listed = lists::all_in_brackets((src, toks, cst), Some(brought), stack);
    let may_be_a_sign = |k: usize| {
    let moved = with_signs_at_their_operands(src, toks, &ann, text, lines);
    let mut a = Annotator {
    let mut ann = annotate(toks, stack, walk, cst)?;
    let mut moved = toks.clone();
    let mut printer = Printer::new(src, toks, ann, &plugins, stack, at, Text::File, &lines);
    let mut signs = plan.signs().iter().filter(|&&k| parted(k)).peekable();
    let new = uses::with_no_brackets(src, &old, &cst, own);
    let old = format!("use {}", format_use_tree(src, at, place, width, stack)?);
    let out = settled(src, toks, cst, walk, plugins, stack, at, Text::File, &lines)?;
    let own = crate::session::operators::declared(src, toks, cst);
    let parted = |k: usize| {
    let plan = plan::plan(src, toks, ann, text, WIDTH, lines);
    let plugins = Plugins::default();
    let plugins = Plugins::default();
    let prev = toks.get(p);
    let prev_ann = ann.toks[p.ix()];
    let read = crate::parse_file_with(&new.text, stack, plugins).ok();
    let read = |text: &str| -> Result<_, SyntaxError> {
    let run = || loop {
    let Some((toks, cst)) = read.filter(holds) else {
    let sorted = uses::in_one_form(src, toks, cst).and_then(|it| {
    let text = tok.span.text(src);
    let tight_close = matches!(
    let tight_open = (matches!(
    let tok = toks.get(t);
    let toks = moved.as_ref().unwrap_or(toks);
    let unmeasured = |t: &crate::token::Token| {
    let walk = |a: &mut Annotator<'_>| a.decl_block(&cst.file);
    Line,
    line: usize,
    line: usize,
    line_empty: bool,
    line_indent: usize,
    lines: &'a Lines,
    lines: &'a Lines,
    lines: &Lines,
    lines: &Lines,
    lines: &Lines,
    map: std::cell::OnceCell<crate::span::LineMap>,
    margin: usize,
    match a.too_deep {
    match ann.toks[t.ix()].as_it_stands {
    match format_term_in(src, at, syntax, plugins, place, stack, &from_the_stretch) {
    match printer.refused.take() {
    measuring: std::cell::Cell<bool>,
    must_break: bool,
    of_do: bool,
    Ok(if out.is_empty() { out } else { out + "\n" })
    Ok(match laid {
    opened: Option<Opens>,
    opener_line_indent: usize,
    Other,
    out: String,
    p == DeclSort::Fixity
    p: TokIx,
    pending: Vec<Trivium>,
    place: Place,
    place: Place,
    place: Place,
    place: Place,
    place: Place,
    place: Place,
    place: Place,
    plan: Plan,
    plugin: &dyn crate::plugin::Plugin,
    plugin: &dyn crate::plugin::Plugin,
    plugins: &'a Plugins,
    plugins: &'a Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    plugins: &Plugins,
    prev: Option<TokIx>,
    printer.run();
    pub column: usize,
    pub fn antt(&self, from: usize, until: &str) -> Result<usize, Refusal> {
    pub fn place(&self) -> Place {
    pub fn term(&mut self, at: Span, place: Place) -> Result<String, Refusal> {
    pub fn width(&self) -> usize {
    pub indent: usize,
    pub(crate) as_it_stands: bool,
    pub(crate) blank_before: bool,
    pub(crate) close: TokIx,
    pub(crate) ends_a_head: bool,
    pub(crate) glued: bool,
    pub(crate) group: Option<GroupAnn>,
    pub(crate) item_end: bool,
    pub(crate) item_start: bool,
    pub(crate) last_item: bool,
    pub(crate) operators: Vec<Operator>,
    pub(crate) sep: Option<Sep>,
    pub(crate) spaced: bool,
    pub(crate) spaced_closer: bool,
    pub(crate) toks: Vec<TokAnn>,
    r: &Refusal,
    refused: Option<SyntaxError>,
    refused: std::cell::Cell<bool>,
    rooted_tree: bool,
    run()
    Semi,
    Sig,
    signs.peek()?;
    Some(moved)
    sorted.map_or_else(
    src: &'a str,
    src: &'a str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    stack.check_thread();
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    start_column: usize,
    stays: bool,
    stays: bool,
    syntax: &'a [SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    SyntaxError {
    SyntaxError::finds(whole, || {
    SyntaxError::finds(whole, || {
    t: TokIx,
    term_indent: Option<usize>,
    text: Text,
    text: Text,
    toks.toks[k].kind == TokKind::Comma
    toks: &'a Tokens,
    toks: &'a Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    too_deep: Option<TokIx>,
    walk(&mut a);
    walk: impl FnOnce(&mut Annotator<'_>),
    walk: impl FnOnce(&mut Annotator<'_>),
    whole: Span,
    whole: Span,
    why: NotReadBack,
    width: Option<usize>,
    width: Option<usize>,
    width: Option<usize>,
    width: Option<usize>,
    width: usize,
    width: usize,
    width: usize,
    width: usize,
    width: usize,
    with_its_lines_broken((src, toks, cst), stack, plugins, brought, width)
    written_at: Vec<u32>,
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
    } else if let Some(rest) = text.strip_prefix('\'')
    } else if tok.kind == TokKind::Comma {
    } else if tok.kind == TokKind::Name && text.contains([' ', '(', '{']) {
    } else if tok.kind == TokKind::SyntaxOpen {
    } else {
    } else {
    })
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
    };
    };
    };
    };
    };
    };
    };
    };
#[cold]
#[cold]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Default, Debug)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[doc(hidden)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
) -> bool {
) -> Option<Tokens> {
) -> Result<(String, Vec<u32>), SyntaxError> {
) -> Result<Ann, SyntaxError> {
) -> Result<Option<String>, SyntaxError> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> Result<String, SyntaxError> {
) -> SyntaxError {
) -> SyntaxError {
// --------------------------------------------------------------------------- annotations
// ------------------------------------------------------------------------------- printing
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// TODO: delete this once every host's text has the new forms
//!
//!
//!
//!
//! `antt fmt` (spec §7.5): one canonical layout, no options, lines of at most [`WIDTH`] columns where a break can help. It runs on the CST, after layout
//! A separated group or a `do` takes several lines if it does not fit on one, or if it holds a body of imported syntax that is laid out over several.
//! After that the formatter is a printer over the *token stream*, so that no other token and no comment can be lost. Two tables steer it. The side table is filled from
//! and hands the antt that it finds inside back ([`FmtScope::term`]). A file that imports syntax is
//! and parsing and before scope checking, so it formats files that do not type-check. Parentheses are never added; of a file, the tokens that [`brackets`] names are removed, `a ∷ b ∷ []` is written as a list ([`lists`]), and its `use` lines get one form ([`uses`]).
//! back as one body, and that the layout around it is stable if the plug-in keeps its own layout.
//! begins, so the statements might stand at or left of the block around the `do`, and the lines after them might be read into the `do`'s block.
//! fields by `;`, tuple components and lists by `,`) and which tokens start its items. The plan ([`plan`]) says where a line may be broken. It needs the
//! formatted only with that plug-in ([`format_with`]).
//! Guarantees (tested): parsing the output gives the same CST modulo trivia, spans, those tokens and that form, formatting is idempotent, and
//! operators in scope, which the caller hands over ([`format_among`]). Where the writer broke a line decides only to which token a comment belongs.
//! So does a `do` behind such a body, on the line of its closer, unless the bracket around the `do` ends it: the plug-in chose where that line
//! texts that differ only in line breaks away from comments get one layout. Of a body these are its plug-in's to keep; antt guarantees only that it reads
//! The body of imported syntax (`crate::plugin`) is not antt's to lay out: its plug-in formats it,
//! the CST: which tokens start a block item and whether a blank line precedes it, which openers begin a separated group (cases and faces by `|`, record
//! To find all that out, the text is laid out, and laid out again while a run meets a new such body or `do` (spec §7.5).
///
/// ([`crate::plugin::Plugin::format`]). A file that imports syntax from a module that none of them
/// ([`crate::print`]). They begin with the virtual token that opens the body and end with the one that ends the text; the separators
/// ([`crate::session::entry::GuestScope::syntax`] makes it of leaves given as data). The mirror
/// (an inner group is empty or brings syntax) keeps its braces behind `use`. Refused: what [`format_use_tree`] refuses.
/// [`crate::plugin::use_tree_at`] refuses, comes back as it is written.
/// [`format_term`] for what [`crate::plugin::use_tree_at`] reads: the tree of a `use` line written at `at`, a range of `src`, with its names in the order and the groups that
/// [`format_term`] of a term in whose scope these operators are, in a text whose lines hold `width` columns. The operators' number adds to the time.
/// [`format_term`], with what is shared by all that is formatted in the text.
/// [`format_use_tree`] for what [`crate::plugin::import_line_at`] reads: one whole import line, in the form that is written.
/// [`format_with`] of a file already parsed.
/// [`format_with`] of a text whose header brings these operators ([`crate::session::operators::brought`]). A line is broken at the loosest operator first, and only
/// [`format`] of a file already parsed.
/// [`format`] with the host's plug-ins, each of which formats the bodies of its own syntax
/// `indent` columns.
/// `src` with its imports in the forms that have no brackets ([`uses::with_no_brackets`]), then formatted by `laid` (operators, width) if that is given. `None`: the new text would
/// `toks`, with the comments that part a sign ([`Plan::signs`]) from its second operand by a line's end put before the sign. Those on the line of the first operand
/// A plug-in that lays out the antt in its bodies with this function, and not with [`FmtScope::term`], may double the time at each level.
/// A run of the plan that is broken.
/// A text that holds bodies has one run more, the first: with no width, to fill [`Lines::bodies`].
/// and a plug-in's call each other as deep as uses of syntax nest.)
/// and nothing proved a shape wrong. It ends, since the set only grows: after at most one run more than the text has bodies and `do`s, and within three runs if no body's number of lines turns on its place (spec §7.5). The first refusal that is met ends it.
/// antt as the GUEST of another formatter: the antt term written at `at`, a range of `src`, laid out
/// antt's formatter.
/// are written: on one line, or with its groups opened if it does not fit. The first line is not indented and the last has no newline. As for a term, `at` may begin and end with
/// as it would be in a declaration indented by `place.indent`; if it begins its line, as a body that stands there under its `=`. The first line is not indented and the
/// before a first `--` comment where `place` is not its line's beginning: right behind `{` or a name, `--` begins none.
/// bring other names, have other comments, or be read otherwise in the rest, as where a block's column moves.
/// calling thread, whose budget `stack` is, can read ([`crate::parse_file`]), would have a line
/// comments, and what comes back may end in a `--` comment: write nothing behind it on that line. It goes by the tokens and judges no name: `a._.{x}`, which
/// each token was written.
/// Format a source file, with the operators that it declares itself and no others ([`format_among`]). Fails only if the file does not parse, is nested deeper than the
/// goes 4 past `place.indent`. Laid out again at the same place, the text does not change. `syntax` is what is in force there
/// How much further in a piece stands that is broken off a line.
/// indented by more than [`MAX_INDENT`] columns, or imports syntax ([`format_with`]).
/// It may end in a `--` comment: write nothing behind it on that line. A comment on its own line after the last token
/// It takes time in proportion to the term and to the line that the term begins on, and not to `src`, unless it refuses; each body and each `do` may add one more layout of the term (spec §7.5).
/// its depth (spec §7.5).
/// last has no newline. `at` may begin and end with comments. What comes back begins with no space, but for one
/// Lays out what `walk` goes over, to stand at `at`, and again for as long as a run adds to [`Lines::grown`]: in a run that adds nothing, every shape was chosen by the one set,
/// needed, and what was learned of its bodies.
/// of [`crate::plugin::Plugin::format`].
/// of separated groups are left out. The lines are indented by `indent` more than a file's. With the text comes the byte at which
/// owns is refused, in the checker's words for the same import.
/// Past this margin the pieces of a term stand no further in, so that a deep nest keeps room on its lines.
/// refused ([`SyntaxErrorKind::ResourceLimit`]). Unbounded, a nest's layout grows with the square of
/// The `use` tree at `at` as a whole import line with no brackets, laid out by [`format_import_line`]: `from a.b use c` for `a.b.{c}`, `use a.b` for `a.b`. A tree that has no such form
/// The annotations of what `walk` goes over: a file's declarations, or one term.
/// The error that blames `plugin` for a body, given for the use of `import` at `whole`, that would not be read back as one.
/// The error that blames `plugin`, which was asked to lay out the use of `import` at `whole`, for refusing it at no place of the text. (Out of line, as [`not_read_back`] is: the formatter
/// The margin of what is broken off a line whose pieces count from `base`.
/// the modules that declare them say which that is. `width` is [`WIDTH`], but in tests, which hold that a text has one layout however its lines were broken.
/// The most columns by which the formatter indents a line; a text that would be indented further is
/// The refusal of a text whose line that begins with the token at `span` would be indented by
/// The text with every token where it stands.
/// The token `t` as it is written.
/// The token `t`, one of antt's, as the formatter writes it.
/// Tokens that no text was lexed into, laid out as a file's are: for whoever makes the tokens of `src` and their side table itself
/// trail it, as in `A → -- c`; the others lead the sign. `None` if there are no such comments.
/// What [`crate::plugin::Plugin::format`] is handed: where the body will stand, and the way back to
/// What a declaration is, for the blank-line rule between block items.
/// What a layout block was opened in.
/// What is made of the text once and shared by all that is formatted in it: its line map, made when first
/// What the printer knows of each token beyond the token: the side table of a text's `Tokens`.
/// Where a piece of text that is formatted by itself will stand, in code points from 0.
/// Whether a line of the sort `c` follows one of the sort `p` with no blank line between them.
/// Whether a space stands between the tokens `p` and `t` on one line. `after_comment`: a block comment stands between them.
/// Whether the token `k` is the comma behind the last name of a list that has no braces. The formatter drops it.
const BLOCK_INDENT: usize = 2;
const CONT_INDENT: usize = 4;
const DEEPEST: usize = 60;
const ITEM_INDENT: usize = 2;
const STEP: usize = 2;
fn annotate(
fn format_term_in(
fn further(base: usize) -> usize {
fn indented_too_far(span: Span, indent: usize) -> SyntaxError {
fn laid_out_as_ordered(
fn laid_out_file(
fn not_read_back(
fn refused_at_no_place(
fn settled(
fn space_between(
fn spelled<'a>(src: &'a str, toks: &Tokens, ann: &Ann, t: TokIx) -> Cow<'a, str> {
fn with_signs_at_their_operands(
impl Annotator<'_> {
impl FmtScope<'_> {
impl OpenGroup {
impl Sep {
impl<'a> Printer<'a> {
mod binders;
mod plan;
pub const MAX_INDENT: usize = 1000;
pub fn format(src: &str, stack: antt_terms::StackBudget) -> Result<String, SyntaxError> {
pub fn format_among(
pub fn format_cst(
pub fn format_cst_with(
pub fn format_import_line(
pub fn format_term(
pub fn format_term_among(
pub fn format_use_tree(
pub fn format_with(
pub fn import_line_of_a_tree(
pub fn with_the_new_imports(
pub struct FmtScope<'a> {
pub struct Place {
pub use plan::WIDTH;
pub(crate) enum DeclSort {
pub(crate) enum Sep {
pub(crate) fn ends_a_bare_list(toks: &Tokens, k: usize) -> bool {
pub(crate) fn in_its_one_spelling<'a>(src: &'a str, toks: &Tokens, t: TokIx) -> Cow<'a, str> {
pub(crate) fn laid_out(
pub(crate) fn together(p: DeclSort, c: DeclSort) -> bool {
pub(crate) fn with_its_lines_broken(
pub(crate) mod brackets;
pub(crate) mod lists;
pub(crate) mod uses;
pub(crate) struct Ann {
pub(crate) struct GroupAnn {
pub(crate) struct TokAnn {
struct Annotator<'a> {
struct Around {
struct Broken {
struct Lines {
struct OpenGroup {
struct Printer<'a> {
use crate::cst::*;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::parse::NotReadBack;
use crate::message::Message;
use crate::plugin::{Bracket, Plugins, Refusal};
use crate::session::operators::Operator;
use crate::span::Span;
use crate::token::{Rw, SyntaxImport, TokIx, TokKind, Tokens, Trivium};
use plan::{Opens, Plan, Shape, Text};
use std::borrow::Cow;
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
