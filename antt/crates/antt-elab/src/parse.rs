

























































































































































































                            closer: found::token_of(want, ""),
                            Err(self.finds(self.pos_of(t), |_| Finding::EqualsWantedInACofibration))
                            found: this.token(i),
                            found: this.token(this.pos),
                            mark: of_a_body,
                            text: this.quoted(this.pos),
                            || name.contains('◌') && part == text(at + 1).trim_matches(['«', '»'])
                        (self.kind(k), self.kind(k + 1)) == (TokKind::VClose, TokKind::Name)
                        .any(|it| it.syntax || it.glob(self.src, self.toks))
                        .map_err(|e| self.noting_a_reserved_word(start, e))?;
                        .tuple()
                        AfterTheLastStatement::ALineThatWentOn
                        AfterTheLastStatement::AnInOnTheNextLine
                        close,
                        close,
                        close,
                        Data | From | Mod | Module | Mutual | Open | Ruleset | Use
                        Dim::End(t) => {
                        Dim::Var(t) => Ok(Cof::Var(t)),
                        eq,
                        false => p.noting_a_block_before(start, e),
                        fields,
                        fields,
                        fields,
                        Finding::QualifiedNameWhereBindersEnd {
                        Finding::UnfoldingTakesOnlyNames {
                        found: this.token(this.pos),
                        it,
                        kw,
                        kw,
                        kw,
                        let part = part.trim_matches(['«', '»']);
                        open,
                        open,
                        open,
                        opened_at: Place::of(ot),
                        opener: this.token(o),
                        part == "instances"
                        reached: this.token(i),
                        return Err(self.finds(self.pos, |_| Finding::TimesContinuesAPiTelescope));
                        return Err(self.lone_semi(self.pos - 1, true));
                        self.expect_name(self.name_in(open, Wanted::NameToBind))?,
                        self.finds(i, move |this| Finding::GroupClosedByAnotherCloser {
                        self.finds(self.pos, move |_| Finding::MarkOfABodyOnAnAxiom {
                        self.finds(self.pos, move |_| Finding::MarkWrittenTwice { mark: word })
                        true => p.noting_a_slip(Slip::DottedLabelInALiteral, e),
                        word: rw,
                        | Rw::Coe
                        | Rw::Com
                        | Rw::Elim
                        | Rw::F
                        | Rw::Fcoe
                        | Rw::Hcom
                        | Rw::I
                        | Rw::LBrack
                        | Rw::Record
                        | Rw::Tcoe
                        | Rw::Times
                        | Rw::Type
                        | TokKind::Hole
                        | TokKind::HoleOpen
                        | TokKind::LParen
                        | TokKind::NamedHole
                        | TokKind::QName
                        | TokKind::Rw(Rw::Underscore)
                        || is_the_mark_instance(src, toks, *j)
                        || is_the_mark_pattern(src, toks, *j)
                        }
                        }
                        }
                        }),
                        }),
                    && (next == TokKind::Rw(Rw::Where) || next.opens_bracket()) =>
                    && let next = self.kind(self.pos + 2)
                    && rw != Rw::Underscore
                    && self.sig_ahead().unwrap_or(false) =>
                    (_, TokKind::Semi) if same_line => AfterTheLastStatement::TheSemicolonOfARecord,
                    (Stmt::Let { .. }, TokKind::Rw(Rw::In)) => {
                    (true, TokKind::RBrace) => Ok(None),
                    )
                    ))
                    );
                    );
                    );
                    ..
                    .map_err(|e| self.noting_a_reserved_word(start, e))?;
                    .map_err(|e| self.noting_a_reserved_word(start, e))?;
                    .then(|| (first..at).find(|&j| kind(j) == TokKind::RBrace));
                    .then_some(Slip::OrPattern)
                    .tuple()
                    .tuple()
                    // a `let x : A = …` owns the `:` and `=` that follow it
                    // a Σ binder is an item: whatever preceded it must have been items too
                    _ => AfterTheLastStatement::SomethingElse,
                    _ => e,
                    _ => Err(p.finds(start, |_| Finding::RestOutOfPlace)),
                    _ => Item::RecordLit {
                    _ => p.expect_name(Wanted::AFieldOfTheRecord)?,
                    _ => {}
                    _ => {}
                    _ if (self.pos_of(first)..self.pos_of(end)).any(|k| {
                    _ if kind(k) == VOpen => return true,
                    AnnotatedPat::Record {
                    AnnotatedPat::Tuple { open, elems, close }
                    as_a_name: Some(rw),
                    before,
                    before: this.token(this.pos),
                    begins: this.quoted(start),
                    body,
                    body: Box::new(body),
                    break field;
                    break;
                    cap,
                    cap,
                    close,
                    close,
                    close,
                    close,
                    close,
                    close,
                    colon,
                    colon,
                    dot,
                    eq,
                    expected: what,
                    false => (self.slip_of_a_typed_group()).filter(|s| *s == Slip::Ascription),
                    false => e,
                    false => p.noting_a_reserved_word(start, e),
                    false => p.noting_several_names(p.pos - 1, e),
                    false => under[..].into(),
                    false if p.text(start) == "‹private" => p.noting_a_slip(Slip::PastedMark, e),
                    false if renames_a_value => p.noting_a_slip(Slip::AsInARecordsValue, e),
                    field,
                    fields,
                    Finding::BindOfADoBlockBindsSeveral
                    Finding::LastStatementOfADoBlockBinds { then }
                    found: self.token(self.pos),
                    found: this.token(this.pos),
                    found: this.token(this.pos),
                    found: this.token(this.pos),
                    found: this.token(this.pos),
                    group: what.clone(),
                    groups.push(FieldGroup { field, open, close });
                    if matches!(self.peek(), TokKind::Semi | TokKind::VSep | TokKind::VClose) {
                    if p.kind(p.pos + 1) == TokKind::Dot =>
                    in_a_do_block: of_do,
                    inner: Box::new(inner),
                    inner: Box::new(inner),
                    Item::CofBrack { open, cof, close }
                    Item::Sys(self.sys()?)
                    items,
                    items.push(Item::SigmaBinder { binder: b, times });
                    k,
                    kw,
                    kw,
                    kw,
                    kw,
                    kw,
                    kw,
                    kw,
                    kw: self.ix(),
                    last,
                    last,
                    least,
                    let (kw, open, fields, close) = self.record_pattern()?;
                    let (open, close) = p.fields_to_open(None, under, items, groups)?;
                    let (open, elems, close) = self
                    let at = (line.kw.0 - self.base) as usize;
                    let close = self.close(open)?;
                    let cof = self.cof()?;
                    let eq = self.bump();
                    let eq = self.bump();
                    let is = |part: &str| {
                    let name = text(first);
                    let names = self.name_in(open, Wanted::NamesOfAnImplicitBinder);
                    let of_a_body = marks.last().map_or(Rw::Abbreviation, |(_, w)| *w);
                    let open = self.bump();
                    let rhs = self.dim()?;
                    let Some(mut items) = cof_binders_as_items(&mut binders) else {
                    let start = self.pos;
                    let times = self.bump();
                    levels: None,
                    lhs,
                    line,
                    line,
                    list,
                    match lhs {
                    match p.at(TokKind::QName) && p.kind(p.pos + 1) == TokKind::Rw(Rw::Eq) {
                    matches!(
                    matches!(kind(*j), TokKind::Rw(it) if it.is_a_mark())
                    ms.push(self.atom()?);
                    name,
                    name,
                    name,
                    names,
                    names.push(self.bump());
                    None
                    None
                    None => Finding::HeaderLineBelowADeclaration { line },
                    None => None,
                    Ok(Cof::Eq(lhs, eq, rhs))
                    open,
                    open,
                    open,
                    open,
                    open,
                    open,
                    p.bump()
                    params,
                    parentheses,
                    pat,
                    public,
                    r,
                    r,
                    r,
                    RBrace | VSep | VClose | Eof | TokKind::Rw(Rw::Colon | Rw::Eq)
                    rename,
                    return !name.split('◌').any(is);
                    return Err(
                    return Err(
                    return Err(
                    return Err(p.expected(Wanted::DimensionBinderOfATube));
                    return Err(self.expected(names));
                    return Err(self.expected(Wanted::ABinderOr { stop }));
                    return Err(self.expected(Wanted::AMotiveAfterAs));
                    return Err(self.expected(Wanted::LevelParameterNames));
                    return Err(self.expected(Wanted::NamesOfTheDefinitionsToUnfold));
                    return Err(self.finds(at, |_| Finding::NoLineForANamedBlock));
                    return Err(self.finds(self.pos, move |this| {
                    return Err(self.finds(self.pos, move |this| {
                    return Err(self.finds(self.pos, |_| Finding::MarksOutOfOrder));
                    return Err(self.finds(self.pos, |_| Finding::ProjectionWhereBindersEnd));
                    return Err(self.in_ends_a_statement());
                    return Err(self.no_lambda_binder(binders.is_empty()));
                    return Err(self.no_name_in_a_lambdas_brackets(open));
                    return Ok(());
                    return Ok(Block { kw, items });
                    return Ok(scan);
                    return self.seq_then_arrow(items);
                    Rw::Let | Rw::Unfold | Rw::Lambda | Rw::Where | Rw::Type | Rw::I | Rw::F,
                    Rw::Underscore
                    s,
                    s,
                    s,
                    self.bump();
                    self.bump();
                    self.bump();
                    self.finds(self.pos, move |_| Finding::ReservedWordDeclared {
                    self.finds(self.pos, move |this| Finding::SignatureOfNoPlainName {
                    self.finds_in(i, o..i, move |this| Finding::GroupNeverClosed {
                    self.kind(self.pos + 1),
                    self.list()?
                    self.noting_a_slip(Slip::LeadingBar, self.expected(Wanted::ADeclaration))
                    self.toks.toks[self.pos_of(end)].line == self.toks.toks[self.pos].line;
                    sign: found::quoted(self.text(self.pos)),
                    Some((
                    Some(line) => Finding::UseAboveItsBlock { line },
                    Some(opened) => Some((opened, self.close(opened)?)),
                    Some(Rw::Colon) => Item::RecTy {
                    Some(self.expr()?)
                    stack.pop();
                    TokKind::Comma => scan.comma = true,
                    TokKind::Dot => scan.forall |= i >= 2 && self.binds_a_dimension(i - 2),
                    TokKind::Dot if std::mem::take(&mut scan.in_a_lambda) => {}
                    TokKind::Name
                    TokKind::Name => scan.sign |= self.is_a_sign(i),
                    TokKind::Numeral(n) if p.text(p.pos) == n.to_string() => p.bump(),
                    TokKind::Rw(it) if ends(it) => return true,
                    TokKind::Rw(Record) if kind(first + 1) != LBrace => return true,
                    TokKind::Rw(Rw::Bar) => p.noting_a_slip(Slip::LeadingBar, e),
                    TokKind::Rw(Rw::Colon) if *lets == 0 => scan.colon = true,
                    TokKind::Rw(Rw::Eq) => scan.eq = true,
                    TokKind::Rw(Rw::Eq) if *lets > 0 => *lets -= 1,
                    TokKind::Rw(Rw::Lambda) => scan.in_a_lambda = true,
                    TokKind::Rw(Rw::Let) => *lets += 1,
                    TokKind::Rw(Rw::MapsTo) => scan.mapsto = true,
                    true => p.noting_a_slip(Slip::ColonSetTight, e),
                    true => p.noting_a_slip(Slip::OrPattern, e),
                    true => self.noting_a_slip(Slip::UnnamedInBraces, e),
                    true => shared.get_or_insert_with(|| under[..].into()).clone(),
                    true => Some(Slip::BareNumber),
                    tubes,
                    tubes,
                    ty,
                    ty,
                    ty,
                    under.truncate(around);
                    val,
                    VOpen | Eof => return true,
                    word,
                    {
                    | Rw::Abbreviation
                    | Rw::Axiom
                    | Rw::Mod
                    | Rw::Pub
                    | Rw::Unfoldable
                    | Rw::Use
                    || !self.header && !self.a_line_among_declarations() =>
                    || (line.leaves(false, false).iter())
                    || matches!(self.peek(), TokKind::Rw(Rw::Where) | TokKind::Name))
                    || self.item_start_at(third)
                    || self.kind(third) == TokKind::Rw(Rw::Rest)
                    }
                    }
                    }
                    }
                    }
                    }
                    }) =>
                    }));
                    }));
                    }),
                    }),
                    }),
                    },
                    },
                    };
                    };
                && !(plain && line.applied.is_some())
                && (self.toks.toks[first].line < self.toks.toks[first + 1].line
                && let [_, second, ..] = t.names.as_slice()
                && let Some(sign) = signs.into_iter().find(|t| crate::habits::way(t).is_some())
                (line.in_the_body, any) = (true, any || line.applied.is_none());
                (self.next_that(|k| ends(k) || k.is_virtual()).0 == TokKind::RParen)
                (Some(list), close)
                )
                )
                ) =>
                ) => None,
                );
                );
                );
                );
                *opened = Some(FieldOpen {
                ..
                .contains(&format!("the part `{}`", rw.spelling()))
                .expect_rw(Rw::MapsTo)
                .expect_rw(sign)
                .filter(|&j| j + 1 < i || !at_an_end)
                .filter(|_| !looks_tight_bracket(self.text(self.pos - 1)))
                .filter(|_| !of_do && begins_with_a_name)
                .filter(|_| self.written_so_elsewhere(self.pos).is_none())
                .filter(|close| kind(*close) == TokKind::RBrace);
                .filter(|t| !t.starts_with(char::is_alphabetic) || *t == "rewrite");
                .find(|&j| way_of_an_opener(self.text(j)).is_some())
                .finding()
                .flatten()
                .is_some_and(|first| self.kind(first) == TokKind::Name);
                .last()
                .map(|_| Note::StraySign {
                .map(|j| self.text(j))
                .map_err(|e| match p.at_rw(Rw::Bar) {
                .map_err(|e| match tight {
                .map_err(|e| p.noting_a_block_before(start, e))?;
                .map_err(|e| p.noting_a_reserved_word(start, e))?;
                .map_err(|e| p.noting_several_names(p.pos - 1, p.noting_an_instance(e)))?;
                .message
                .rev()
                .saturating_sub(kind.closes_bracket().into());
                .seq(Vec::new())
                .take_while(|&j| !self.kind(j).is_virtual())
                .take_while(|&j| self.kind(j) != TokKind::Rw(Rw::Eq))
                .then(|| (at + 3..).find(|j| ends(kind(*j))))
                .then_some(MarksBefore::MarkOfABodyBeforeNoDefinition),
                // (`in` at the statements' column has ended the block: §2.2 (5c))
                // (`{A B} → …` lacks a type)
                // (an instance argument is given by its name alone, so one called `_` could never be given)
                // : A = e in …)` — and report a reserved name themselves
                // `let` and `λ` head binding forms of their own inside the parentheses — `(let x
                // between two statements. (A record's `;` never comes here: the layout pass has ended
                // the block before it, §2.2 (6).)
                _ => !d.is_of_the_header(),
                _ => break,
                _ => Mark::Unfoldable,
                _ => marks.push((self.bump(), word)),
                _ => None,
                _ => None,
                _ => p.field_alias()?,
                _ => return Err(self.expected(Wanted::ANumeralAfterPlusInALevel)),
                _ => return Err(self.noting_an_instance(self.cannot_go_on(false, start_line))),
                _ => return Ok(false),
                _ => unreachable!("checked above"),
                _ => {
                _ => {
                _ => {}
                _ if of_do => return Err(self.cannot_go_on(true, start_line)),
                _ if self.at_a_projection() => {
                after = self.group(after)?.close + 1;
                again: Vec::new(),
                alias,
                alias,
                alias,
                arrow,
                Binder::Cof { open, cof, close } => Item::CofBrack { open, cof, close },
                binders.push(b);
                binders.push(Binder::Typed(b));
                block.map_err(|e| self.unless_in_braces(at, e))?
                body,
                body: Block {
                body: self.bump(),
                bounds.push(LevelBound {
                break;
                break;
                break;
                close,
                close,
                close,
                close,
                close: self.bump(),
                closed += 1;
                closed -= 1;
                cof,
                colon,
                continue;
                continue;
                continue;
                d = *inner;
                d = cst.decl(*inner);
                Decl::Mod { kw, name }
                Decl::Module {
                Decl::Mutual(self.nonempty_block(kw)?)
                Decl::Ruleset { kw, name, eq, list }
                Decl::Unfolding { kw, names }
                Decl::Use(line) => line.applied.as_ref().is_some_and(|it| !it.names_nothing()),
                depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
                depth == 0 && matches!(k, TokKind::Rw(Rw::Colon | Rw::Eq))
                dot,
                eq,
                eq,
                Err(self.finds(self.pos, |_| Finding::PackageElsewhereInAHeader))
                Err(self.finds(self.pos_of(first), move |_| {
                false
                false
                false => (p.label()).map_err(|e| {
                false => e,
                fields,
                Finding::MutualBlockWithNoDeclaration
                Finding::NeitherSignatureNorDefinition {
                Finding::RecordTypeWhereAPatternIsWanted
                found: this.token(this.pos),
                found::noting(&mut neither.message, Note::WrittenSoElsewhere { written });
                g if g.comma => g.close + 1,
                group: what.clone(),
                group: what.clone(),
                i += 1;
                if !matches!(self.peek(), TokKind::VSep | TokKind::VClose | TokKind::Eof) {
                if !p.at_a_tight_dot(field)? {
                if !self.at_name_text("≥") {
                if !self.header && matches!(self.kind(self.pos + 1), TokKind::Rw(_)) =>
                if has(Rw::Pub) && self.header && self.the_files_line_at(self.pos) =>
                if has(Rw::Pub) && self.kind(self.pos + 1) == TokKind::Rw(Rw::Underscore) =>
                if k != want {
                if kind(levels.flatten().unwrap_or(first) + 1) == TokKind::Rw(Rw::Colon) {
                if line == Rw::Mod && (!self.header || self.open_blocks > 0)
                if line.applied.as_ref().is_some_and(gives)
                if marks.len() == 1 && has(Rw::Pub) =>
                if matches!(
                if matches!(self.kind(self.pos + 1), TokKind::VSep | TokKind::Semi) {
                if names.is_empty() {
                if names.is_empty() || self.at_rw(Rw::Underscore) {
                if opened.is_none() {
                if p.at(TokKind::LBrace) {
                if rw.is_wordlike()
                if scan.is_a_system(self.pos) {
                if self.at_rw(Rw::Eq) {
                if self.at_rw(Rw::LBrack) {
                if self.at_rw(Rw::Times) {
                if self.kind(self.pos + 1) == TokKind::QName
                if self.peek() != TokKind::Name {
                if self.sig_ahead()? =>
                if stack.is_empty() {
                in_a_do_block: of_do,
                in_the_header: false,
                inner,
                inner: self.decl()?,
                Item::Coe {
                Item::Com {
                Item::Hcom {
                Item::HoleFilled { open, inner, close }
                Item::Name(t) if self.arrow_at(self.pos_of(*t)) => Some(*t),
                Item::Paren { .. }
                Item::Type { kw, level }
                kw,
                kw,
                kw: self.bump(),
                LamBinder::Annotated {
                LamBinder::Implicit {
                LamBinder::Tuple { open, elems, close }
                let (_, scan, lets) = stack.last_mut().expect("nonempty");
                let (at, block) = (self.pos + 2, self.named_block());
                let (at, kw) = (self.pos, self.bump());
                let (at, kw) = (self.pos, self.bump());
                let (at, kw) = (self.pos, self.bump());
                let (first, end) = self.cst.stmt_toks(last);
                let (kw, open, fields, close) = self.record_pattern()?;
                let (kw, open, sign, fields, close) = self.record_braces()?;
                let (o, _, _) = *stack.last().expect("nonempty");
                let (o, mut scan, _) = stack.pop().expect("nonempty while scanning");
                let (open, elems, close) = self
                let (open, elems, close) = self
                let a_mark = |j: &usize| {
                let as_kw = self.bump();
                let b = self.typed_binder()?;
                let below = self.block_below().filter(|_| line != Rw::Mod);
                let binds = self.next_that(|k| k == TokKind::RBrace).1 == TokKind::Rw(Rw::Arrow);
                let blanks = self.at(TokKind::LBrace);
                let body = self.cof()?;
                let body = self.last_atom(ends)?;
                let cap = self.cap(Rw::Com)?;
                let cap = self.cap(Rw::Hcom)?;
                let close = (self.close(open)).map_err(|e| self.in_a_lambdas_brackets(open, e))?;
                let close = list.close;
                let close = self.close(open)?;
                let close = self.close(open)?;
                let close = self.close(open)?;
                let close = self.close(open)?;
                let close = self.close(open)?;
                let close = self.close(open)?;
                let cof = self.cof()?;
                let colon = self.expect_rw(Rw::Colon)?;
                let colon = self.expect_rw(Rw::Colon)?;
                let dot = self.binder_dot(Wanted::DotAfterTheBoundDimension)?;
                let e = p.expected_name(Wanted::AConstructorName);
                let e = self.expected(Wanted::ABraceGroupOfArguments);
                let ends = p.pos + usize::from(p.at(TokKind::Semi));
                let ends = |it| {
                let ends = |k| matches!(k, TokKind::RParen | TokKind::Rw(Rw::MapsTo | Rw::Eq));
                let eq = self.expect_rw(Rw::Eq)?;
                let field = match p.peek() {
                let finding = Finding::ExpectedAndFound {
                let first = (k + 1..at).find(|j| !a_mark(j)).unwrap_or(at);
                let gives = |it: &Applied| it.rest.is_some();
                let inner = if self.at(TokKind::HoleClose) {
                let inner = self.cof()?;
                let inner = self.level()?;
                let k = self.kind(j);
                let kw = self.bump();
                let kw = self.bump();
                let kw = self.bump();
                let kw = self.bump();
                let kw = self.bump();
                let kw = self.bump();
                let least = self.level()?;
                let level = self.level_atom()?;
                let levels = (kind(first + 1) == LBrace)
                let lhs = self.dim()?;
                let line = self.line()?;
                let line = self.line()?;
                let list = self.atom()?;
                let list = self.list_of_an_open(use_kw)?;
                let mark = Mark::Instance;
                let mut ms = vec![self.atom()?];
                let mut names = Vec::new();
                let name = self.bump();
                let name = self.expect_name(Wanted::BoundDimension)?;
                let name = self.expect_name(Wanted::NameOfASet)?;
                let name = self.name_in_the_header(Wanted::NameOfAChildModule, false)?;
                let names = self.binder_names(blanks);
                let open = self.bump();
                let open = self.bump();
                let open = self.bump();
                let open = self.bump();
                let open = self.bump();
                let open = self.bump();
                let open = self.bump();
                let ot = &self.toks.toks[o];
                let parentheses = match opened {
                let pat = if self.at_rw(Rw::Record) {
                let r = self.argument(at)?;
                let r = self.argument(at)?;
                let r = self.argument(at)?;
                let rename = if self.at_rw(Rw::Eq) {
                let s = self.argument(at)?;
                let s = self.argument(at)?;
                let s = self.argument(at)?;
                let same_line =
                let scan = self.group(self.pos)?;
                let start = self.pos;
                let start = self.pos;
                let then = match (last, self.peek()) {
                let tubes = self.tubes()?;
                let tubes = self.tubes()?;
                let ty = self.expr()?;
                let ty = self.expr()?;
                let want = self.kind(o).closer().expect("an opener");
                let written = found::quoted(sign);
                LetLhs::Instance(self.expect_name(Wanted::NameAfterLetInstance)?)
                LetLhs::Record {
                LetLhs::Tuple { open, elems, close }
                levels,
                levels,
                mapsto,
                mark: Mark::Pattern,
                match k {
                match kind(first) {
                match self.binds_a_number(self.pos_of(open)) {
                match sign {
                matches!(
                move |this| Finding::CannotContinue {
                name,
                name,
                name,
                name,
                name,
                name,
                name: None,
                names.extend(self.separated(TokKind::Comma, TokKind::RParen, one)?);
                names.push(p.bump());
                neither = self.noting_a_slip(Slip::ColonSetTight, neither);
                neither = self.noting_several_names(start, neither);
                None
                None
                None
                None => break,
                None => p.at_rw(Rw::As),
                None => {
                Ok(())
                Ok(Cof::Forall {
                Ok(Cof::Paren {
                Ok(Level::Paren {
                Ok(Level::Var(self.bump()))
                Ok(Level::Var(self.bump()))
                Ok(Some(Binder::Cof { open, cof, close }))
                Ok(Some(Binder::Implicit(TypedBinder {
                open,
                open,
                open,
                open,
                open: self.bump(),
                opened: None,
                opened: opened @ None,
                own: None,
                p.bump();
                p.bump();
                params,
                params.push(binder);
                public,
                r,
                return Err(
                return Err(
                return Err(
                return Err(
                return Err(e);
                return Err(match !levels.is_empty() && self.item_start() && !binds {
                return Err(match p.peek() {
                return Err(p.finds(p.pos, |_| Finding::ConstructorDeclaresLevelParameters));
                return Err(p.finds(p.pos, |_| Finding::FieldDeclaresLevelParameters));
                return Err(p.finds(p.pos, |_| Finding::StarBesideMore));
                return Err(self.expected(Wanted::ALambdaBinderBeforeABind));
                return Err(self.expected(Wanted::WhatALetBinds));
                return Err(self.finds(self.pos + 1, |_| Finding::NamedBlockWithADottedName));
                return Err(self.finds(self.pos + 1, |_| Finding::NamedBlockWithNoName));
                return Err(self.finds(self.pos + 2, |_| Finding::ModWithAnEqualsSign));
                return Err(self.finds(self.pos, move |_| Finding::DeclarationBeginsWithDo));
                return Err(self.finds(self.pos, move |_| match below {
                return Err(self.finds(self.pos, |_| Finding::ArrowAfterADoBlock));
                return Err(self.finds(self.pos, |_| Finding::ModuleLineOfAnotherForm));
                return Err(self.finds(self.pos, |_| Finding::PubOnTheFilesLine));
                return Err(self.finds(self.pos_of(*second), |_| {
                return Err(self.finds(self.pos_of(kw), |_| Finding::WhereBlockWithNoDeclaration));
                return Err(self.no_times_after_the_binder());
                return match (may_rest && sign != Some(Rw::Colon), p.kind(ends)) {
                return Ok(());
                return Ok(());
                return Ok(ConDecl::Fixity(p.fixity()?));
                return Ok(true);
                return p.field_open(public, items.last_mut());
                return p.fixity().map(|f| items.push(FieldDecl::Fixity(f)));
                return self.seq_then_arrow(items);
                Rw::Abbreviation => Mark::Abbreviation,
                Rw::Axiom => Mark::Axiom,
                Rw::Pub => Mark::Pub,
                Rw::Unfolding
                Rw::Use | Rw::From | Rw::Mod | Rw::Data | Rw::Record | Rw::Ruleset | Rw::Module,
                scan.close = i;
                self.a_projection_may_follow(items.last())?;
                self.bump(),
                self.bump();
                self.bump();
                self.bump();
                self.bump();
                self.cst.bounds.push((name, least.clone()));
                self.cst.push_decl(Decl::Marked { kw, mark, inner })
                self.expect_name(Wanted::BinderOfAField)?,
                self.finds(form, move |_| Finding::ReservedWordShortOfArguments {
                self.finds(self.pos, move |_| finding)
                self.finds(self.pos, move |this| Finding::MarksBeforeWhatTakesNone {
                self.finds(self.pos, move |this| Finding::NeedsParenthesesHere {
                self.finds(self.pos, |this| Finding::PartsAreSetApartByBars {
                self.group(inner + 1)?.close + 1
                self.group(self.pos + 1)?.close + 1
                self.group(self.pos)?.close + 1
                self.group(self.pos)?; // reports an unclosed `{!` against the opener
                self.groups[o] = Some(scan);
                self.kind(i - 2),
                self.kind(i),
                self.kind(self.pos + 1) == TokKind::LParen
                self.kind(self.pos + 2),
                self.module()?
                self.noting_a_slip(Slip::BracesAfterALambda, e)
                self.noting_a_slip(Slip::CommaInAName, e)
                self.noting_a_slip(Slip::DataWithNoType, e)
                self.noting_a_slip(Slip::LeadingBar, e)
                self.noting_a_slip(Slip::LetOfTwo, e)
                self.noting_a_slip(Slip::SeveralNamesBeforeAColon, e)
                self.pos,
                self.record_update()?
                self.the_files_line()?
                Some((as_kw, ms))
                Some((p.bump(), p.expect_name(Wanted::NameToOpenItAs)?))
                Some(_) => first && p.at_rw(Rw::Eq),
                Some(_) if word == Rw::Axiom => {
                Some(b) => binders.push(b),
                Some(b) => tele.push(b),
                Some(last) if last == r => {
                Some(last) if last > r => {
                Some(MarksBefore::AxiomBeforeNoSignature)
                Some(MarksBefore::PubBeforeABlock)
                Some(MarksBefore::PubBeforeABlock)
                Some(Rw::Eq) => None,
                Some(self.finds(i, move |_| Finding::ReservedWordAsABinder { word: rw }))
                stack.push((i, GroupScan::default(), 0));
                Stmt::Expr(self.let_in((kw, lhs, ty, eq, val))?)
                Stmt::Let {
                stray,
                TokKind::BigNumeral => return Err(self.too_large(NumeralReadAs::AUniverseLevel)),
                TokKind::Dot if !binders.is_empty() => break,
                TokKind::Hole | TokKind::NamedHole | TokKind::HoleOpen
                TokKind::Name | TokKind::QName | TokKind::ProjName
                TokKind::Name | TokKind::Rw(Rw::Underscore)
                TokKind::Name | TokKind::Rw(Rw::Underscore) => {}
                TokKind::Numeral(_) => self.bump(),
                TokKind::QName => {
                TokKind::RBrace | TokKind::Rw(Rw::Rest)
                TokKind::Rw(
                TokKind::Rw(rw) => rw.escaped().map(|name| (rw, name)),
                TokKind::Rw(rw) if rw.is_wordlike() => bad = bad.or(Some(i)),
                TokKind::Rw(Rw::Let | Rw::Unfold | Rw::Lambda | Rw::Do) => return None,
                TokKind::Semi if of_do => {
                TokKind::VClose => {
                TokKind::VClose if in_a_block => {
                TokKind::VOpen => stack.push((i, GroupScan::default(), 0)),
                TokKind::VSep => {
                true => p.bump(),
                true => self.noting_a_slip(Slip::CallAfterElim, e),
                ty,
                under.push(field);
                under: match under.len() == around {
                underscore: None,
                use Rw::{Data, From, Mod, Module, Mutual, Open, Record, Ruleset, Use};
                use TokKind::{Eof, RBrace, VClose, VSep};
                val,
                val,
                while !self.at_rw(Rw::LBrack) && !self.at_bare_brackets_name() {
                while matches!(self.peek(), TokKind::Name | TokKind::QName) {
                {
                {
                | Item::Action { .. }
                | Item::InstancePun { .. }
                | Item::Levels { .. }
                | Item::NamedArg { .. }
                | Item::Proj(_),
                | Item::SigmaBinder { .. }
                | Item::Syntax { .. }
                | Item::Times(_)
                | Item::Tuple { .. }
                | TokKind::BigNumeral
                | TokKind::Hole
                | TokKind::HoleOpen
                | TokKind::LBrace
                | TokKind::LInstance
                | TokKind::LParen
                | TokKind::NamedHole
                | TokKind::Numeral(_)
                | TokKind::ProjName
                | TokKind::ProjNum(_)
                | TokKind::QName
                | TokKind::Rw(
                | TokKind::SyntaxOpen
                | TokKind::Text
                | Wanted::ABraceGroupOfArguments
                | Wanted::ALambdaBinder
                | Wanted::ALambdaBinderOrTheDot
                |k: &TokKind| k.is_virtual() || matches!(k, TokKind::Rw(Rw::LBrack | Rw::Bar));
                || is_the_word_instances(self.src, self.toks, self.pos) =>
                || open == 0 && (kind.is_virtual() || kind == TokKind::Rw(Rw::Where))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if scan.is_a_list(self.pos) {
                } else {
                } else {
                } else {
                } else {
                } else {
                } if d.is_the_module_line() => !params.is_empty(),
                })
                })
                })
                })
                }))
                })))
                }));
                }));
                }),
                }),
                }),
                }),
                });
                });
                });
                });
                });
                })?,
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
                };
                };
                };
            && !(matches!(
            && !(self.a_named_block_at(i) && self.kind(i + 2) != TokKind::Rw(Rw::Where))
            && !(self.kind(next) == TokKind::Rw(Rw::As) || self.item_start_at(next))
            && !e
            && !e.message.finding().contains(&name)
            && !matches!(next, TokKind::Rw(Rw::Eq | Rw::MapsTo))
            && !matches!(self.kind(i + 1), TokKind::Rw(Rw::Colon | Rw::Underscore))
            && !message.finding().contains(&escaped)
            && !self.at_a_records_pattern()
            && !self.is_a_sign(self.pos + 1);
            && !self.sig_ahead()?
            && (matches!(
            && (matches!(next, TokKind::Rw(Rw::Where) | TokKind::Name) || next.opens_bracket())
            && (open.checked_sub(1)).is_some_and(|j| signs(j, &[Rw::Colon, Rw::Eq]))
            && (self.blocks).contains(self.toks.text(self.src, TokIx(start as u32)))
            && (self.kind(i - 1), self.kind(i)) == (TokKind::LParen, TokKind::RParen)
            && (word..).zip(empty).all(|(k, kind)| self.kind(k) == kind)
            && ["Σ", "Sigma"].contains(&self.text(before))
            && [self.kind(i + 1), self.kind(i + 2)] == [TokKind::Name, TokKind::Dot]
            && close.is_some_and(|j| signs(j + 1, &[]))
            && found::asks(&message, found::Asked::AnExpression);
            && found::asks(&message, found::Asked::SomethingElse)
            && found::asks(&message, found::Asked::SomethingElse)
            && i > 1
            && in_a_term()
            && let Some(arrow) = items.iter().find_map(|it| match it {
            && let Some(escaped) = word.escaped()
            && let Some(r) = rank(word)
            && matches!(
            && self.is_a_dot_before_a_brace(i)
            && self.is_a_number(open + 1)
            && self.item_start()
            && self.kind(0).is_virtual()
            && self.kind(i + 1) == TokKind::Name
            && self.kind(self.pos + 1) == TokKind::LBrace
            && self.next_that(ends).0 == TokKind::Rw(Rw::Eq)
            && self.open_blocks == 0
            && self.text(name) != "mut"
            && self.written_so_elsewhere(self.pos).is_none()
            && touch(i - 2, i - 1)
            (_, TokKind::LParen, TokKind::Rw(Rw::Bar)) => {
            (_, TokKind::LParen, TokKind::Rw(Rw::Colon)) => {
            (before.into_iter().find(|k| ends(k) || begins(k))).is_some_and(|k| ends(&k))
            (false, false) => Some(Slip::BindersBeforeTheColon),
            (false, false) if of_do => Some(Slip::Ascription),
            (false, true) => None,
            (first + 1..i).any(|j| {
            (inside, close) = (inside + 1, close - 1);
            (None, None)
            (Some(scrut), motives)
            (Some(self.pos).into_iter().chain(took_the_names)).find_map(|i| match self.kind(i) {
            (Some(TokKind::Rw(Rw::Lambda)), TokKind::LBrace, _) => Some(Slip::BracesAfterALambda),
            (TokKind::Rw(Rw::Data), TokKind::Rw(Rw::Eq | Rw::Where)) => {
            (true, _) => Some(Slip::Ascription),
            )
            ) && self.sig_ahead().unwrap_or(false))
            ) => Some(MarksBefore::MarkOfABodyBeforeNoDefinition),
            ) if span(at - 1).end == span(at).start => Ok(()),
            ) || self.kind(self.pos + 3) == TokKind::Rw(Rw::Eq))
            ))),
            );
            );
            );
            );
            );
            );
            .any(|j| self.kind(j) == TokKind::Rw(Rw::MapsTo));
            .chain(context)
            .collect(),
            .drain(..)
            .expect_rw(Rw::Where)
            .filter(|&j| self.kind(j) == TokKind::Name)
            .filter(|_| ended);
            .find(|&i| !matches!(self.kind(i), TokKind::Name | TokKind::Rw(Rw::Underscore)))
            .find(|&j| ends(self.kind(j)))
            .find(|w| looks_tight_bracket(w) || open && may_hold_a_closer(w));
            .insert(self.toks.text(self.src, TokIx(at as u32)));
            .last()
            .last()?;
            .map(|b| match b {
            .map(|j| self.text(j))
            .map_err(|e| self.in_a_head(kw, e))?;
            .map_err(|e| self.in_a_head(kw, e))?;
            .map_err(|e| self.noting_a_copattern(start, e))
            .map_err(|e| self.noting_a_reserved_word(start, e))?;
            .map_err(|e| self.noting_a_slip(Slip::UnnamedInInstanceBrackets, e))?;
            .or_else(|| self.reserved_as_binder(self.pos))
            .reserved_in_binder_group()
            .rev()
            .rev()
            .rev()
            .rev()
            .rev()
            .seq(Vec::new())
            .take_while(|&j| !self.kind(j).is_virtual())
            .take_while(|&j| !self.kind(j).is_virtual());
            .take_while(|&j| self.toks.toks[j].line == line)
            .take_while(|&j| self.toks.toks[j].line == line)
            .take_while(|&j| self.toks.toks[j].line == line);
            .telescope(Rw::Colon)
            .unwrap_or(last);
            .unwrap_or(self.pos);
            // (`[ φ ] [ ψ ] x`); `[ φ ] → A` took the Π path above
            // (`open : T` names a field by the reserved word, which `label` refuses)
            // (`pub : T` declares the word as a name: `decl`'s arm on reserved words says so)
            // (`sig_ahead` scans a brace group after the word; if that group is broken, let the
            // (`unfolding : T` declares the word as a name: `decl`'s arm on reserved words says so)
            // (a block unfolds as a whole, so what is said of the body stands on the block, and `pub` on its members)
            // (a clause: the scope checker refuses the mark, at the word, and the clause still counts)
            // (a coercion that ends in a `do` block ends the sequence, as the block alone would)
            // (a name goes on to `decl`, as below: `axiom f (n : ℕ) : ℕ` is told of its binders as `f (n : ℕ) : ℕ` is)
            // (a symbol from another language in place of `:` or `=`; words other than `rewrite` are skipped, since a word may be a variable)
            // (an update, whose sign is known ahead, may give a field further in: `record r { f.g = e }`)
            // (last, and where the braces may be a pattern's: whoever reads the tree finds it before the closing brace, [`Tokens::rest_before`])
            // (the group is still open here, so what stands in it is passed over as inside a bracket)
            // (the layout pass has opened a block after it, so the arm below does not see its `:`)
            // (the lexer writes the three together)
            // (what a sign of antt's own, so placed, may have meant: in a signature or a clause, which begin with
            // (with an `in` it is the expression)
            // (with something after it that could go on, the likelier slip is the arrow or the `×` that the refusal names)
            // `sig ::= Name {ℓ̄}? ':' …`; a clause never has `:` second (nor a brace group of bare
            // a `do` block inside the group: what it holds is not at the group's top level. (The
            // a blank: `_`, or `?ℓN` as antt prints one. The scope checker tells it from a name
            // a name, and not beside a hint of `err_in`)
            // a reserved word where a declaration's name stands (`use : T`, `pub : T`): say so,
            // follows; after a `do` block a line further left could begin with one.)
            // layout pass ends it before the closer of the bracket that it was opened in.)
            // leading `[ φ ]` groups with no telescope arrow after them were items all along
            // names before one), and may begin with any item: `(x ∷ xs) ++ ys = …`, `[] ++ ys = …`
            // rather than what the word's own grammar makes of the `:`
            // TODO: delete this word, once the texts say `mod`
            // what a tail ends is no arrow's domain. (A λ's or a `let`'s body takes any `→` that
            // word's own grammar report it as before — `Type {` wants "expected a universe level")
            _ => 0..0,
            _ => Assoc::Right,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => e,
            _ => Err(p.expected(Wanted::NamesOfTheDefinitionsToUnfold)),
            _ => Err(self.expected(Wanted::ACofibration)),
            _ => Err(self.expected(Wanted::ADimension)),
            _ => Err(self.expected(Wanted::AUniverseLevel)),
            _ => Err(self.expected_name(what)),
            _ => Err(self.finds(at, |_| Finding::ProjectionTouchesNoTerm)),
            _ => Err(self.finds(self.pos_of(field), |_| Finding::OpenNotUnderItsField)),
            _ => false,
            _ => false,
            _ => in_braces,
            _ => None,
            _ => None,
            _ => None,
            _ => Ok(false),
            _ => Ok(None),
            _ => return Err(self.expected(Wanted::ADeclaration)),
            _ => return Err(self.expected(Wanted::AnExpression)),
            _ => return Err(self.expected(Wanted::APrecedenceLevel)),
            _ => return Err(self.expected(Wanted::DimensionBinderOfALine)),
            _ => return Err(self.expected(Wanted::WhatAnOpenedFieldBrings)),
            _ => return Ok(false),
            _ => return Ok(None),
            _ => self.expect_name(Wanted::AFieldName),
            _ => self.expect_name(what),
            _ => self.expected(what),
            _ => self.pi_or_seq(),
            _ => self.pos + 1,
            _ => Some(MarksBefore::NoDeclaration),
            _ => {
            _ => {}
            _ if has(Rw::Axiom) && self.peek() != TokKind::Name => {
            _ if self.at_name_text("*") => (None, self.bump()),
            _ if self.at_the_mark_instance() => {
            _ if self.binds_a_dimension(self.pos) || self.at_name_text("∀") && a_binder_follows =>
            _ if self.item_start() => self.def()?,
            _ if signature => None,
            again,
            again.extend(self.lam_binder()?);
            again: Vec::new(),
            again: Vec::new(),
            applied,
            arrow,
            as_a_name: None,
            assert_eq!(self.pos, after, "a binder is one token or one group");
            assoc,
            bad.and_then(|b| self.reserved_as_binder(b))
            before()
            before.ends_with('◌') && after.starts_with('◌') && !after.ends_with('◌')
            below,
            binders,
            binders,
            binds && { near }.any(|j| self.kind(j) == TokKind::Name && self.text(j).ends_with(':'));
            body,
            body,
            body,
            body,
            body,
            body,
            body.items = declarations;
            body: self.block(where_kw, |p| p.decl())?,
            bounds,
            cases: Cases { open, cases, close },
            close,
            close,
            close,
            close,
            close,
            close,
            closer: found::token_of(want, ""),
            cod,
            colon |= depth == 0 && k == TokKind::Rw(Rw::Colon);
            colon,
            colon,
            colon,
            colon,
            colon,
            colon,
            colon,
            cons,
            cst.decl(d).is_of_the_header()
            Decl::Use(line) => line.applied.as_ref()?.rest,
            depth += i32::from(k.closes_bracket()) - i32::from(k.opens_bracket());
            depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
            depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
            depth == 0
            depth == 0
            dot,
            dot,
            eq |= depth == 0 && k == TokKind::Rw(Rw::Eq);
            eq,
            eq,
            eq,
            Err(self.expected(what))
            Err(self.not_closed(open, want))
            expected: what,
            false => e,
            false => e,
            false => e,
            false => e,
            false => e,
            false => Finding::SemicolonWithNoStatement { after },
            false => Ok(false),
            false => Ok(None),
            false => self.decl()?,
            false => self.expect(TokKind::Dot, what),
            false => self.written_so_elsewhere(i).map(|j| self.text(j)),
            false => Vec::new(),
            false => Wanted::ALambdaBinderOrTheDot,
            false if tight => self.noting_a_slip(Slip::ColonSetTight, e),
            fields,
            fields,
            Finding::LineReadAsAContinuation {
            found: self.token(self.pos),
            found: self.token(self.pos),
            found::noting(&mut e.message, Note::IfMeantAsAName { word: rw });
            found::noting(&mut e.message, Note::SemicolonEndedADoBlock { at });
            found::noting(&mut e.message, Note::SlipOfForm { slip });
            found::noting(&mut e.message, Note::WrittenSoElsewhere { written });
            found::noting(&mut e.message, Note::WrittenSoElsewhere { written });
            found::noting(&mut message, Note::IfMeantAsAName { word });
            found::noting(&mut message, Note::PartIsNoName { at, name });
            found::noting(&mut message, Note::ReadAsOneName { name });
            found::noting(&mut message, Note::SlipOfForm { slip });
            found::noting(&mut message, Note::SlipOfForm { slip });
            found::noting(&mut message, Note::WrittenSoElsewhere { written });
            from,
            groups,
            i += 1;
            i += 1;
            i += 1;
            i += 1;
            if !self.at_rw(Rw::Times) {
            if !self.goes_on_behind(e, items)? {
            if bare.is_some() && p.at_the_end_of_an_item() {
            if block.items.is_empty() {
            if k == TokKind::VOpen || (k.is_virtual() && in_a_block) {
            if k.is_virtual() || k == TokKind::Eof {
            if k.opens_bracket() {
            if let Decl::Use(line) = d
            if let LamBinder::Typed(t) = &binder
            if let Some(b) = self.lam_binder()? {
            if let Some(e) = self.reserved_in_binder_group() {
            if let Some(items) = cof_binders_as_items(&mut binders) {
            if levels.is_empty() || !self.at(TokKind::RBrace) {
            if matches!(it, Item::Proj(_)) {
            if matches!(p.peek(), TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr)) {
            if matches!(p.peek(), TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr)) {
            if names.is_empty() {
            if opened.is_some() || (names.len() == 1 && self.at_name_text("≥")) {
            if p.at(TokKind::LBrace) {
            if p.at(TokKind::LBrace) {
            if p.at_rw(Rw::Open) && p.kind(p.pos + 1) != TokKind::Rw(Rw::Colon) {
            if p.at_rw(Rw::Rest) {
            if self.at(sep) {
            if self.at(TokKind::Comma) {
            if self.at_rw(Rw::LBrack) && self.at_a_list(!binders.is_empty())? {
            if self.at_rw(Rw::Where) {
            if self.kind(after) != TokKind::Rw(Rw::Arrow) {
            if self.tail_end == self.pos {
            if self.tail_end == self.pos {
            if self.typed_binder_ahead() {
            if self.written_so_elsewhere(start).is_none()
            in_kw,
            in_kw,
            in_the_body: !self.header,
            in_the_header: false,
            in_the_header: false,
            in_the_header: self.header,
            inner,
            it,
            Item::Proj(_)
            items,
            items,
            items.push(FieldDecl::Field {
            items.push(it);
            items.push(item(self)?);
            items.push(Item::Tail(e));
            items.push(one(self)?);
            items.push(one(self)?);
            items.push(one(self)?);
            items.push(projection);
            items.push(UsingItem {
            k => k == TokKind::VOpen,
            k if k.is_virtual() || k == TokKind::Eof => self.noting_a_slip(Slip::LetWithNoIn, e),
            kind == TokKind::Eof
            kind(levels.map_or(at + 2, |close| close + 1)) == TokKind::Rw(Rw::Colon)
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw,
            kw: where_kw,
            l = Level::Plus(Box::new(l), op, n);
            last = self.close(open)?;
            last,
            let (before, after) = (self.text(j - 1), self.text(j + 1));
            let (kw, lhs, ty, eq, val) = self.let_head()?;
            let (kw, open, fields, close) = self.record_pattern()?;
            let (open, elems, close) = self.tuple()?;
            let alias = if p.at_rw(Rw::As) {
            let alias = match sign {
            let alias = p.field_alias()?;
            let around = under.len();
            let arrow = self.bump();
            let arrow = self.bump();
            let arrow = self.bump();
            let at = Place::of(semi);
            let at = self.pos_of(cst.first_of_a_decl(*second));
            let before = (0..i).rev().map(|j| self.kind(j));
            let begins =
            let begins_with_a_name = (0..self.pos)
            let binder = self.typed_binder()?;
            let block = self.block(kw, |p| p.where_decl())?;
            let body = p.expr()?;
            let body = p.expr()?;
            let body = p.expr()?;
            let close = (self.close(open)).map_err(|e| self.noting_several_in_a_brace(e))?;
            let close = self.bump();
            let close = self.close(open)?;
            let close = self.close(open)?;
            let close = self.close(open)?;
            let close = self.close(open)?;
            let cod = self.expr()?;
            let cof = p.cof()?;
            let cof = p.cof()?;
            let cof = self.cof()?;
            let colon = (alias.is_some() || p.at_rw(Rw::Colon)) && sign != Some(Rw::Eq);
            let colon = (p.expect_rw(Rw::Colon))
            let colon = p.expect_rw(Rw::Colon)?;
            let colon = self.bump();
            let dot = p.binder_dot(Wanted::DotAfterTheDimensionBinder)?;
            let e = self.expected(Wanted::BracketBeginning { group });
            let e = self.expr()?;
            let ends = |k: &TokKind| matches!(k, TokKind::Rw(Rw::Eq | Rw::Colon | Rw::MapsTo));
            let ends = |k: TokKind| opens(k) || k == TokKind::Rw(Rw::MapsTo) || k.is_virtual();
            let ends = |k: TokKind| {
            let eq = p
            let eq = self.expect_rw(Rw::Eq)?;
            let first = sign.is_none();
            let group = BarGroup::TheTubes;
            let in_a_block = self.kind(stack.last().expect("nonempty").0) == TokKind::VOpen;
            let inner = self.expr()?;
            let inner = self.expr()?;
            let it = self.item(true)?;
            let items = Vec::new();
            let k = self.kind(i);
            let k = self.kind(j);
            let k = self.kind(j);
            let k = self.kind(j);
            let kind = self.kind(*k);
            let kw = self.bump();
            let last = alias.map_or(name, |(_, binder)| binder);
            let last = marks.last().map_or(Rw::Pub, |(_, w)| *w);
            let levels = (kind(at + 2) == TokKind::LBrace)
            let levels = self.level_params()?;
            let levels = self.separated(TokKind::Comma, TokKind::RBrace, |p| p.level())?;
            let lhs = p
            let mapsto = p
            let mapsto = p.expect_rw(Rw::MapsTo)?;
            let mapsto = p.expect_rw(Rw::MapsTo)?;
            let motives = if self.at_rw(Rw::As) {
            let mut d = *d;
            let mut d = cst.decl(*d);
            let mut depth = 0;
            let mut names = Vec::new();
            let mut neither = self.finds_in(start, start..self.pos, move |this| {
            let mut params = Vec::new();
            let n = match self.peek() {
            let name = found::quoted(name);
            let name = found::quoted(w);
            let name = loop {
            let name = match !may_rest && p.at(TokKind::QName) {
            let name = match p.peek() {
            let name = p.label()?;
            let name = self.expect_name(Wanted::LevelParameterNames)?;
            let name = self.expect_name(Wanted::NameOfAnImplicitArgument)?;
            let op = self.bump();
            let op = self.bump();
            let op = self.bump();
            let open = self.bump();
            let open = self.bump();
            let open = self.bump();
            let opened = self.at(TokKind::LParen).then(|| self.bump());
            let opens = |k| matches!(k, TokKind::Rw(Rw::LBrack | Rw::As));
            let projection = Item::Proj(self.bump());
            let public = p.at_rw(Rw::Pub).then(|| p.bump());
            let renames_a_value = match alias {
            let rhs = self.cof()?;
            let rhs = self.level()?;
            let scrut = self.atom()?;
            let semi = &self.toks.toks[start - 1];
            let sign = *sign.get_or_insert(if colon { Rw::Colon } else { Rw::Eq });
            let signs = (start..self.pos)
            let slip = Slip::BareNumber;
            let slip = Slip::EmptyParenthesesAfterAName;
            let Some(binder) = self.lam_binder()? else {
            let start = p.pos;
            let start = p.pos;
            let start_line = self.toks.toks[self.pos].line;
            let stray = crate::habits::way_of_a_stray(self.text(self.pos))
            let tight = sign == Rw::Eq && p.text(p.pos_of(last)).ends_with(':');
            let times = self.bump();
            let ty = p.expr()?;
            let ty = p.expr()?;
            let val = p.expr()?;
            let val = self.expr()?;
            let val = self.expr()?;
            let written = found::quoted("()");
            let written = found::quoted(self.text(before));
            let written = found::quoted(written);
            level,
            levels,
            levels,
            levels,
            levels,
            levels,
            levels,
            levels,
            levels,
            levels,
            lhs,
            mark: match word {
            match d {
            match k {
            match marks.last().and_then(|(_, last)| rank(*last)) {
            match more && self.pos == begins && opens(self.next_that(ends).0) {
            match self.binder()? {
            match self.binder()? {
            match self.kind(i) {
            match self.peek() {
            match self.peek() {
            matches!(
            matches!(self.peek(), TokKind::Name | TokKind::Rw(_)) && self.sig_ahead()?;
            message = crate::message::Message::of(Finding::GroupOutsideTheHeader);
            motives,
            n += 1;
            name,
            name,
            name,
            name,
            name,
            name,
            name,
            name,
            name,
            name: None,
            name: None,
            name: Some(name),
            names,
            names,
            names,
            names,
            names,
            names.push(name);
            names.push(self.bump());
            names.push(self.bump());
            names.push(self.bump());
            next => next == TokKind::Name,
            None
            None
            None
            None => e,
            None => e,
            None => e,
            None => Err(self.finds(self.pos_of(kw), |_| Finding::DoBlockWithNoStatement)),
            None => inner,
            None => Ok(()),
            None => Ok((open, self.close(open)?)),
            numeral: self.token(self.pos),
            of,
            Ok(())
            Ok(())
            Ok(Case { lhs, mapsto, body })
            Ok(ConDecl::Con { names, colon, ty })
            Ok(dom)
            Ok(Face { cof, mapsto, body })
            Ok(Item::CofParen { open, cof, close })
            Ok(Item::Levels {
            Ok(Item::NamedArg {
            Ok(Item::Paren { open, inner, close })
            Ok(Item::Tuple { open, elems, close })
            Ok(self.bump())
            Ok(self.bump())
            Ok(self.cst.push_expr(Expr::Arrow { dom, arrow, cod }))
            Ok(Some(RecField {
            Ok(Tube {
            open = (open + usize::from(kind.opens_bracket()))
            open,
            open,
            open,
            open,
            open,
            open,
            opened_at: Place::of(o),
            opener: self.token(self.pos_of(open)),
            out.push(one(self)?);
            own,
            own: None,
            own: None,
            params,
            params,
            params,
            params,
            params,
            params,
            params,
            params,
            r @ (Rw::Data
            read_as: what,
            return e;
            return Err(
            return Err(
            return Err(
            return Err(
            return Err(e);
            return Err(e);
            return Err(self.a_reserved_word_after_a_lambda(e));
            return Err(self.expected(Wanted::AnAtomicExpression));
            return Err(self.expected(Wanted::AnExpression));
            return Err(self.expected(Wanted::EndOfFile));
            return Err(self.expected(Wanted::LevelParameterNames));
            return Err(self.expected(Wanted::NamesOfTheDefinitionsToUnfold));
            return Err(self.expected(Wanted::OperatorNamesOfAFixity));
            return Err(self.expected(Wanted::TheListOfAnOpen));
            return Err(self.finds(at - 1, |_| Finding::NamedBlockWithNoDeclaration));
            return Err(self.finds(at, |_| Finding::AtomicExpressionWantedHere));
            return Err(self.finds(at, |_| Finding::SecondModuleLine));
            return Err(self.finds(hole, |_| Finding::HoleInTheValueOfAnOpen));
            return Err(self.finds(next, |_| Finding::InstanceBeforeNoSignature));
            return Err(self.finds(next, |_| Finding::MarksOutOfOrder));
            return Err(self.finds(self.pos, move |_| Finding::NotInAWhereBlock { word: r }));
            return Err(self.finds(self.pos, move |_| Finding::TubesBeforeTheCap { former: kw }));
            return Err(self.finds(self.pos, |_| Finding::BundleWithoutParentheses));
            return Err(self.finds(self.pos, |_| Finding::EmptyBracketsAreAName {
            return Err(self.finds(self.pos, |_| Finding::ImplicitBinderInsideAnExpression));
            return Err(self.finds(self.pos, |_| Finding::InstanceBinderInsideAnExpression));
            return Err(self.finds(self.pos, |_| Finding::ListOfAnOpenIsEmpty));
            return Err(self.finds(self.pos, |_| Finding::MarksOutOfOrder));
            return Err(self.finds(self.pos, |_| Finding::ModuleAppliedInAnotherForm));
            return Err(self.finds(self.pos, |_| Finding::ModuleLineOfAnotherForm));
            return Err(self.finds(self.pos, |_| Finding::NamesOfAReopeningInOneBrace));
            return Err(self.finds(self.pos, |_| Finding::SpaceRoundTheDotOfAGroup));
            return Err(self.finds(self.pos_of(arrow), move |_| Finding::BindOfADoBlockMatches));
            return Err(self.finds(self.pos_of(first.eq), |_| {
            return Err(self.finds(self.pos_of(kw), move |_| {
            return Err(self.finds(self.pos_of(open), |_| Finding::TupleOfOneComponent));
            return Err(self.finds(start - 1, |_| Finding::OpenOfANamedBlock));
            return Err(self.lone_semi(self.pos, false));
            return Err(self.no_arrow_after_the_binders());
            return Err(self.no_in_after_a_let());
            return Err(self.noting_a_reserved_word(start, neither));
            return Err(self.noting_a_slip(Slip::CallAsACap, e));
            return Err(self.too_deep());
            return false;
            return None;
            return None;
            return Ok(());
            return Ok(Block { kw, items });
            return Ok(Cof::Joined(Box::new(lhs), op, Box::new(rhs)));
            return Ok(Decl::Module {
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(g);
            return Ok(if self.at_rw(Rw::In) {
            return Ok(Item::Action {
            return Ok(Item::InstancePun { open, name, close });
            return Ok(Item::SigmaBinder { binder, times });
            return Ok(Level::Max(Box::new(lhs), op, Box::new(rhs)));
            return Ok(None);
            return Ok(None);
            return Ok(Some(Binder::Typed(self.typed_binder()?)));
            return Ok(Some(LamBinder::Record {
            return Ok(Stmt::Bind { binder, arrow, val });
            return Ok(true);
            return Ok(true);
            return Ok(true);
            return self.atom_that(ends);
            return self.finds(self.pos, |_| Finding::RestOutOfPlace);
            return self.finds(self.pos, |_| Finding::RestOutOfPlace);
            return self.finds_noting(
            return self.kind(i + 1).opens_bracket();
            return self.noting_a_slip(Slip::FunctionTypeInTheMiddle, e);
            return self.noting_a_slip(Slip::TwoBraces, e);
            return self.seq_then_arrow(Vec::new());
            return self.too_deep_for();
            return true;
            scrut,
            self.a_projection_may_follow(items.last())?;
            self.bump();
            self.bump();
            self.bump();
            self.bump();
            self.kind(i),
            self.kind(t).opens_bracket() && (t == 0 || self.kind(t - 1) != TokKind::Rw(Rw::Record))
            self.no_other_arrow(val)?;
            self.peek(),
            self.peek(),
            self.peek(),
            self.tail(&mut items)?;
            self.tail_end = self.pos;
            self.text(first) == "instance"
            self.toks.span(path).end,
            self.toks.span(self.ix()),
            self.toks.span(TokIx(self.ix().0 + 1)).start,
            Some(
            Some((colon, self.expr()?))
            Some(_) => Ok((open, TokIx(self.ix().0 - 1))),
            Some(block)
            Some(FieldDecl::Field {
            Some(kw) => {
            Some(last) => {
            Some(rest) => Err(self.finds(self.pos_of(rest), |_| Finding::TwoDotsBesideMore)),
            Some(slip) => self.noting_a_slip(slip, e),
            Some(slip) => self.noting_a_slip(slip, e),
            Some(slip) => self.noting_a_slip(slip, e),
            Some(Slip::Ascription) if self.item_start() => e,
            Some(Stmt::Expr(_)) => Ok(self.cst.push_expr(Expr::Do(block))),
            Some(TokKind::ProjName | TokKind::ProjNum(_)) => self.noting_a_slip(Slip::Copattern, e),
            SyntaxErrorKind::ResourceLimit => Err(no),
            TokKind::BigNumeral => Err(self.too_large(NumeralReadAs::AUniverseLevel)),
            TokKind::BigNumeral => return Err(self.too_large(NumeralReadAs::APrecedenceLevel)),
            TokKind::Comma => j > start && !cuts(j),
            TokKind::Comma => self.noting_a_slip(Slip::CommaInARecord, e),
            TokKind::Comma if after > start && cuts(after) => {
            TokKind::Hole | TokKind::NamedHole => Item::Hole(self.bump()),
            TokKind::HoleOpen => {
            TokKind::LBrace => self.brace_item()?,
            TokKind::LBrace if !self.at_a_second_brace() => {
            TokKind::LBrace if p.text(p.pos + 1) == "≥" => false,
            TokKind::LBrace | TokKind::LInstance => p.kind(p.pos + 2).closes_bracket(),
            TokKind::LBrace | TokKind::LInstance => {
            TokKind::LBrace | TokKind::LInstance if self.group(self.pos)?.colon => {
            TokKind::LBrace | TokKind::Name | TokKind::Numeral(_) => {
            TokKind::LInstance => self.instance_item()?,
            TokKind::LInstance => self.noting_a_slip(Slip::InstanceBracketsAfterALambda, e),
            TokKind::LInstance => Wanted::NameInInstanceBrackets,
            TokKind::LParen => match self.group(inner)? {
            TokKind::LParen => self.paren_item()?,
            TokKind::LParen => {
            TokKind::LParen => {
            TokKind::LParen => {
            TokKind::LParen if self.annotated_pattern_ahead()? => {
            TokKind::LParen if self.group(self.pos)?.comma => {
            TokKind::LParen if self.typed_binder_ahead() => LamBinder::Typed(self.typed_binder()?),
            TokKind::LParen | TokKind::LBrace | TokKind::LInstance
            TokKind::LParen | TokKind::LBrace | TokKind::LInstance => {
            TokKind::Name
            TokKind::Name => !self.text(j).ends_with(':') && self.text(j) != "instance",
            TokKind::Name => Item::Name(self.bump()),
            TokKind::Name => LamBinder::Name(self.bump()),
            TokKind::Name => LetLhs::Name(self.bump()),
            TokKind::Name => None,
            TokKind::Name => Ok(Dim::Var(self.bump())),
            TokKind::Name => Ok(self.bump()),
            TokKind::Name if !self.at_name_text("+") && !self.at_name_text("⊔") => {
            TokKind::Name if self.at_the_mark_instance() => self.instance()?,
            TokKind::Name if self.at_the_mark_pattern() => Decl::Marked {
            TokKind::Name if self.sig_ahead()? => self.sig()?,
            TokKind::Name | TokKind::Numeral(_) | TokKind::BigNumeral => {
            TokKind::Name | TokKind::QName => Ok(p.bump()),
            TokKind::Name | TokKind::Rw(Rw::Underscore) => self.bump(),
            TokKind::NamedHole if crate::token::is_a_printed_level_blank(self.text(self.pos)) => {
            TokKind::Numeral(0 | 1) => Ok(Dim::End(self.bump())),
            TokKind::Numeral(_) => Ok(Level::Num(self.bump())),
            TokKind::Numeral(_) => self.bump(),
            TokKind::Numeral(_) | TokKind::BigNumeral => Item::Numeral(self.bump()),
            TokKind::Numeral(n) if self.text(self.pos) == n.to_string() => Ok(self.bump()),
            TokKind::ProjName | TokKind::ProjNum(_) => Item::Proj(self.bump()),
            TokKind::QName
            TokKind::QName => Item::QName(self.bump()),
            TokKind::QName if dotted => Ok(self.bump()),
            TokKind::QName if parts.next().map(|s| s.kind) == Some(TokKind::Rw(Rw::Package)) => {
            TokKind::Rw(
            TokKind::Rw(line @ (Rw::Use | Rw::From | Rw::Mod))
            TokKind::Rw(next) if Some(next) == sign => self.noting_a_slip(Slip::CommaInARecord, e),
            TokKind::Rw(rw)
            TokKind::Rw(rw) if rw.escaped().is_some() => {
            TokKind::Rw(rw) if rw.is_wordlike() && rw != Rw::Underscore => {
            TokKind::Rw(Rw::Bar) => {
            TokKind::Rw(Rw::Bar) if !of_do && self.pos == first_on_line && !a_case => {
            TokKind::Rw(Rw::Coe | Rw::Fcoe | Rw::Tcoe) => {
            TokKind::Rw(Rw::Colon) if after > start + 1 => {
            TokKind::Rw(Rw::Com) => {
            TokKind::Rw(Rw::Data) => Decl::Data(self.data()?),
            TokKind::Rw(Rw::Do) => self.do_(),
            TokKind::Rw(Rw::Do) => {
            TokKind::Rw(Rw::Elim) => self.elim()?,
            TokKind::Rw(Rw::Eq | Rw::Colon) | TokKind::Semi => {
            TokKind::Rw(Rw::Eq | Rw::MapsTo) | TokKind::RParen | TokKind::Comma
            TokKind::Rw(Rw::F) => Item::F(self.bump()),
            TokKind::Rw(Rw::From) => self.kind(third) != TokKind::Rw(Rw::Use),
            TokKind::Rw(Rw::Hcom) => {
            TokKind::Rw(Rw::I) => Item::I(self.bump()),
            TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => Decl::Fixity(self.fixity()?),
            TokKind::Rw(Rw::Infix) => Assoc::Non,
            TokKind::Rw(Rw::Infixl) => Assoc::Left,
            TokKind::Rw(Rw::Lambda | Rw::Let | Rw::Unfold | Rw::Do)
            TokKind::Rw(Rw::Lambda) => self.lam(),
            TokKind::Rw(Rw::LBrack) => {
            TokKind::Rw(Rw::LBrack) if !self.group(self.pos)?.is_a_system(self.pos) => {
            TokKind::Rw(Rw::LBrack),
            TokKind::Rw(Rw::Let) => self.let_(),
            TokKind::Rw(Rw::Mod | Rw::Data | Rw::Record | Rw::Ruleset)
            TokKind::Rw(Rw::Mod)
            TokKind::Rw(Rw::Mod)
            TokKind::Rw(Rw::Mod)
            TokKind::Rw(Rw::Mod)
            TokKind::Rw(Rw::Mod) => {
            TokKind::Rw(Rw::Mod) if self.a_named_block_at(self.pos) => {
            TokKind::Rw(Rw::Mod) if self.header && self.the_files_line_at(self.pos) => {
            TokKind::Rw(Rw::Mod) if self.kind(self.pos + 1) == TokKind::Rw(Rw::Underscore) => {
            TokKind::Rw(Rw::Mod) if self.kind(self.pos + 2) == TokKind::Rw(Rw::Eq) => {
            TokKind::Rw(Rw::Module) => self.module()?,
            TokKind::Rw(Rw::Mutual | Rw::Module) if has(Rw::Pub) => {
            TokKind::Rw(Rw::Mutual) => {
            TokKind::Rw(Rw::Mutual) if !has(Rw::Pub) => None,
            TokKind::Rw(Rw::Open) => Decl::Open(self.open_decl()?),
            TokKind::Rw(Rw::RBrack) => self.pos_of(open)..self.pos,
            TokKind::Rw(Rw::Record)
            TokKind::Rw(Rw::Record) => {
            TokKind::Rw(Rw::Record) => {
            TokKind::Rw(Rw::Record) if !self.at_a_records_pattern() => Decl::Record(self.record()?),
            TokKind::Rw(Rw::Record) if self.kind(inner + 1) == TokKind::LBrace => {
            TokKind::Rw(Rw::Record) if self.kind(self.pos + 1) == TokKind::LBrace => {
            TokKind::Rw(Rw::Times) => Item::Times(self.bump()),
            TokKind::Rw(Rw::Type) => {
            TokKind::Rw(Rw::Underscore) => Item::Underscore(self.bump()),
            TokKind::Rw(Rw::Underscore) => LamBinder::Underscore(self.bump()),
            TokKind::Rw(Rw::Underscore) => Ok(Level::Var(self.bump())),
            TokKind::Rw(Rw::Unfold) => self.unfold_(),
            TokKind::Rw(Rw::Unfolding) => Some(MarksBefore::AnUnfoldingLine),
            TokKind::Rw(Rw::Unfolding) => {
            TokKind::Rw(Rw::Unfolding) if self.at_a_bundle() => (marks.len() > 1 || !has(Rw::Pub))
            TokKind::Rw(Rw::Unfolding) if self.at_a_bundle() => self.bundle()?,
            TokKind::Rw(Rw::Use | Rw::From) => Decl::Use(self.use_decl()?),
            TokKind::Rw(Rw::Use | Rw::From) if !has(Rw::Abbreviation) => None,
            TokKind::Rw(Rw::Use) => {
            TokKind::Rw(Rw::Where) => self.noting_a_slip(Slip::BracesAfterALambda, e),
            TokKind::Rw(word) if word.is_a_mark() => self.marked()?,
            TokKind::SyntaxOpen => Item::Syntax {
            TokKind::Text => Item::Text(self.bump()),
            TokKind::VClose => {
            TokKind::VOpen if closed > 0 => {
            tree,
            true => Err(self.expected(what)),
            true => Err(self.finds(last, |_| Finding::CommaAfterACofibration)),
            true => Finding::SemicolonBesideANewLine,
            true => Ok(Some((
            true => self.def().map(|it| self.cst.push_decl(it))?,
            true => self.finds(at, |_| Finding::NamedBlockInBraces),
            true => self.noting_a_slip(Slip::InstanceOfAnotherForm, e),
            true => self.noting_a_slip(Slip::LetOfAFunction, e),
            true => self.noting_a_slip(Slip::SeveralInABrace, e),
            true => self.noting_a_slip(Slip::TwoBraces, e),
            true => self.telescope(Rw::Where)?,
            true => Some("()").filter(|both| crate::habits::way(both).is_some()),
            true => Wanted::ALambdaBinder,
            true if a_call => None,
            true if self.text(name).ends_with(':') => self.noting_a_slip(Slip::ColonSetTight, e),
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            under = *inner;
            under.truncate(around);
            underscore,
            underscore: None,
            underscore: Some(name),
            val,
            val,
            VClose => depth += 1,
            VOpen if depth > 0 => depth -= 1,
            VOpen | VSep if depth == 0 && kind(at - 1) == VSep => {
            Wanted::BracketBeginning {
            Wanted::Word { word: Rw::Colon }
            what,
            where_kw,
            where_kw,
            where_kw,
            while let Decl::Marked { inner, .. } = cst.decl(d) {
            while let Decl::Marked { inner, .. } = d {
            while let Some(binder) = self.binder()? {
            while p.at(TokKind::Name) {
            while self.kind(after).opens_bracket() {
            word if word == TokKind::Rw(Rw::Ruleset)
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            | Rw::Abbreviation
            | Rw::Axiom
            | Rw::From
            | Rw::Mod
            | Rw::Module
            | Rw::Mutual
            | Rw::Pub
            | Rw::Record
            | Rw::Ruleset
            | Rw::Unfoldable
            | Rw::Unfolding),
            | Rw::Use
            | TokKind::BigNumeral
            | TokKind::Numeral(_)
            | TokKind::Rw(Rw::Underscore)
            |t: &usize| matches!(self.kind(*t), TokKind::Name | TokKind::Rw(Rw::Underscore));
            || antt_text::show::first_name(self.toks.text(self.src, TokIx(self.pos as u32 + 1)));
            || self.blocks.contains(first())
            || self.open_blocks > 0
            || self.sections.0 > 0 && self.at_rw(Rw::From)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if bare.is_some() && p.at_name_text("*") {
            } else if k.closes_bracket() {
            } else if self.text(start).ends_with(':') {
            } else if self.written_so_elsewhere(start).is_none() {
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
            })
            }) if self.toks.text(self.src, *name) == self.toks.text(self.src, field) => {
            }))
            }));
            }));
            }));
            }));
            });
            });
            });
            });
            });
            });
            });
            },
            },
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
            };
            };
            };
        !(self.is_a_system(open) || self.eq || self.forall)
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (before, TokKind::Name) if begins_after(before) => {
        (before, TokKind::Name) if is_the_mark_pattern(src, toks, at + 1) => begins_after(before),
        (before, TokKind::Rw(word)) => begins_after(before) && word.is_a_mark(),
        (kind(1), kind(2)) == (Some(TokKind::Name), Some(TokKind::Rw(Rw::Eq)))
        (self.kind(at), self.kind((at + 1).min(last)))
        (self.kind(i), self.kind(i + 1)) == (TokKind::Rw(Rw::Mod), TokKind::Name)
        (start..self.pos).find(|&i| {
        (t.0 - self.base) as usize
        (TokKind::Rw(Rw::Let), next) => !matches!(next, TokKind::Rw(Rw::Eq | Rw::Colon)),
        (toks.in_blocks).get_or_init(|| p.cst.declared_in_blocks(src, toks).into());
        )
        )
        ) = self.peek()
        ) {
        ) {
        );
        );
        );
        )?;
        *items = self.items(std::mem::take(items))?;
        // (`[ f x y ] → A` may be a list or a face under other names, which the scope checker tells)
        // (`axiom` is reserved, and a text may still use it as a name. So where something else
        // (`C[◌,◌]` is meant as one name)
        // (`Σ (x : A) , B`: the word stands right before the binder)
        // (`←` and `arith` are antt's own: near an error they are mostly in their place)
        // (a bar that begins the line, and no case of a system or an `elim` whose bracket was closed too soon)
        // (a file's tokens begin with the one that opens its block, so `first` is 0 only in a term read alone, which is no declaration)
        // (a name may have taken the `]`, lines above)
        // (a refusal is dear, and a nest of lists would make one at each level)
        // (A reserved word gets no note here: the words turn up in ordinary syntax errors, and it would be
        // (a reserved word where a signature's name stands, `pub let : N`, goes on to `decl`, whose arm on reserved words says
        // (a term that is read alone begins at the first token, and is no declaration)
        // (copied once for the names of a group, so that a chain of groups costs its length once)
        // (in `elim [] …` the name is the scrutinee if motives or cases follow)
        // (in `field fun : A` the second word is the text's own name)
        // (in `open import M` the second word is the foreign one)
        // (in a file, whose first token opens its block: a front end that hands over a term has its own words for `()`)
        // (Its rules are out of line, and nothing of this function's own outlives a call. So in a release build the compiler hands over to a rule by a jump, and a level of nesting
        // (No instance argument stands in a record's braces or in a list of names.)
        // (not a bracket that is set tight, which has a note of its own)
        // (not in a pattern: left of a clause's `=`, or of a case's `↦`)
        // (opener index, what its top level holds so far, `let`s awaiting their `=`)
        // (past a declaration's marks)
        // (the field of a record type is no binder)
        // (the formatter drops such a comma, so it cannot be what makes a list)
        // (the keyword of the block that the declaration or statement stands in)
        // (the last of them is `(x : A)`, not `{x : A}` or `[ φ ]`)
        // (the one mark that a `where` block takes)
        // (then the statement is there, on another line, and that line has parted the two)
        // (where a binder or its colon is wanted, and a name close by ends in one)
        // `(← e)`. (`(←)` is the name in brackets, and so is the head of `(«←» e)`. `(← e , f)` is a tactic's list. In `(← = 0)` and `(← ∧ φ)`,
        // `b ←`: one token, or one bracket group (with `record` before it, for a record's pattern), and then the arrow
        // `where` blocks and modules nest declarations
        // a stray token on the declaration's first line cannot be an indentation slip; on a
        // costs that rule's frame and no other's. Inlined here, the rules shared one frame as wide as all of them need together. The jump is the compiler's choice: the nests are
        // groups nest
        // how to escape it. A word that opens a declaration of its own, `pub data : T`, is told by that declaration's
        // later line the likelier story is a mis-indented new declaration or continuation
        // measured.)
        // noise. Where a name is expected: `expected_name`.)
        // parser what it wants next; none of them takes a `:` there, so no mark comes to stand where it must not)
        // the `←` is a variable.)
        // TODO: delete the outer braces, once the texts have none
        // was expected at the word, the refusal says how it is written as a name.)
        _ => false,
        applied: None,
        applied: None,
        applied: None,
        applied: None,
        applied: None,
        bare: Option<TokIx>,
        base,
        base: 0,
        base: 0,
        base: 0,
        below,
        binders
        blocks: Default::default(),
        blocks: Default::default(),
        blocks: Default::default(),
        blocks: Default::default(),
        close: TokKind,
        const ORDER: [Rw; 4] = [Rw::Unfoldable, Rw::Abbreviation, Rw::Axiom, Rw::Pub];
        context: std::ops::Range<usize>,
        cst: Cst::default(),
        cst: Cst::default(),
        cst: Cst::default(),
        cst: Cst::default(),
        debug_assert!(self.peek() != TokKind::Eof, "bump past end of file");
        dot.kind == TokKind::Dot && self.src[dot.span.end as usize..].starts_with('{')
        e
        e
        e
        e
        Err(self.too_deep())
        for d in &mut self.cst.decls[from..] {
        for j in first..self.pos {
        from,
        groups: &mut Vec<FieldGroup>,
        groups: vec![None; toks.len()],
        groups: vec![None; toks.len()],
        groups: vec![None; toks.len()],
        groups: vec![None; toks.len()],
        header.push(line);
        header: false,
        header: false,
        header: true,
        header: true,
        i: usize,
        if !(a_name && matches!(self.cst.expr(e), Expr::Do(_))) {
        if !(behind_one || (typed && self.kind(after).closes_bracket())) {
        if !(plainly || no_list) {
        if !(plainly || self.reads_as_a_face(inside, close)?) {
        if !(scan.comma || scan.eq || scan.forall) && self.arrow_at(self.pos + 1) && goes_on {
        if !ends {
        if !matches!(
        if !matches!(self.cst.decl(under), Decl::Sig { .. }) {
        if !self.at(TokKind::Dot) {
        if !self.at(TokKind::Eof) {
        if !self.at(TokKind::LBrace) {
        if !self.at(TokKind::LParen) {
        if !self.at_rw(Rw::Arrow) {
        if !self.at_rw(Rw::Eq) {
        if !self.at_rw(Rw::In) {
        if !self.at_rw(Rw::LBrack) && self.at_name_text("[]") {
        if !self.at_rw(Rw::LBrack) {
        if !self.at_rw(Rw::Underscore) {
        if !self.at_tail() {
        if !self.header
        if !self.item_start() {
        if !whole.is_a_list(self.pos) {
        if (from..to).any(|i| self.kind(i) == TokKind::Rw(Rw::LBrack)) {
        if a_call {
        if bare.is_some() && (!a_field || self.at_name_text("*")) {
        if before != at.start || at.end != after {
        if binders.is_empty() {
        if block.items.is_empty() {
        if body.items.is_empty() {
        if elems.len() < 2 {
        if from.is_none() && (self.at(TokKind::LBrace) || (applied.is_some() && goes_into)) {
        if items.is_empty() {
        if let (Some(Rw::Colon), Some(first)) = (sign, fields.first()) {
        if let (TokKind::Rw(word), false) = (self.kind(form), self.item_start() || self.at_tail()) {
        if let Decl::Module { body, .. } = self.cst.decl_mut(line) {
        if let Expr::Seq(items) = self.cst.expr(e)
        if let Some((at, name)) = bad_part_near(self.src, &self.toks.toks, i) {
        if let Some((rw, name)) = word
        if let Some(before) = before {
        if let Some(before) = opens.and_then(|j| j.checked_sub(1))
        if let Some(e) = (self.reserved_as_binder(self.pos)).filter(|_| !self.at_rw(Rw::Record)) {
        if let Some(e) = self
        if let Some(e) = self.reserved_in_binder_group() {
        if let Some(g) = self.groups[open] {
        if let Some(hole) = self.a_hole_since(start) {
        if let Some(open) = open {
        if let Some(second) = lines.next() {
        if let Some(w) = tight {
        if let Some(written) = written {
        if let TokKind::Rw(
        if let TokKind::Rw(word @ Rw::Axiom) = self.kind(i)
        if matches!(
        if matches!(self.peek(), TokKind::Comma | TokKind::Semi) {
        if matches!(self.peek(), TokKind::Name | TokKind::QName)
        if names.is_empty() {
        if names.is_empty() {
        if names.is_empty() || !self.at(TokKind::RBrace) {
        if same_line {
        if scan.colon {
        if scan.colon || scan.eq {
        if scan.comma {
        if scan.eq {
        if self.arrow_at(after) {
        if self.at(TokKind::LBrace) && self.kind(self.pos + 1 + names.count()).closes_bracket() {
        if self.at(TokKind::LBrace) && self.kind(self.pos + 1) == TokKind::LBrace {
        if self.at(TokKind::LParen) && self.kind(self.pos + 1) == TokKind::RParen {
        if self.at(TokKind::Name) && self.at_the_mark_pattern() {
        if self.at(TokKind::Name) && self.at_the_mark_pattern() {
        if self.at(TokKind::Name) && self.at_the_mark_pattern() || self.at_the_mark_instance() {
        if self.at(TokKind::RInstance) {
        if self.at(TokKind::Semi) {
        if self.at(TokKind::VClose) {
        if self.at_name_text("⊔") {
        if self.at_rw(Rw::Arrow) && (alone || slip != Some(Slip::BindersBeforeTheColon)) {
        if self.at_rw(Rw::Arrow) {
        if self.at_rw(Rw::Bar) {
        if self.at_rw(Rw::LBrack) && self.group(self.pos)?.is_a_system(self.pos) {
        if self.at_rw(Rw::Let) {
        if self.at_rw(Rw::Record) {
        if self.at_rw(Rw::Rest) {
        if self.at_rw(Rw::Rest) {
        if self.at_tail() && self.tail_end != self.pos {
        if self.group(self.pos)?.colon {
        if self.header && self.open_blocks == 0 {
        if self.is_a_number(i) && found::asks(&message, found::Asked::AName) {
        if self.item_start() && !self.text(self.pos).starts_with('[') {
        if self.kind(first) != TokKind::Name || self.at_rw(Rw::MapsTo) {
        if self.kind(i) == TokKind::Rw(Rw::Colon) {
        if self.kind(i) == TokKind::Rw(Rw::Module) {
        if self.kind(self.pos + 1) != TokKind::LBrace {
        if self.kind(self.pos + 1) == TokKind::Rw(Rw::Colon) {
        if self.kind(start - 1) == TokKind::Semi && self.kind(start - 2) == TokKind::VClose {
        if self.peek() != TokKind::Rw(Rw::Use)
        if self.peek() == k {
        if self.peek() == want {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.typed_binder_ahead() {
        if self.typed_binder_ahead() {
        if self.written_so_elsewhere(self.pos).is_none() {
        in_the_body: false,
        is_the_mark_pattern(self.src, self.toks, self.pos)
        item: impl FnMut(&mut Self) -> PResult<T>,
        items: &mut Vec<UsingItem>,
        kw: TokIx,
        kw: TokIx,
        kw: tree.span_tokens().0,
        let (before, at, after) = (
        let (from, kw) = (self.at_rw(Rw::From), self.bump());
        let (from, nested) = (self.cst.decls.len(), self.open_blocks > 0);
        let (kw, at, name) = (self.bump(), self.pos, self.bump());
        let (kw, name, eq) = (self.bump(), self.bump(), self.bump());
        let (kw, next) = (self.bump(), self.pos);
        let (kw, of) = (self.bump(), self.atom()?);
        let (kw, open, sign, fields, close) = self.record_braces()?;
        let (kw, own) = (self.bump(), Some(self.bump()));
        let (levels, mut again) = (self.level_params()?, Vec::new());
        let (list, last) = match self.peek() {
        let (mut depth, mut colon, mut eq) = (0, false, false);
        let (mut header, declarations): (Vec<_>, Vec<_>) = others.partition(|d| of_the_header(d));
        let (mut inside, mut close) = (self.pos + 1, whole.close - usize::from(ends_in_a_comma));
        let (mut items, mut groups) = (Vec::new(), Vec::new());
        let (mut names, mut bounds) = (Vec::new(), Vec::new());
        let (open, _, fields, close) = self.braces_of_fields(Some(Rw::Eq))?;
        let (open, cases, close) = group.map_err(|e| {
        let (open, close) = self.fields_to_open(bare, &mut Vec::new(), &mut items, &mut groups)?;
        let (open, faces, close) = self.bar_group(BarGroup::ASystem, |p| {
        let (open, sign, fields, close) = self.braces_of_fields(None)?;
        let (open, tubes, close) = self.bar_group(BarGroup::TheTubes, |p| {
        let (scrut, motives) = if self.at_the_cases()? || self.at_bare_brackets_name() {
        let (where_kw, from) = (self.expect_rw(Rw::Where)?, self.cst.decls.len());
        let a_binder_follows = matches!(next, TokKind::Name | TokKind::Rw(Rw::Underscore))
        let a_call = empty_parentheses
        let a_case = (self.pos..self.toks.len())
        let a_field = matches!(self.peek(), TokKind::Name | TokKind::Numeral(_));
        let a_name = self.at(TokKind::Name) && !self.arrow_at(self.pos + 1);
        let a_name = self.kind(inside) == TokKind::Name && inside + 1 == close;
        let a_name = |p: &Self| match p.peek() {
        let a_word = self.text(i).starts_with(char::is_alphabetic);
        let after = match self.kind(inner) {
        let after = match self.peek() {
        let after = start + (start..self.toks.len()).take_while(listed).count();
        let alone = (0..self.pos).all(|j| !self.kind(j).is_virtual());
        let antts = |j: usize| matches!(self.text(j), "←" | "arith");
        let applied = self.applied.take();
        let arrow = self.bump();
        let assoc = match self.peek() {
        let at = (self.pos..last)
        let at = below.find(|k| self.a_named_block_at(*k) && text(k + 1) == first)?;
        let at = self.pos + usize::from(self.at_rw(Rw::Pub));
        let at = self.pos - 1;
        let at = self.pos;
        let at_an_end = self.kind(i).is_virtual() || self.kind(i) == TokKind::Eof;
        let bare = (!self.at(TokKind::LBrace)).then_some(kw);
        let before = (0..self.pos)
        let before = match self.peek() {
        let before = self.pos_of(open).checked_sub(1).map(|j| self.kind(j));
        let before = || (0..i).rev().take_while(|&j| !self.kind(j).is_virtual());
        let begins = (0..self.pos)
        let begins = self.pos;
        let begun = (at..self.pos).any(|k| self.kind(k) == TokKind::Rw(Rw::Where));
        let below_a_block = self.open_blocks == 0 && !self.blocks.is_empty();
        let beside = if after { i + 1 } else { i - 1 };
        let beside_a_new_line = self.kind(beside) == TokKind::VSep;
        let binds = matches!(
        let block = self.block(kw, |p| p.decl())?;
        let block = self.block(kw, |p| p.stmt())?;
        let block = self.block_items(open, |p| p.decl())?;
        let body = self.block(where_kw, |p| p.decl())?;
        let body = self.block(where_kw, |p| p.decl())?;
        let body = self.expr()?;
        let body = self.expr()?;
        let body = self.expr()?;
        let body = self.expr()?;
        let body = self.expr()?;
        let close = (open..self.toks.len() - 1).find(|&j| {
        let close = bare.map_or(TokKind::RBrace, |_| TokKind::Eof);
        let close = self.close(open).map_err(|e| match self.peek() {
        let close = self.close(open)?;
        let close = self.close(open)?;
        let close = self.close(open)?;
        let close = self.close(open)?;
        let close = self.close(open)?;
        let close = self.close(open)?;
        let close = self.close(open)?;
        let cod = self.expr()?;
        let colon = (self.pos.checked_sub(1)).filter(|t| self.kind(*t) == TokKind::Rw(Rw::Colon));
        let colon = self.expect_rw(Rw::Colon)?;
        let colon = self.expect_rw(Rw::Colon)?;
        let colon = self.expect_rw(Rw::Colon)?;
        let cons = self.block(where_kw, |p| {
        let cst = &self.cst;
        let cst = &self.cst;
        let cuts = |j: usize| {
        let d = match self.peek() {
        let declared = |first: usize| {
        let DeclHead {
        let DeclHead {
        let dom = self.term_seq(first)?;
        let dot = &self.toks.toks[i];
        let dot = self.binder_dot(Wanted::DotAfterTheBoundDimension)?;
        let dot = self.binder_dot(Wanted::DotAfterTheDimensionBinder)?;
        let e = self.expected(Wanted::AnExpression);
        let e = self.expected(Wanted::ArrowAfterTheBinders);
        let e = self.expected(Wanted::Word { word: Rw::In });
        let e = self.expected_name(self.name_in(open, Wanted::NameOfAnImplicit));
        let e = self.expr()?;
        let e = self.expr()?;
        let e = self.finds(first_on_line, move |this| {
        let e = self.finds(self.pos, move |_| finding);
        let e = self.finds_in(self.pos, inside, move |_| finding);
        let elems = self.separated(TokKind::Comma, TokKind::RParen, |p| p.expr())?;
        let elems = self.separated(TokKind::Comma, TokKind::Rw(Rw::RBrack), |p| p.expr())?;
        let empty = [TokKind::Rw(Rw::Where), TokKind::VOpen, TokKind::VClose];
        let empty_parentheses = i > 0
        let ended = matches!(
        let ends = |k: &usize| {
        let ends = |k: TokKind| matches!(k, TokKind::Rw(Rw::Eq | Rw::In)) || k.is_virtual();
        let ends_in_a_comma = self.kind(last) == TokKind::Comma;
        let eq = (self.expect_rw(Rw::Eq))
        let eq = (self.expect_rw(Rw::Eq)).map_err(|e| self.noting_arguments_of_a_let(kw, e))?;
        let eq = self.bump();
        let field = self.label()?;
        let fields = Block {
        let fields = fields.into_iter().flatten().collect();
        let fields = self.separated(TokKind::Semi, TokKind::RBrace, |p| {
        let finding = Finding::ExpectedAndFound {
        let finding = Finding::GroupNotClosed {
        let finding = Finding::NumeralTooLargeFor {
        let finding = move |_: &Self| match beside_a_new_line {
        let first =
        let first = (before().last()).filter(|&first| first > 0 && !declared(first));
        let first = (begins..self.pos).find(|j| !mark(j))?;
        let first = antt_text::show::first_name(text(self.pos + 1));
        let first = first.map(|j| j + usize::from(imports(j)));
        let first = marks.remove(0);
        let first_on_line = (0..=self.pos)
        let goes_into = matches!(self.peek(), TokKind::ProjName | TokKind::Dot);
        let goes_on = self.kind(self.pos + 2) != TokKind::RParen && !self.is_a_sign(self.pos + 2);
        let group = self.bar_group(BarGroup::TheCases, |p| {
        let group = self.group(self.pos)?;
        let has = |w: Rw| marks.iter().any(|(_, m)| *m == w);
        let head = self.let_head()?;
        let here = std::mem::replace(&mut self.pos, from);
        let i = self.pos.min(self.toks.toks.len().saturating_sub(1));
        let imports = |j: usize| [self.text(j), self.text(j + 1)] == ["open", "import"];
        let in_a_term = || {
        let in_kw = self.bump();
        let in_kw = self.expect_rw(Rw::In)?;
        let inner = (marks.into_iter().rev()).fold(inner, |d, m| self.cst.push_decl(under(m, d)));
        let inner = match is_the_word_instances(self.src, self.toks, self.pos) {
        let inner = self.decl()?;
        let inner = self.decl()?;
        let inner = self.pos + 1;
        let innermost = self.group(inside - 1)?;
        let inside = match want {
        let instance = (self.at_the_mark_instance()).then(|| self.bump());
        let is_the_line = |d: &DeclId| cst.decl(*d).is_the_module_line();
        let it = self.item(ends)?;
        let items = self.items(items)?;
        let k = self.peek();
        let kind = |k: usize| self.toks.toks.get(self.pos + k).map(|it| it.kind);
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let kw = self.bump();
        let last = self.toks.len() - 1;
        let last = whole.close - 1;
        let leads = first.filter(|j| j + 1 == i && a_word).and_then(told);
        let level = match self.peek() {
        let levels = self.level_params()?;
        let levels = self.level_params()?;
        let levels = self.level_params()?;
        let levels = self.level_params()?;
        let lhs = match self.peek() {
        let lhs = self
        let lhs = self.cof_unary()?;
        let lhs = self.level_plus()?;
        let line = self.toks.toks[i].line;
        let line = self.toks.toks[self.pos].line;
        let line = |k: usize| self.toks.get(TokIx(k as u32)).line;
        let listed = |&j: &usize| match self.kind(j) {
        let mark = Mark::Instance;
        let mark = |j: &usize| matches!(self.kind(*j), TokKind::Rw(word) if word.is_a_mark());
        let may_rest = sign.is_none();
        let more = !self.text(begins).starts_with('[') && self.item_start();
        let mut after = whole.close + 1;
        let mut any = false;
        let mut bad = None;
        let mut below = (self.pos + 1..).take_while(|k| self.kind(*k) != TokKind::Eof);
        let mut binders = Vec::new();
        let mut binders = Vec::new();
        let mut closed = 0;
        let mut depth = 0;
        let mut depth = 0;
        let mut e = self.expected(match first {
        let mut e = self.expected(Wanted::TimesAfterTheSigmaBinder);
        let mut i = open + 1;
        let mut i = self.pos + 1;
        let mut i = self.pos + 1;
        let mut i = self.pos;
        let mut items = self.items(items)?;
        let mut items = vec![it];
        let mut items = Vec::new();
        let mut items = Vec::new();
        let mut items = Vec::new();
        let mut l = self.level_atom()?;
        let mut last = names[0];
        let mut lines = cst.file.iter().filter(|d| is_the_line(d));
        let mut marks: Vec<(TokIx, Rw)> = Vec::new();
        let mut message: crate::message::Message = msg.into();
        let mut n = 0;
        let mut names = vec![one(self)?];
        let mut names = Vec::new();
        let mut names = Vec::new();
        let mut names = Vec::new();
        let mut open = 0usize;
        let mut out = Vec::new();
        let mut parts = segments(self.src, self.toks.toks[self.pos].span);
        let mut shared: Option<std::sync::Arc<[TokIx]>> = None;
        let mut stack: Vec<(usize, GroupScan, u32)> = vec![(open, GroupScan::default(), 0)];
        let mut tele = Vec::new();
        let mut under = inner;
        let name = match self.peek() {
        let name = self.bump();
        let name = self.expect_name(Wanted::NameInInstanceBrackets)?;
        let name = self.expect_name(what)?;
        let name = self.pos_of(kw) + 1;
        let names =
        let names = (self.pos + 1..).take_while(|k| self.kind(*k) == TokKind::Name);
        let names = [Wanted::AFieldName, Wanted::AFieldOfTheRecord, Wanted::APath];
        let names = self.binder_names(true);
        let near = leads.or_else(|| told(i)).or_else(|| first.and_then(told));
        let near = self.pos.saturating_sub(3)..(self.pos + 2).min(self.toks.len());
        let next = self.kind(group.close + 1);
        let next = self.kind(i + 2);
        let next = self.kind(self.pos + 1);
        let next = self.kind(self.pos + 1);
        let next = self.pos + 1;
        let no_list = behind_one || self.kind(after).opens_bracket() || innermost.sign;
        let o = &self.toks.toks[self.pos_of(open)];
        let of_do = opener.is_some_and(|j| j > 0 && self.kind(j - 1) == TokKind::Rw(Rw::Do));
        let of_do = self.kind(self.pos_of(kw)) == TokKind::Rw(Rw::Do);
        let of_the_header = |d: &DeclId| {
        let on_line = (0..=i.min(self.toks.len() - 1))
        let one = |p: &mut Self| match p.peek() {
        let open = !context.is_empty() && self.kind(context.start) == TokKind::Rw(Rw::LBrack);
        let open = bare.unwrap_or_else(|| self.bump());
        let open = self.at(TokKind::LParen).then(|| self.bump());
        let open = self.bump();
        let open = self.bump();
        let open = self.bump();
        let open = self.bump();
        let open = self.bump();
        let open = self.bump();
        let open = self.expect(
        let open = self.expect(TokKind::LBrace, Wanted::BraceOfARecord)?;
        let open = self.expect(TokKind::LParen, Wanted::ALine)?;
        let open = self.expect(TokKind::VOpen, Wanted::StartOfTheFile)?;
        let opened = colon.and_then(|colon| (0..colon).rev().find(|t| !names(t)));
        let opener = (0..begins).rev().find(|&j| match self.kind(j) {
        let opens = (0..self.pos).rev().find(|&j| {
        let others = cst.file.iter().filter(|d| **d != line);
        let params = match again.is_empty() {
        let params = self
        let params = self.telescope(Rw::Where)?;
        let params = self.telescope(Rw::Where)?;
        let plainly = a_name || innermost.eq || innermost.forall;
        let rank = |w: Rw| ORDER.iter().position(|o| *o == w);
        let read = self.cof().map(|_| self.pos == to);
        let rest = cst.decls.iter().find_map(|d| match d {
        let same_line = self.toks.toks[self.pos].line == start_line;
        let scan = self.group(self.pos + 1)?;
        let scan = self.group(self.pos)?;
        let scan = self.group(self.pos)?;
        let scan = self.group(self.pos)?;
        let signature =
        let signs = |j: usize, more: &[Rw]| matches!(self.kind(j), TokKind::Rw(sign) if [Rw::Arrow, Rw::Times].contains(&sign) || more.contains(&sign));
        let slip = match (before, self.kind(self.pos_of(open)), self.peek()) {
        let slip = self.slip_of_a_typed_group();
        let slip = |first: usize| {
        let Some(&line) = lines.next() else {
        let span = |k: usize| self.toks.toks[k].span;
        let start = self.pos;
        let start = self.pos;
        let t = self.ix();
        let takes_them = |d: &DeclId| {
        let text = |k: usize| self.toks.text(self.src, TokIx(k as u32));
        let third = self.pos + 2;
        let tight =
        let tight = on_line
        let told = |j: usize| way(self.text(j)).filter(|_| !antts(j)).map(|_| j);
        let took_the_names = (start..self.pos)
        let touch = |a: usize, b: usize| self.toks.toks[a].span.end == self.toks.toks[b].span.start;
        let two_braces = self.at_a_second_brace() && !names.contains(&what);
        let ty = if self.at_rw(Rw::Colon) {
        let ty = self.expr()?;
        let ty = self.expr()?;
        let ty = self.expr()?;
        let typed = opened.is_some_and(|t| {
        let typed = self.pos > 0 && self.kind(self.pos - 1) == TokKind::RParen;
        let under = |(kw, word): (TokIx, Rw), inner: DeclId| Decl::Marked {
        let underscore = Some(self.bump());
        let use_kw = self.expect(TokKind::Rw(Rw::Use), Wanted::TheListOfAnOpen)?;
        let use_kw = self.expect(TokKind::Rw(Rw::Use), Wanted::WhatAnOpenedFieldBrings)?;
        let use_tree::Read { tree, below, from } = use_tree::read(self, from)?;
        let using = self.list_of_an_open(use_kw)?;
        let val = self.expr()?;
        let val = self.expr()?;
        let value = self.expr()?;
        let want = self.kind(self.pos_of(open)).closer().expect("an opener");
        let wh = if self.at_rw(Rw::Where) {
        let where_kw = self
        let where_kw = self.expect_rw(Rw::Where)?;
        let where_kw = self.expect_rw(Rw::Where)?;
        let whole = self.group(self.pos)?;
        let word =
        let word = (i..).find(ends).expect("a text ends");
        let written = match empty_parentheses {
        loop {
        loop {
        loop {
        loop {
        loop {
        loop {
        match (eq, colon) {
        match (self.kind(self.pos_of(kw)), self.peek()) {
        match (self.pos > start).then(|| self.kind(self.pos - 1)) {
        match above {
        match bare {
        match before {
        match before.last().is_some_and(slip) {
        match block.items.last() {
        match ends_in_a_comma {
        match k {
        match kind(k) {
        match matches!(self.peek(), TokKind::Semi | TokKind::Comma) {
        match rest.filter(|_| cst.file.iter().any(takes_them)) {
        match self.at_rw(Rw::As) {
        match self.is_a_dot_before_a_brace(self.pos) {
        match self.kind(after) {
        match self.kind(at) == TokKind::LBrace && line(at) < line(at + 1) && !begun {
        match self.kind(i) {
        match self.kind(self.pos) {
        match self.kind(self.pos_of(open)) {
        match self.kind(self.pos_of(open)) {
        match self.kind(self.pos_of(open)) {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.peek() {
        match self.pos == name + 1
        match self.slip_of_a_typed_group().filter(|_| typed) {
        match slip {
        match slip {
        match two_braces {
        matches!(
        matches!(
        matches!(self.kind(i), TokKind::Name | TokKind::QName)
        matches!(self.kind(i), TokKind::Numeral(_) | TokKind::BigNumeral)
        matches!(self.kind(i), TokKind::Rw(Rw::Use | Rw::From | Rw::Mod))
        matches!(self.peek(), TokKind::ProjName | TokKind::ProjNum(_))
        matches!(self.peek(), TokKind::VSep | TokKind::VClose | TokKind::Eof)
        msg: impl Into<crate::message::Message>,
        mut item: impl FnMut(&mut Self) -> PResult<T>,
        mut one: impl FnMut(&mut Self) -> PResult<T>,
        mut one: impl FnMut(&mut Self) -> PResult<T>,
        mut sign: Option<Rw>,
        n > 0 && self.kind(i) == TokKind::Rw(Rw::Colon)
        names
        near.or_else(|| {
        Ok(!group.is_a_list(self.pos) || !matches!(next, TokKind::Rw(Rw::As | Rw::LBrack)))
        Ok(!scan.colon && !scan.eq && self.kind(scan.close + 1) == TokKind::Rw(Rw::Colon))
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((kw, lhs, ty, eq, val))
        Ok((kw, open, fields, close))
        Ok((kw, open, sign, fields, close))
        Ok((open, elems, close))
        Ok((open, items, close))
        Ok((open, sign, fields, close))
        Ok(any)
        Ok(block)
        Ok(DataDecl {
        Ok(Decl::Bundle {
        Ok(Decl::Def { lhs, eq, body, wh })
        Ok(Decl::Marked { kw, mark, inner })
        Ok(Decl::Module {
        Ok(Decl::Module {
        Ok(Decl::Module {
        Ok(Decl::Sig {
        Ok(DeclHead {
        Ok(e)
        Ok(Fixity {
        Ok(Item::Elim {
        Ok(Item::List { open, elems, close })
        Ok(Item::NamedArg {
        Ok(Item::RecordUpdate {
        Ok(items)
        Ok(l)
        Ok(lhs)
        Ok(lhs)
        Ok(Line {
        Ok(match instance {
        Ok(match self.peek() {
        Ok(OpenDecl { kw, value, using })
        Ok(out)
        Ok(RecordDecl {
        Ok(self.at_tail() && self.tail_end != self.pos)
        Ok(self.cst.push_decl(d))
        Ok(self.cst.push_expr(Expr::Lam {
        Ok(self.cst.push_expr(Expr::Let {
        Ok(self.cst.push_expr(Expr::Pi {
        Ok(self.cst.push_expr(Expr::Seq(items)))
        Ok(self.cst.push_expr(Expr::Seq(items)))
        Ok(self.cst.push_expr(Expr::Seq(items)))
        Ok(self.cst.push_expr(Expr::Unfold {
        Ok(self.kind(after) == TokKind::Rw(Rw::Colon))
        Ok(Some(LevelParams {
        Ok(Some(match self.peek() {
        Ok(Stmt::Expr(e))
        Ok(Sys { open, faces, close })
        Ok(tele)
        Ok(true)
        Ok(Tubes { open, tubes, close })
        Ok(TypedBinder {
        Ok(under(first, inner))
        Ok(UseDecl {
        Ok(UsingList {
        open += i32::from(kind(k) == LParen) - i32::from(kind(k) == RParen);
        open <= 0 || kind(k) == Eof
        open_blocks: 0,
        open_blocks: 0,
        open_blocks: 0,
        open_blocks: 0,
        pos: 0,
        pos: 0,
        pos: 0,
        pos: 0,
        read.or_else(|no| match no.kind {
        return Err(p.expected(Wanted::APath));
        return Err(p.expected(Wanted::ATerm));
        return Err(p.expected(Wanted::EndOfTheTerm));
        return Err(p.expected(Wanted::EndOfTheUseLine));
        return Err(p.expected(Wanted::EndOfTheUseLine));
        return Err(p.expected(Wanted::FirstWordOfAnImportLine));
        return false;
        return false;
        return false;
        return kind(at - 1) == TokKind::Rw(Rw::Pub) && at > 1 && kind(at - 2).is_virtual();
        return None;
        sections: (0, false),
        sections: (0, false),
        sections: (0, false),
        sections: (0, false),
        self.a_named_block_at(at) && !self.the_files_line_at(at)
        self.at(TokKind::LBrace) && self.pos > 0 && self.kind(self.pos - 1) == TokKind::LBrace
        self.at(TokKind::Name) && is_the_mark_instance(self.src, self.toks, self.pos)
        self.at_a_line_that_applies_a_module()
        self.at_name_text("[]")
        self.at_rw(Rw::Record)
        self.atom()
        self.atom()
        self.atom_that(false)
        self.block(where_kw, |p| {
        self.block_items(kw, item)
        self.blocks
        self.bump();
        self.cst.file = block.items;
        self.cst.file = header;
        self.err_in(i, 0..0, msg)
        self.expect(TokKind::Rw(r), Wanted::Word { word: r })
        self.expect(TokKind::VOpen, Wanted::ABlock)?;
        self.finds(i, finding)
        self.finds(self.pos, move |_| finding)
        self.header &= !nested;
        self.header &= self.header_line_ahead() && (!below_a_block || self.a_named_block_ahead());
        self.item_start_at(self.pos)
        self.kind(i) == TokKind::Name && matches!(self.text(i), "∧" | "∨")
        self.kind(i) == TokKind::Name && self.text(i) == "←"
        self.kind(i) == TokKind::Rw(Rw::Mod)
        self.kind(self.pos)
        self.let_in(head)
        self.lines_alone_beside_two_dots()?;
        self.lines_of_a_block(from, false)?;
        self.mapsto || self.close == open + 1
        self.no_other_arrow(e)?;
        self.noting_a_slip(Slip::InEndsAStatement, e)
        self.open_blocks += 1;
        self.open_blocks -= 1;
        self.peek() == k
        self.peek() == TokKind::Name && self.text(self.pos) == s
        self.peek() == TokKind::Rw(r)
        self.pos += 1;
        self.pos = here;
        self.pos == open + 2
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.probe()?;
        self.sections.0 += 1;
        self.sections.0 -= 1;
        self.sections.1 |= self.lines_of_a_block(from, true)?;
        self.separated(TokKind::Comma, close, |p| {
        self.tail_end = self.pos;
        self.toks.toks.get(i).map_or(TokKind::Eof, |t| t.kind)
        self.toks.toks[i].span.text(self.src)
        self.under_the_module_line()?;
        self.with_its_projections(it)
        sep: TokKind,
        Some(u64::from(self.toks.get(TokIx(at as u32)).line) + 1)
        src,
        src,
        src,
        src,
        stack,
        stack,
        stack,
        stack,
        SyntaxError::parse(self.toks.toks[i].span, message)
        SyntaxError::too_deep(self.toks.toks[i].span, self.stack.bytes())
        t
        tail_end: usize::MAX,
        tail_end: usize::MAX,
        tail_end: usize::MAX,
        tail_end: usize::MAX,
        TokIx(self.base + self.pos as u32)
        toks,
        toks,
        toks,
        toks,
        tree,
        under: &mut Vec<TokIx>,
        use crate::habits::{way, way_of_an_opener};
        what: BarGroup,
        while !self.at(close) {
        while !self.at_rw(stop) {
        while (self.at(TokKind::Name) && !self.at_name_text("≥")) || self.at(TokKind::LParen) {
        while a_name(self) {
        while let Decl::Marked { inner, .. } = self.cst.decl(under) {
        while let TokKind::Rw(word) = self.peek()
        while matches!(self.kind(i), TokKind::Name | TokKind::Rw(Rw::Underscore)) {
        while matches!(self.kind(i), TokKind::Rw(Rw::Pub | Rw::Unfoldable)) {
        while matches!(self.peek(), TokKind::Name | TokKind::QName) {
        while self.at(TokKind::Name) {
        while self.at(TokKind::Name) || (blanks && self.at_rw(Rw::Underscore)) {
        while self.at_a_projection() {
        while self.at_name_text("+") {
        while self.at_rw(Rw::Bar) {
        while self.item_start() {
        while self.kind(inside) == TokKind::LParen && self.group(inside)?.close + 1 == close {
        {
        {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.decl_head(Wanted::NameOfADataType)?;
        } = self.decl_head(Wanted::NameOfARecord)?;
        } else if !self.at_rw(Rw::RBrack) {
        } else if bare.is_none() && self.at(TokKind::RBrace) {
        } else if matches!(self.peek(), TokKind::Name | TokKind::QName | TokKind::Comma) {
        } else if scan.eq || scan.forall {
        } else if self.header && self.kind(i) == TokKind::Rw(Rw::Mod) && self.the_files_line_at(i) {
        } else {
        } else {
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
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }))
        }))
        }))
        }))
        }))
        }))
        });
        });
        });
        });
        });
        });
        });
        });
        })?;
        })?;
        })?;
        })?;
        })?;
        })?;
        })?;
        })?;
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
    #[allow(clippy::type_complexity)]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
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
    #[inline]
    )
    ) -> PResult<(TokIx, Option<Rw>, Vec<RecField>, TokIx)> {
    ) -> PResult<(TokIx, TokIx)> {
    ) -> PResult<(TokIx, Vec<T>, TokIx)> {
    ) -> PResult<Block<T>> {
    ) -> PResult<Block<T>> {
    ) -> PResult<Vec<T>> {
    ) -> SyntaxError {
    // ------------------------------------------------------------------ binders
    // ------------------------------------------------------------------ blocks and declarations
    // ------------------------------------------------------------------ cofibrations, levels
    // ------------------------------------------------------------------ expressions
    // ------------------------------------------------------------------ token access
    // TODO: levels for a module in a host's text, whose level parameters have no name here
    /// (docs/packaging.md §1.1). Only there do such lines stand
    /// (spec §4.12; D3: no `data`/`record` there).
    /// [`Parser::expected`] where what is expected is a NAME that may be written escaped (so not
    /// [`Self::atom`]; `ends`: nothing of the form that takes it, or of a form around that, comes
    /// [`Self::block_items`]'s refusal of the current token, which neither parts two items nor ends the block. `start_line`: where the item
    /// [`Self::close`]'s refusal, with the hint for what stands where the closer is wanted. (Out of line: `close`'s callers go as deep as the
    /// [`Self::record_braces`] where a pattern stands: `record { x = p; y = q }`.
    /// [`Self::tail`].)
    /// [`Self::written_so_elsewhere`] already. (Out of line: its callers stand between two calls of `expr`, whose frames are to stay small.)
    /// [`UseDecl::applied`] of the line that is being read
    /// `( Name+ :` — the start of a typed binder (names may be `_`).
    /// `(`, `{` or `⦃`, then names among which a reserved word stands, then `:` — a typed binder but
    /// `(e , e , …)` with at least two components (a trailing comma allowed).
    /// `(i. A)`
    /// `(x y : A)` — the caller has checked `typed_binder_ahead`.
    /// `:` or `=` stands outside brackets is a name that the text declares. The way back ends at an `=`, before which a clause's own
    /// `[ e , … ]` (a trailing comma allowed).
    /// `[ |? x (| x)* ]` or `[ ]`.
    /// `as x` behind the label of a field of a record type, if it is next.
    /// `blanks`: `_` counts as a name.
    /// `do` and its block (§2.3 "`do`"). (Never inlined: see [`Self::tail`].)
    /// `e`, a refusal in the head of the `data` or `record` declaration that began with `kw`, with the hint if a `data`'s head stops at `=` or `where`.
    /// `e`, a refusal that the parser makes at the current token, with the hint for `slip`, unless it has a hint of
    /// `e`, the refusal of a reserved word where a λ's binder is wanted, with the hint if the word is `where`.
    /// `e`, the refusal of the left side of a clause that begins at `start`, with the hint on copatterns if it stands at a projection.
    /// `e`, the refusal of what stands where a λ's binder is to close, with the hint if it began with `⦃`. (A brace's: [`Self::not_closed`].)
    /// `e`, the refusal where the `=` of the `let` at `kw` is wanted, with a hint if items stand between the name and an `=`: on the colon if the name ends in one, else on functions.
    /// `e`, the refusal where the brace of `{x = e}` is to close, with the hint if a `;` or a `,` stands there.
    /// `e`, unless it lies in the first line of a named block, and that breaks off behind a brace at `at`.
    /// `e`, with the hint if several names, with or without commas, and then a `:` stand from `start` on, or if a comma has cut an operator's name.
    /// `e`, with the hint on `instance` if the item in hand begins with that word, and it stands alone on its line or the item stops at a `where` or a name.
    /// `Eof` past the last token.
    /// `Err` of [`Self::too_deep`], as a [`PResult`] of any type, so that the caller's frame needs no slot for the error.
    /// `f {ℓ̄}? : A` — the level parameters after the name, before the colon, as on `data`,
    /// `in e`, after `head`. (Always inlined, so that a nest of `let`s pays for no frame of it: see
    /// `instance`, the other marks, and a signature.
    /// `let as = …`: the error says so, rather than whatever the word's own grammar would make
    /// `let lhs (: A)? = e`: a `let` up to its `in`, and the whole of a `do` block's.
    /// `mod X {ℓ̄} Γ where` and its body.
    /// `open f use *` or `open f use` and a list, in a record's body, from the word `open` on. `above`: the item before it, which must be the field `f`.
    /// `open t use` and a list (docs/surface-syntax.md §2.2 "record", open; `cst::OpenDecl`).
    /// `record r { f = e; … }`. The value is one token, or one bracket group with its projections, which is how the layout pass knows the braces (its rule (6)).
    /// `record { … }`: the word, the brace, the sign of its fields (`=` or `:`; none if it has no field), the fields, the closing brace.
    /// `record {}`, `record { ..` or `record { x =`, with which a clause of an operator may begin.
    /// `record` and `module` heads and in the core text format: they are schematic parameters of
    /// `ResourceLimit` error at the current token. One compare on the hot path.
    /// `start`, if the `;` before that field ended a `do` block: what stands there may have been
    /// `unfold g h in e` (§4.15): names as on an `unfolding` line, and a body that reaches as far right as a `let`'s.
    /// `use (a.b`, `use a.b t` or `from a.b t`.
    /// `use tree` or `from a.b use list` (docs/packaging.md §1; `cst::UseDecl`).
    /// `VOpen` itself for the file).
    /// `{a [as b], f.a, f.{…}, …}`, under the fields `under`: its two braces. With no braces, behind the `use` at `bare`: that word and the last token.
    /// `{ℓ ℓ'}`: a brace group holding only names — after a data type's, record's, module's or
    /// `λ` ([`Self::last_atom`]).
    /// `∧` or `∨`
    /// `⦃x = e⦄` or `⦃x⦄`
    /// a `:` not belonging to a `let`
    /// A declaration inside a `where` block: fixities, `open` lines, signatures and definitions only
    /// A declaration with `unfoldable`, `abbrev`, `axiom` or `pub` in front of it; the parser stands at the first of them.
    /// A file with a line `use (a.b ..)` has no names for its parameters, so nothing in it may take them.
    /// A label in the braces of `record { … }`: a name, or a numeral in plain digits, `0`, `12`. (A number has one spelling as a label, as in core text.)
    /// A layout keyword was just consumed as `kw`; parse its block.
    /// A reserved word where a binder's name must stand — `(com : A)`, `{in : A}`, `λ coe.`,
    /// a λ whose dot is still to come
    /// Adds a note to `e`, an error in the pattern that began at token `start`, if a reserved word in
    /// Adds a note to `e`, the refusal of the name or the `=` of the record field that begins at token
    /// after it.
    /// also says how to write it as a name.
    /// an `=` not belonging to a `let`
    /// An error at token `i`. When a name on that line, or among `context`, looks like a bracket
    /// an operator on a fixity line): for a reserved word found there, the error
    /// And when a name before it has a part that is not a name, say that ([`bad_part_near`]).
    /// And when what stands there is written so in another language, say antt's way ([`Self::written_so_elsewhere`]).
    /// At `unfolding`: whether `K =` follows.
    /// At the top level of a statement `←` is the statement's arrow and nothing else: `e`, which is
    /// before a `→`, with nothing but bracket groups between; and as a binder's whole type, `(p : [ x ])`.
    /// before it began.
    /// Binders up to (not including) the token `stop`.
    /// Close the group opened at token `open`: the closer must be next.
    /// declaration: right of a `=`, a term with its type; with neither a `:` nor a `=` outside brackets before it, a binder before the
    /// definition's name. A brace group with `:` or `=` inside is not one.
    /// every level of a nested term pays for the frames between two calls of [`Self::expr`], so
    /// for each opener token already scanned, what its group holds (`group` fills it)
    /// for that word: its error (else `None`, and the group parses as whatever it is).
    /// form's last argument stands, it needs no parentheses. It reaches as far right as it can; a `do`, to the end of its block.
    /// Holds the `use` lines among the declarations since there were `from`, or the `plain` ones, to what a block may have. Whether one applies nothing.
    /// holds. The first request for a group scans to its closer once, recording every group
    /// how many `mod _` blocks are open, and whether one has had a line that applies nothing
    /// how many of them are open
    /// If `e` is a `do` block that a line further left has ended, and a name begins that line: reads the items from there on. Whether a tail follows them.
    /// Is a `λ`, a `let`, an `unfold` or a `do` next? After the items of a term's sequence, or where a keyword
    /// Is a signature's head next — `Name :` or `Name {ℓ̄} :` (a brace group of bare names, then
    /// Is the name `←` at token `i`? It is reserved nowhere; a statement reads it as its arrow.
    /// it is a binder as antt has them, and in a case's pattern it is neither. (Out of line, as [`Self::noting_a_slip`] is.)
    /// it is the mistake the free-standing `[ | ]` design expects (Q8 of the surface page).
    /// it may have been meant as a name: the word where reading stopped (`f as bs = as`), or the one
    /// it) does not meet a statement.
    /// Items of a layout block whose `VOpen` has been consumed (`kw` is the keyword, or the
    /// larger frames there mean that less deeply nested text runs out of stack.)
    /// Makes the file's declarations the body of its `module` line, if it has one, and puts that line behind the others of the header.
    /// meant for a statement of the block, so the note says whose the `;` is.
    /// nested inside on the way, so each token is scanned once per outermost group.
    /// Never `let`, `λ`, `where`, `Type`, `𝕀`, `𝔽` (far more often themselves). Not where `e` shows the escape already or calls the word a part of a name.
    /// Of square brackets where no binder stands: a list `[ a, b ]`.
    /// Of square brackets: a system `[ φ ↦ u | … ]` or the empty system `[ ]`.
    /// of the grammar (see [`parse`])
    /// of what follows (`com` applied to `:`, say). (Out of line: it is asked where a binder is read, in functions that recurse as deep as the text nests, and its result, an error or none, is as wide as an error.)
    /// once, on the line of what they mark. `axiom` says that there is no body, so it stands beside neither of the first two, and in front of a
    /// One binder of a λ, if one is next.
    /// One item wrapped as a one-item sequence: the "atom" arguments of keyword forms.
    /// One item. `ends`: it may be the last of its sequence, so that a keyword form may end in a
    /// One of the two dimensions of the form that the reserved word at `form` begins.
    /// One statement of a `do` block: `b ← e`, `let lhs (: A)? = e`, or an expression.
    /// One Π/telescope binder if one is next: `(x : A)`, `{x : A}`, `⦃x : A⦄`, `[ φ ]`.
    /// probed by `expr`, `item`, `decl`, `cof_unary` and `level` — between them on every cycle
    /// Reads a name on a line of the header, or a path if `dotted`. Refuses a dotted name that begins `package`: that word stands only right behind `use`, where the lexer has taken it off the token.
    /// Reads the dot that ends a binder, and refuses one with a brace right after it.
    /// Refuse to descend further when the thread's stack is past its budget: the located
    /// Refuses the projection just read unless it touches the item `before` it, and that is a term in parentheses, a use of a plug-in's syntax or a projection.
    /// Right behind `elim`: whether a `[` is next that opens the cases. A list is the scrutinee if motives or cases follow.
    /// signature alone.
    /// signature's colon, or, in a statement of a `do` block, which has no signature, a term with its type again. In a signature's type
    /// text is nested, and what a refusal needs is to be in no frame of theirs.)
    /// that took the names and `_` before a sign that ends a pattern for its arguments (`f com W = W`).
    /// The application sequence of a pattern (a clause's left side, a case's): no `λ` or `let` ends it.
    /// The application sequence of a term.
    /// The atom that `it` begins: `it`, and the projections behind it.
    /// The braces of [`Self::record_braces`]. `sign`: the sign of the fields, if it is known; otherwise the first field tells a type from a value, and the others follow it.
    /// The bracket group opening at `open`: where it closes and what punctuation its top level
    /// The cap of `hcom`/`com`: an atom, and not the tube list come early.
    /// the colon)?
    /// The common head of `data` and `record`: `kw Name {ℓ̄}? params : type where`.
    /// the declaration, not binders of the type.
    /// The declarations of a `mutual` block: at least one.
    /// The error for the `;` at token `i` of a `do` block, which on one side (`after` it, or before
    /// The error for the numeral at the current token, too large for `u32`, where `what` is wanted.
    /// the file's header is not over: so far every declaration was a `use`, `mod` or `module` line
    /// the form itself stands last there: not if it is an earlier argument of another form.
    /// The items already read, then items until a structure token: at least one in all.
    /// The kind of the first token from here on that `ends`, and of the one after it.
    /// The last argument of a keyword form: an atom, or what may end a sequence (`coe r s (i. A) λ x. e`),
    /// The line of a named block further down that is spelled as the path which is next begins.
    /// The list after the `use` of an `open` line.
    /// The marks come in that one order (what is said of the body first, and `pub` next to the name), each at most
    /// The name `[]` standing where a case list should begin (nothing item-like after it): the
    /// The name that is wanted inside the brackets that `open` opens: `in_braces`, if they are braces.
    /// the named blocks so far
    /// The parser stands at the second brace of `{{`.
    /// The place in `toks` of a token that the tree names.
    /// The refusal of a `let`'s binding with no `in` after it, with the hint if a second binding or a type stands there.
    /// The refusal of a `{` or `⦃` among a λ's binders with no name after it. A brace gets a hint.
    /// The refusal of a binder `(x : A)` in the middle of an expression with no `×` after it, with the hint for what it may have been meant for.
    /// The refusal of binders with no `→` after them, with the hint for what the last group may have been meant for.
    /// The refusal of the `in` at hand, after which the next statement of a `do` block begins.
    /// The refusal of what is no binder of a λ, at its `first` or a later place, with the hint if that is `()`.
    /// the rest of one, has none.
    /// The token whose text, around an error at token `i`, says something in the manner of another language, of which [`crate::habits::way`] has antt's way. Looks at
    /// the token, then the declaration's first token (that first, if the token is the word right after it), then back through the declaration for an opener. A first token after which a
    /// two names and a dot that is no λ's, as in `∀ i. φ`
    /// user meant the empty list `[ ]`.
    /// variables stand, and an opener with which the declaration breaks off has opened nothing.
    /// What a group `(e : A)`, after which the parser stops at the current token, may have been meant for, by where it stands in its
    /// What ends a term's sequence, or a `do` block inside it. (This function is never inlined and [`Self::items`] always is:
    /// what the tree's token numbers are ahead of places in `toks` ([`parse_term`]; 0 for a file)
    /// where the last λ, `let` or `do` that ended a sequence ended itself (a place in `toks`)
    /// Whether `((p , q) : A)` or `(record { … } : A)` is next: a `(`, then a tuple or a `record`'s braces, then a `:`.
    /// Whether `mod M {ℓ̄} Γ where` begins at `i`, at the top level and with nothing indented below it: the file is its body.
    /// Whether `∀ i.`, by whatever name, begins at token `i`.
    /// Whether a dot follows `path`, the token just read. A space on either side of the dot is refused.
    /// Whether a line of the header is next: `use`, `from`, `mod X` or `mod X where`, perhaps after marks, or `module` and a bracket.
    /// Whether the `[` at hand opens a list, where a binder may stand. `[ x ]`, `[ (x) ]` and `[ x ∧ y ]` may hold a cofibration, and do in three places: behind another binder (`behind_one`);
    /// Whether the `use` that is next may stand below the header: it applies a module, stands in a named block, begins at one, or lists items in a `mod _` block.
    /// Whether the group that opens at `open` is `(0 : A)` where a binder can stand: behind no term, and before a `→` or a `×`. The parser stands at its colon.
    /// Whether the tokens from `from` up to `to` are a cofibration's.
    /// Whether token `i` is a dot with a brace right after it. Only a `use` line and the list of an `open` line take one.
    /// which then ends the sequence that the form stands in. So `ends` says whether
    /// written tight against its contents (`[i = 0 ↦ a]` lexes `[i` and `a]` as names), say so:
    AfterTheLastStatement, BarGroup, Finding, MarksBefore, Note, NumeralReadAs, Wanted,
    applied: Option<crate::cst::Applied>,
    base: u32,
    base: u32,
    before.is_virtual() || matches!(before, TokKind::Rw(word) if word.is_a_mark())
    blocks: crate::hash::TextSet<&'a str>,
    close: usize,
    colon: bool,
    colon: TokIx,
    comma: bool,
    cst: Cst,
    eq: bool,
    fn a_hole_since(&self, start: usize) -> Option<usize> {
    fn a_line_among_declarations(&self) -> bool {
    fn a_named_block_ahead(&self) -> bool {
    fn a_named_block_at(&self, i: usize) -> bool {
    fn a_projection_may_follow(&self, before: Option<&Item>) -> PResult<()> {
    fn a_reserved_word_after_a_lambda(&self, e: SyntaxError) -> SyntaxError {
    fn annotated_pattern_ahead(&mut self) -> PResult<bool> {
    fn argument(&mut self, form: usize) -> PResult<ExprId> {
    fn arrow_at(&self, i: usize) -> bool {
    fn at(&self, k: TokKind) -> bool {
    fn at_a_bundle(&self) -> bool {
    fn at_a_line_that_applies_a_module(&self) -> bool {
    fn at_a_list(&mut self, behind_one: bool) -> PResult<bool> {
    fn at_a_projection(&self) -> bool {
    fn at_a_records_pattern(&self) -> bool {
    fn at_a_second_brace(&self) -> bool {
    fn at_a_tight_dot(&self, path: TokIx) -> PResult<bool> {
    fn at_bare_brackets_name(&self) -> bool {
    fn at_name_text(&self, s: &str) -> bool {
    fn at_rw(&self, r: Rw) -> bool {
    fn at_tail(&self) -> bool {
    fn at_the_cases(&mut self) -> PResult<bool> {
    fn at_the_end_of_an_item(&self) -> bool {
    fn at_the_mark_instance(&self) -> bool {
    fn at_the_mark_pattern(&self) -> bool {
    fn atom(&mut self) -> PResult<ExprId> {
    fn atom_that(&mut self, ends: bool) -> PResult<ExprId> {
    fn bar_group<T>(
    fn binder(&mut self) -> PResult<Option<Binder>> {
    fn binder_dot(&mut self, what: Wanted) -> PResult<TokIx> {
    fn binder_names(&mut self, blanks: bool) -> Vec<TokIx> {
    fn binds_a_dimension(&self, i: usize) -> bool {
    fn binds_a_number(&self, open: usize) -> bool {
    fn block<T>(
    fn block_below(&self) -> Option<u64> {
    fn block_items<T>(
    fn brace_item(&mut self) -> PResult<Item> {
    fn braces_of_fields(
    fn bump(&mut self) -> TokIx {
    fn bundle(&mut self) -> PResult<Decl> {
    fn cannot_go_on(&self, of_do: bool, start_line: u32) -> SyntaxError {
    fn cap(&mut self, kw: Rw) -> PResult<ExprId> {
    fn close(&mut self, open: TokIx) -> PResult<TokIx> {
    fn cof(&mut self) -> PResult<Cof> {
    fn cof_unary(&mut self) -> PResult<Cof> {
    fn data(&mut self) -> PResult<DataDecl> {
    fn decl(&mut self) -> PResult<DeclId> {
    fn decl_head(&mut self, what: Wanted) -> PResult<DeclHead> {
    fn def(&mut self) -> PResult<Decl> {
    fn dim(&mut self) -> PResult<Dim> {
    fn do_(&mut self) -> PResult<ExprId> {
    fn elim(&mut self) -> PResult<Item> {
    fn err(&self, i: usize, msg: impl Into<crate::message::Message>) -> SyntaxError {
    fn err_in(
    fn expect(&mut self, k: TokKind, what: Wanted) -> PResult<TokIx> {
    fn expect_name(&mut self, what: Wanted) -> PResult<TokIx> {
    fn expect_rw(&mut self, r: Rw) -> PResult<TokIx> {
    fn expected(&self, what: Wanted) -> SyntaxError {
    fn expected_name(&self, what: Wanted) -> SyntaxError {
    fn expr(&mut self) -> PResult<ExprId> {
    fn field_alias(&mut self) -> PResult<Option<(TokIx, TokIx)>> {
    fn field_open(&mut self, public: Option<TokIx>, above: Option<&mut FieldDecl>) -> PResult<()> {
    fn fields_to_open(
    fn file(&mut self) -> PResult<()> {
    fn fixity(&mut self) -> PResult<Fixity> {
    fn goes_on_behind(&mut self, e: ExprId, items: &mut Vec<Item>) -> PResult<bool> {
    fn group(&mut self, open: usize) -> PResult<GroupScan> {
    fn header_line_ahead(&self) -> bool {
    fn in_a_head(&self, kw: TokIx, e: SyntaxError) -> SyntaxError {
    fn in_a_lambdas_brackets(&self, open: TokIx, e: SyntaxError) -> SyntaxError {
    fn in_ends_a_statement(&mut self) -> SyntaxError {
    fn instance(&mut self) -> PResult<Decl> {
    fn instance_item(&mut self) -> PResult<Item> {
    fn is_a_dot_before_a_brace(&self, i: usize) -> bool {
    fn is_a_list(&self, open: usize) -> bool {
    fn is_a_number(&self, i: usize) -> bool {
    fn is_a_sign(&self, i: usize) -> bool {
    fn is_a_system(&self, open: usize) -> bool {
    fn item(&mut self, ends: bool) -> PResult<Item> {
    fn item_start(&self) -> bool {
    fn item_start_at(&self, i: usize) -> bool {
    fn items(&mut self, mut items: Vec<Item>) -> PResult<Vec<Item>> {
    fn ix(&self) -> TokIx {
    fn kind(&self, i: usize) -> TokKind {
    fn label(&mut self) -> PResult<TokIx> {
    fn lam(&mut self) -> PResult<ExprId> {
    fn lam_binder(&mut self) -> PResult<Option<LamBinder>> {
    fn last_atom(&mut self, ends: bool) -> PResult<ExprId> {
    fn let_(&mut self) -> PResult<ExprId> {
    fn let_head(&mut self) -> PResult<LetHead> {
    fn let_in(&mut self, (kw, lhs, ty, eq, val): LetHead) -> PResult<ExprId> {
    fn level(&mut self) -> PResult<Level> {
    fn level_atom(&mut self) -> PResult<Level> {
    fn level_params(&mut self) -> PResult<Option<LevelParams>> {
    fn level_plus(&mut self) -> PResult<Level> {
    fn line(&mut self) -> PResult<Line> {
    fn lines_alone_beside_two_dots(&self) -> PResult<()> {
    fn lines_of_a_block(&mut self, from: usize, plain: bool) -> PResult<bool> {
    fn list(&mut self) -> PResult<Item> {
    fn list_of_an_open(&mut self, kw: TokIx) -> PResult<UsingList> {
    fn lone_semi(&self, i: usize, after: bool) -> SyntaxError {
    fn marked(&mut self) -> PResult<Decl> {
    fn module(&mut self) -> PResult<Decl> {
    fn name_in(&self, open: TokIx, in_braces: Wanted) -> Wanted {
    fn name_in_the_header(&mut self, what: Wanted, dotted: bool) -> PResult<TokIx> {
    fn named_block(&mut self) -> PResult<Decl> {
    fn next_that(&self, ends: impl Fn(TokKind) -> bool) -> (TokKind, TokKind) {
    fn no_arrow_after_the_binders(&self) -> SyntaxError {
    fn no_in_after_a_let(&self) -> SyntaxError {
    fn no_lambda_binder(&self, first: bool) -> SyntaxError {
    fn no_name_in_a_lambdas_brackets(&self, open: TokIx) -> SyntaxError {
    fn no_other_arrow(&self, e: ExprId) -> PResult<()> {
    fn no_times_after_the_binder(&self) -> SyntaxError {
    fn nonempty_block(&mut self, kw: TokIx) -> PResult<Block<DeclId>> {
    fn not_closed(&self, open: TokIx, want: TokKind) -> SyntaxError {
    fn noting_a_block_before(&self, start: usize, mut e: SyntaxError) -> SyntaxError {
    fn noting_a_copattern(&self, start: usize, e: SyntaxError) -> SyntaxError {
    fn noting_a_reserved_word(&self, start: usize, mut e: SyntaxError) -> SyntaxError {
    fn noting_a_slip(&self, slip: Slip, mut e: SyntaxError) -> SyntaxError {
    fn noting_an_instance(&self, e: SyntaxError) -> SyntaxError {
    fn noting_arguments_of_a_let(&self, kw: TokIx, e: SyntaxError) -> SyntaxError {
    fn noting_several_in_a_brace(&self, e: SyntaxError) -> SyntaxError {
    fn noting_several_names(&self, start: usize, e: SyntaxError) -> SyntaxError {
    fn open_decl(&mut self) -> PResult<OpenDecl> {
    fn paren_item(&mut self) -> PResult<Item> {
    fn peek(&self) -> TokKind {
    fn pi_or_seq(&mut self) -> PResult<ExprId> {
    fn pos_of(&self, t: TokIx) -> usize {
    fn probe(&self) -> PResult<()> {
    fn reads_as_a_face(&mut self, from: usize, to: usize) -> PResult<bool> {
    fn record(&mut self) -> PResult<RecordDecl> {
    fn record_braces(&mut self) -> PResult<(TokIx, TokIx, Option<Rw>, Vec<RecField>, TokIx)> {
    fn record_pattern(&mut self) -> PResult<(TokIx, TokIx, Vec<RecField>, TokIx)> {
    fn record_update(&mut self) -> PResult<Item> {
    fn reserved_as_binder(&self, i: usize) -> Option<SyntaxError> {
    fn reserved_in_binder_group(&self) -> Option<SyntaxError> {
    fn separated<T>(
    fn seq(&mut self, items: Vec<Item>) -> PResult<ExprId> {
    fn seq_then_arrow(&mut self, first: Vec<Item>) -> PResult<ExprId> {
    fn sig(&mut self) -> PResult<Decl> {
    fn sig_ahead(&mut self) -> PResult<bool> {
    fn slip_of_a_typed_group(&self) -> Option<Slip> {
    fn stmt(&mut self) -> PResult<Stmt> {
    fn sys(&mut self) -> PResult<Sys> {
    fn tail(&mut self, items: &mut Vec<Item>) -> PResult<()> {
    fn telescope(&mut self, stop: Rw) -> PResult<Vec<Binder>> {
    fn term_seq(&mut self, items: Vec<Item>) -> PResult<ExprId> {
    fn text(&self, i: usize) -> &'a str {
    fn the_files_line(&mut self) -> PResult<Decl> {
    fn the_files_line_at(&self, i: usize) -> bool {
    fn too_deep(&self) -> SyntaxError {
    fn too_deep_for<T>(&self) -> PResult<T> {
    fn too_large(&self, what: NumeralReadAs) -> SyntaxError {
    fn tubes(&mut self) -> PResult<Tubes> {
    fn tuple(&mut self) -> PResult<(TokIx, Vec<ExprId>, TokIx)> {
    fn typed_binder(&mut self) -> PResult<TypedBinder> {
    fn typed_binder_ahead(&self) -> bool {
    fn under_the_module_line(&mut self) -> PResult<()> {
    fn unfold_(&mut self) -> PResult<ExprId> {
    fn unless_in_braces(&self, at: usize, e: SyntaxError) -> SyntaxError {
    fn use_decl(&mut self) -> PResult<UseDecl> {
    fn where_decl(&mut self) -> PResult<DeclId> {
    fn with_its_projections(&mut self, it: Item) -> PResult<ExprId> {
    fn written_so_elsewhere(&self, i: usize) -> Option<usize> {
    for k in (0..at - 1).rev() {
    forall: bool,
    groups: Vec<Option<GroupScan>>,
    header: bool,
    if !binders.iter().all(|b| matches!(b, Binder::Cof { .. })) {
    if !ends || !matches!(kind(at + 3), Name | QName | LParen) {
    if !p.at(TokKind::Eof) {
    if !p.at(TokKind::Eof) {
    if !p.at(TokKind::Eof) {
    if !p.at_rw(Rw::Use) && !p.at_rw(Rw::From) {
    if !p.blocks.is_empty() || p.sections.1 {
    if at == 0 || [at, at + 1, at + 2].map(kind) != shape || text(at) != "instances" {
    if at == 0 || toks.written(src, TokIx(at as u32)) != "instance" {
    if p.at(TokKind::Eof) {
    if p.at(TokKind::LParen) {
    in_a_lambda: bool,
    kind(next) == TokKind::Rw(Rw::Abbreviation) && toks.written(src, TokIx(at as u32)) == "pattern"
    kw: TokIx,
    let e = p.expr()?;
    let ends = last.is_some_and(|k| matches!(kind(k + 1), VSep | VClose | Eof));
    let kind = |at: usize| toks.toks.get(at).map_or(Eof, |it| it.kind);
    let kind = |at: usize| toks.toks[at].kind;
    let kind = |at: usize| toks.toks[at].kind;
    let last = (at + 3..).find(|&k| {
    let line = p.use_decl()?;
    let mut depth = 0;
    let mut open = 0;
    let mut p = Parser {
    let mut p = Parser {
    let mut p = Parser {
    let mut p = Parser {
    let next = at + 1 + usize::from(kind(at + 1) == TokKind::Rw(Rw::Unfoldable));
    let shape = [Name, Name, TokKind::Rw(Rw::Eq)];
    let text = |at: usize| toks.written(src, TokIx(at as u32));
    let use_tree::Read { tree, below, from } = use_tree::read(&mut p, false)?;
    levels: Option<LevelParams>,
    mapsto: bool,
    match (kind(at - 1), kind(at + 1)) {
    name: TokIx,
    Ok((p.cst, e))
    Ok(p.cst)
    Ok(p.cst)
    Ok(UseDecl {
    open_blocks: usize,
    p.cst.push_decl(Decl::Use(line));
    p.file()?;
    p.probe()?;
    p.probe()?;
    params: Vec<Binder>,
    pos: usize,
    Rw, TokIx, TokKind, Tokens, bad_part_near, looks_tight_bracket, may_hold_a_closer, segments,
    sections: (usize, bool),
    sign: bool,
    Some(
    src: &'a str,
    src: &str,
    stack: StackBudget,
    stack: StackBudget,
    tail_end: usize,
    toks: &'a Tokens,
    toks: &Tokens,
    true
    ty: ExprId,
    use TokKind::{Eof, LBrace, LParen, Name, QName, RParen, VClose, VOpen, VSep};
    where_kw: TokIx,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if !kind(at - 1).is_virtual() {
    })
    });
    };
    };
    };
    };
#[derive(Default, Clone, Copy)]
) -> PResult<(Cst, ExprId)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! error stops the file (§1.2: layout makes recovery unreliable).
//! laid-out token stream. It knows every keyword-headed form, all bracketing and binding
//! sequences* of items for fixity resolution to shape later. Bracket groups are classified by
//! structure, and nothing about operators: between structure tokens it collects *application
//! system; `:` a binder; square brackets that are neither system nor cofibration hold a list), read from a table built in one pass per outermost group, which is
//! The parser (spec §2.3, grammar in Appendix A): hand-written recursive descent over the
//! the punctuation at their top level (`,` makes a tuple; `=` a cofibration; `↦` a
//! what keeps the descent deterministic without backtracking and linear in the file. The first
/// (`[ φ ] [ ψ ] x`, `[ φ ] (a : A) × B`): convert them, if they are all of that shape.
/// (`antt_terms::with_large_stack` hands it to the session): the descent is as deep as the
/// `kw Name {ℓ̄}? params : type where` — what `data` and `record` declarations share.
/// `let lhs (: A)? = e`: the keyword, what it binds, the type if one is written, the `=`, the value.
/// `StackBudget::UNLIMITED` (tests on threads of unknown size) probes nothing.
/// all there is in it. The tree's token numbers are places in `toks`. (The stretch holds no `use` token, so `UseDecl::kw` is the tree's first token.)
/// follow is refused with a located `ResourceLimit` error rather than overflowing the stack —
/// holds it, laid out ([`crate::layout::layout_term`]), and the term is all there is in it. The
/// Leading `[ φ ]` groups read as binders turn out to be items when no telescope arrow follows
/// Parse a laid-out file. `stack` is the budget of the calling thread
/// Parse one term: `toks` is what [`crate::token::lex_stretch`] made of the stretch of `src` that
/// Parse one whole import line with no marks: `toks` is what [`crate::token::lex_import_line`] made of it. The line is the tree's one declaration.
/// Parse the tree of one `use` line, what a file writes behind the word `use`: `toks` is what [`crate::token::lex_use_tree`] made of the stretch of `src` that holds it, and it is
/// program's nesting and is probed against it, so that text nested deeper than the thread can
/// that the stretch was cut from ([`Tokens::grow`]).
/// tree names token `k` of `toks` as `base + k`: the number it has once `toks` is added to the stream
/// What a bracket group's top level contains, and where it closes.
/// Whether a declaration, or what its marks stand before, can begin after a token of the kind `before`.
/// Whether the name at place `at` begins `pattern abbrev` or `pattern unfoldable abbrev`. No other declaration begins so.
/// Whether the name at place `at` begins the declaration `instances S = (…)` or `instances S = x`. Under the signature of a function of that name, or of an operator
/// Whether the name at place `at` is the mark `instance`: it begins a declaration, and another mark or a signature follows; or it stands between `let` and a pattern. Nothing else reads so.
/// with the part `instances` or `S`, the same words are a clause.
fn begins_after(before: TokKind) -> bool {
fn cof_binders_as_items(binders: &mut Vec<Binder>) -> Option<Vec<Item>> {
impl GroupScan {
impl<'a> Parser<'a> {
mod found;
pub fn parse(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<Cst> {
pub(crate) fn is_the_mark_instance(src: &str, toks: &Tokens, at: usize) -> bool {
pub(crate) fn is_the_mark_pattern(src: &str, toks: &Tokens, at: usize) -> bool {
pub(crate) fn is_the_word_instances(src: &str, toks: &Tokens, at: usize) -> bool {
pub(crate) fn parse_import_line(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<Cst> {
pub(crate) fn parse_term(
pub(crate) fn parse_use_tree(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<UseDecl> {
pub(crate) mod use_tree;
pub(crate) use found::{note_in_words, noting, quoted, token_of};
struct DeclHead {
struct GroupScan {
struct Parser<'a> {
type LetHead = (TokIx, LetLhs, Option<(TokIx, ExprId)>, TokIx, ExprId);
type PResult<T> = Result<T, SyntaxError>;
use antt_terms::StackBudget;
use crate::cst::*;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::habits::Slip;
use crate::matter::parse::{
use crate::message::Place;
use crate::token::{
}
}
}
}
}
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
};
