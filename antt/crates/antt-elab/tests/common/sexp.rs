































                                    self.close();
                                    self.open("instance ");
                                    self.record_fields("record", fields)
                                    self.tok(*t);
                                "open "
                                "pub-open "
                                item.under.iter().for_each(|field| w.tok(*field));
                                LetLhs::Instance(t) => {
                                LetLhs::Name(t) => self.tok(*t),
                                LetLhs::Record { fields, .. } => {
                                LetLhs::Tuple { elems, .. } => self.exprs("tuple", elems),
                                self.expr(*t);
                                self.out.push_str(" : ");
                                w.sp();
                                w.sp();
                                w.tok(item.local());
                                w.tok(item.name);
                                }
                                }
                            "field "
                            "pub-field "
                            ..
                            binders: more,
                            body: next,
                            for item in line.list.iter().flat_map(|list| &list.items) {
                            if let Some((_, t)) = ty {
                            match lhs {
                            self.close();
                            self.close();
                            self.close();
                            self.expr(*val);
                            self.expr(*val);
                            self.item(it);
                            self.lam_binder(binder);
                            self.open("");
                            self.open("let ");
                            self.open("← ");
                            self.out.push_str(" = ");
                            self.sp();
                            self.sp();
                            self.sp();
                            self.tok(b);
                            self.tok(it.name);
                            w.close();
                            w.open(if line.public.is_some() {
                            w.sp();
                            w.tok(line.field);
                            }
                            }
                            }
                            } else {
                            });
                        ..
                        _ => break,
                        Expr::Lam {
                        for it in several {
                        if let Some(line) = opened {
                        name,
                        None => self.tok(it.name),
                        opened,
                        public,
                        self.close();
                        self.close();
                        self.item(it);
                        self.lam_binder(b);
                        self.open("instance ");
                        self.open("seq");
                        self.out.push('.');
                        self.sp();
                        self.sp();
                        self.tok(*field);
                        self.tok(*t);
                        Some((_, b)) => {
                        Stmt::Bind { binder, val, .. } => {
                        Stmt::Expr(e) => self.expr(*e),
                        Stmt::Let { lhs, ty, val, .. } => {
                        ty,
                        w.close();
                        w.close();
                        w.expr(*ty);
                        w.expr(*ty);
                        w.open(if public.is_some() {
                        w.out.pop();
                        w.sp();
                        w.sp();
                        w.tok(*name);
                        w.toks_list("con", names);
                        }
                        }
                        }
                        }
                        }
                        } else {
                        } if self.bare => (binders, body) = (more, next),
                        });
                    && matches!(self.cst.expr(self.inside(*inner)), Expr::Seq(it) if it.len() == 1) =>
                    && self.bare
                    [Item::Paren { inner, .. }] => self.expr(*inner),
                    [one] => self.item(one),
                    AnnotatedPat::Record { fields, .. } => self.record_fields("record", fields),
                    AnnotatedPat::Tuple { elems, .. } => self.exprs("tuple", elems),
                    binders, cod: next, ..
                    cod = next;
                    ConDecl::Con { names, ty, .. } => {
                    ConDecl::Fixity(f) => w.fixity(f),
                    FieldDecl::Field {
                    FieldDecl::Fixity(f) => w.fixity(f),
                    for b in binders {
                    for field in it.under.iter() {
                    for it in items {
                    LetLhs::Instance(t) => {
                    LetLhs::Name(t) => self.tok(*t),
                    LetLhs::Record { fields, .. } => self.record_fields("record", fields),
                    LetLhs::Tuple { elems, .. } => self.exprs("tuple", elems),
                    Mark::Abbreviation => self.open("abbreviation "),
                    Mark::Axiom => self.open("axiom "),
                    Mark::Instance => self.open("instance "),
                    Mark::Pattern => self.open("pattern "),
                    Mark::Pub => self.open("pub "),
                    Mark::Unfoldable => self.open("unfoldable "),
                    match cst.expr(self.inside(*body)) {
                    match it.alias {
                    match s {
                    name: Some(name), ..
                    self.binders(binders);
                    self.block("where", &b.items, |w, d| w.decl(*d));
                    self.close();
                    self.close();
                    self.close();
                    self.cof(&f.cof);
                    self.expr(*e);
                    self.expr(*s);
                    self.expr(*t);
                    self.expr(c.body);
                    self.expr(c.lhs);
                    self.expr(f.body);
                    self.exprs("as", ms);
                    self.item(&items[0]);
                    self.level(l);
                    self.open("");
                    self.open("case ");
                    self.open("seq");
                    self.out.push_str(" : ");
                    self.out.push_str(" = ");
                    self.out.push_str(" ↦ ");
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.sp();
                    self.tok(*b);
                    self.tok(*n);
                    self.tok(*n);
                    self.tok(*n);
                    self.tok(*name);
                    self.tok(*y);
                    self.use_tree(line, line.item(*it));
                    several => {
                    Some(before.split(|it| is(it, "∷")).collect())
                    }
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
                ..
                ..
                ..
                [before @ .., sign, last] if is(sign, "∷") && nil(last) => {
                _ => None,
                alias,
                body,
                body,
                body.items.iter().for_each(|d| self.member(*d));
                cap,
                cases,
                for c in &cases.cases {
                for f in &s.faces {
                for it in &o.using.items {
                for it in items {
                for l in levels {
                for n in names {
                for n in names {
                for n in names {
                for s in &block.items {
                if items.len() == 1 {
                if let Decl::Module {
                if let Some((_, b)) = alias {
                if let Some((_, ms)) = motives {
                if let Some((_, t)) = ty {
                if let Some((_, y)) = rename {
                if let Some(b) = wh {
                if let Some(e) = inner {
                if let Some(s) = scrut {
                if self.bare
                kw,
                let (mut binders, mut body) = (binders, body);
                let mut cod = cod;
                let word = format!("{} ", self.toks.text(self.src, *kw));
                levels,
                lhs, ty, val, body, ..
                line,
                line,
                loop {
                match element {
                match lhs {
                match mark {
                match pat {
                matches!(items[..], [Item::Paren { inner, .. }] if self.is_a_tail(inner))
                matches!(self.cst.expr(self.inside(*inner)), Expr::Seq(it) if matches!(&it[..], [one] if is(one, "[]")))
                motives,
                name, levels, ty, ..
                open, name, rename, ..
                open, name, val, ..
                params,
                path,
                r,
                r,
                r, s, cap, tubes, ..
                s,
                s,
                scrut,
                self.binders(&dd.params);
                self.binders(&rd.params);
                self.binders(binders);
                self.binders(params);
                self.block("where", &dd.cons.items, |w, c| match c {
                self.block("where", &rd.fields.items, |w, f| match f {
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.close();
                self.cof(a);
                self.cof(b);
                self.cof(body);
                self.cof(cof);
                self.cof(cof);
                self.cof(cof);
                self.cof(inner);
                self.decl(*inner);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*cap);
                self.expr(*cap);
                self.expr(*cod);
                self.expr(*cod);
                self.expr(*dom);
                self.expr(*e)
                self.expr(*e);
                self.expr(*inner)
                self.expr(*inner);
                self.expr(*inner);
                self.expr(*lhs);
                self.expr(*list);
                self.expr(*of);
                self.expr(*r);
                self.expr(*r);
                self.expr(*r);
                self.expr(*s);
                self.expr(*s);
                self.expr(*s);
                self.expr(*ty);
                self.expr(*ty);
                self.expr(*val);
                self.expr(*val);
                self.expr(dd.ty);
                self.expr(o.value);
                self.expr(rd.ty);
                self.level(&bound.least);
                self.level(a);
                self.level(a);
                self.level(b);
                self.level(inner);
                self.level(level);
                self.level_params(dd.levels.as_ref());
                self.level_params(levels.as_ref());
                self.level_params(levels.as_ref());
                self.level_params(rd.levels.as_ref());
                self.line(line);
                self.line(line);
                self.open("");
                self.open("+ ");
                self.open("= ");
                self.open("[");
                self.open("[");
                self.open("action ");
                self.open("annotated ");
                self.open("bundle ");
                self.open("cof ");
                self.open("com ");
                self.open("data ");
                self.open("def ");
                self.open("do");
                self.open("elim");
                self.open("group ");
                self.open("hcom ");
                self.open("let ");
                self.open("levels");
                self.open("mod ");
                self.open("module");
                self.open("open ");
                self.open("paren ");
                self.open("paren ");
                self.open("paren ");
                self.open("record ");
                self.open("ruleset ");
                self.open("sig ");
                self.open("syntax ");
                self.open("sys");
                self.open("tail ");
                self.open("Type ");
                self.open("unfold");
                self.open("unfolding");
                self.open("update ");
                self.open("use ");
                self.open("use");
                self.open("where");
                self.open("{!");
                self.open("λ");
                self.open("Π");
                self.open("→ ");
                self.open("∀ ");
                self.open("⊔ ");
                self.open(&word);
                self.open(if syntax.is_some() { "syntax " } else { "" });
                self.open(self.by(*open, "implicit"));
                self.open(self.by(*open, "named"));
                self.out.push(']');
                self.out.push(']');
                self.out.push_str(" !}");
                self.out.push_str(" . ");
                self.out.push_str(" : ");
                self.out.push_str(" = ");
                self.out.push_str(" in ");
                self.out.push_str(" in ");
                self.record_fields("record", fields);
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.sp();
                self.tok(*body);
                self.tok(*close);
                self.tok(*n);
                self.tok(*name);
                self.tok(*name);
                self.tok(*name);
                self.tok(*name);
                self.tok(*name);
                self.tok(*name);
                self.tok(*name);
                self.tok(*op);
                self.tok(*open);
                self.tok(*path);
                self.tok(*path);
                self.tok(dd.name);
                self.tok(dim_tok(*a));
                self.tok(dim_tok(*b));
                self.tok(rd.name);
                self.toks_list("at-least", &[bound.name]);
                self.tubes(tubes);
                self.tubes(tubes);
                self.use_tree(u, &u.tree);
                syntax,
                tubes,
                while let Expr::Pi {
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
                } = cst.expr(self.inside(*cod))
                } = self.cst.decl(d)
                } else {
                });
                });
            && let ([Item::Paren { inner, .. }], true) = (&items[..], self.bare)
            _ => in_braces,
            _ => is(it, "[]"),
            _ => None,
            antt_elab::token::TokKind::LInstance => "instance",
            Assoc::Left => "infixl ",
            Assoc::Non => "infix ",
            Assoc::Right => "infixr ",
            Binder::Cof { cof, .. } => {
            Binder::Implicit(t) => self.typed_binder(self.by(t.open, "implicit"), t),
            Binder::Typed(t) => self.typed_binder("", t),
            Cof::Eq(a, _, b) => {
            Cof::Forall { name, body, .. } => {
            Cof::Joined(a, op, b) => {
            Cof::Paren { inner, .. } => {
            Cof::Var(t) => self.tok(*t),
            Decl::Bundle { name, names, .. } => {
            Decl::Data(dd) => {
            Decl::Def { lhs, body, wh, .. } => {
            Decl::Fixity(f) => self.fixity(f),
            Decl::Marked { mark, inner, .. } => {
            Decl::Mod { name, .. } => {
            Decl::Module {
            Decl::Mutual(b) => self.block("mutual", &b.items, |w, d| w.decl(*d)),
            Decl::Open(o) => {
            Decl::Record(rd) => {
            Decl::Ruleset { name, list, .. } => {
            Decl::Sig {
            Decl::Unfolding { names, .. } => {
            Decl::Use(u) => {
            e = *inner;
            Expr::Arrow { dom, cod, .. } => {
            Expr::Do(block) => {
            Expr::Lam { binders, body, .. } => {
            Expr::Let {
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(items) => {
            Expr::Seq(items) => {
            Expr::Seq(items) if self.bare => match &items[..] {
            Expr::Unfold { names, body, .. } => {
            f(self, it);
            for bound in &l.bounds {
            for element in elements {
            if k > 0 {
            inner = self.cst.decl(*next);
            it.glob(src, toks),
            it.groups.is_empty() || it.glob(src, toks),
            Item::Action { inner, .. } => {
            Item::Coe {
            Item::CofBrack { cof, .. } => {
            Item::CofParen { cof, .. } => {
            Item::Com {
            Item::Elim {
            Item::Hcom {
            Item::HoleFilled { inner, .. } => {
            Item::InstancePun { name, .. } => self.toks_list("instance", &[*name]),
            Item::Levels { levels, .. } => {
            Item::List { elems, .. } => self.exprs("list", elems),
            Item::Name(t)
            Item::NamedArg {
            Item::Paren { inner, .. }
            Item::Paren { inner, .. } => {
            Item::Paren { inner, .. } => {
            Item::Paren { inner, .. } if self.elements(*inner).is_some() => self.expr(*inner),
            Item::Paren { inner: e, .. } | Item::Tail(e) if self.bare && self.is_a_tail(*e) => {
            Item::Proj(t) | Item::Times(t) | Item::I(t) | Item::F(t) => self.tok(*t),
            Item::RecordLit { fields, .. } => self.record_fields("record", fields),
            Item::RecordUpdate { of, fields, .. } => {
            Item::RecTy { fields, .. } => self.record_fields("record-type", fields),
            Item::SigmaBinder { binder, .. } => self.typed_binder("Σ", binder),
            Item::Syntax { open, body, close } => {
            Item::Sys(s) => {
            Item::Tail(e) => {
            Item::Tuple { elems, .. } => self.exprs("tuple", elems),
            Item::Type { level, .. } => {
            LamBinder::Annotated { pat, ty, .. } => {
            LamBinder::Implicit {
            LamBinder::Name(t) | LamBinder::Underscore(t) => self.tok(*t),
            LamBinder::Record { fields, .. } => self.record_fields("record", fields),
            LamBinder::Tuple { elems, .. } => self.exprs("tuple", elems),
            LamBinder::Typed(t) => self.typed_binder("", t),
            Level::Max(a, _, b) => {
            Level::Num(t) | Level::Var(t) => self.tok(*t),
            Level::Paren { inner, .. } => {
            Level::Plus(a, _, n) => {
            other => !matches!(other, Expr::Pi { .. } | Expr::Arrow { .. }),
            return self.close();
            self.binder(b);
            self.close();
            self.close();
            self.close();
            self.cof(&tb.cof);
            self.decl(d);
            self.expr(e);
            self.expr(f.val);
            self.expr(t.ty);
            self.expr(tb.body);
            self.open("");
            self.open("");
            self.open("list");
            self.out.pop();
            self.out.push('"');
            self.out.push('"');
            self.out.push_str(" : ");
            self.out.push_str(" ↦ ");
            self.out.push_str(". ");
            self.out.push_str(s);
            self.out.push_str(s);
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.sp();
            self.tok(f.name);
            self.tok(n);
            self.tok(t);
            self.tok(tb.name);
            self.toks_list("levels", &l.names);
            self.toks_list(head, names);
            UseTree::Group { path, items, .. } => {
            UseTree::Leaf {
            {
            | Item::Hole(t) => self.tok(*t),
            | Item::Numeral(t)
            | Item::QName(t)
            | Item::Text(t)
            | Item::Underscore(t)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            },
        );
        .extend(brought.collect::<std::collections::BTreeSet<_>>());
        // a token's text never contains whitespace; only the bracket tokens themselves could be
        // mistaken for structure, so those are quoted
        bare,
        cst,
        e
        for &e in es {
        for &n in &f.names {
        for &t in ts {
        for (k, names) in t.names.chunks(each).enumerate() {
        for b in bs {
        for f in fields {
        for it in items {
        for tb in &t.tubes {
        format!(" {:?}", (it.whole(src, toks), alias, form, marks))
        if !(self.bare && matches!(inner, Decl::Use(line) if line.applied.is_none())) {
        if let Some(elements) = self.elements(e) {
        if let Some(l) = l {
        if s == "(" || s == ")" || s.is_empty() {
        let alias = it.alias.map(|alias| toks.text(src, alias));
        let cst = self.cst;
        let cst = self.cst;
        let each = if self.bare { 1 } else { t.names.len() };
        let form = (
        let is = |it: &Item, word| matches!(it, Item::Name(t) if self.toks.written(self.src, *t) == word);
        let marks = (it.public, it.unfoldable, it.syntax, it.rooted(src, toks));
        let mut inner = self.cst.decl(d);
        let nil = |it: &Item| match it {
        let s = self.toks.text(self.src, t);
        match b {
        match b {
        match c {
        match cst.decl(d) {
        match cst.expr(self.inside(e)) {
        match it {
        match l {
        match self.cst.expr(e) {
        match self.cst.expr(self.inside(e)) {
        match self.toks.kind(open) {
        match tree {
        out: String::new(),
        self.close();
        self.close();
        self.close();
        self.close();
        self.close();
        self.close();
        self.close();
        self.expr(l.body);
        self.open("");
        self.open("tubes");
        self.open(head);
        self.open(head);
        self.open(head);
        self.open(head);
        self.open(match f.assoc {
        self.out.push(' ');
        self.out.push('(');
        self.out.push(')');
        self.out.push_str(". ");
        self.out.push_str(head);
        self.tok(f.level);
        self.tok(l.name);
        src,
        toks,
        w.member(d);
        while let Decl::Marked { inner: next, .. } = inner {
        while let Expr::Seq(items) = self.cst.expr(e)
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
        } else {
        });
        };
    /// `(head x y : A)` — `toks_list` leaves `(head x y)`; reopen it for the type.
    /// `e`, under `bare` without the parentheses round all of it.
    /// `instance` for what `⦃` opens, else `in_braces`.
    /// Under `bare`, the elements of `a ∷ b ∷ []`.
    bare: bool,
    cst: &'a Cst,
    file_so(src, toks, cst, false)
    fn binder(&mut self, b: &Binder) {
    fn binders(&mut self, bs: &[Binder]) {
    fn block<T>(&mut self, head: &str, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
    fn by(&self, open: TokIx, in_braces: &'static str) -> &'static str {
    fn close(&mut self) {
    fn cof(&mut self, c: &Cof) {
    fn decl(&mut self, d: DeclId) {
    fn elements(&self, e: ExprId) -> Option<Vec<&'a [Item]>> {
    fn expr(&mut self, e: ExprId) {
    fn exprs(&mut self, head: &str, es: &[ExprId]) {
    fn fixity(&mut self, f: &Fixity) {
    fn inside(&self, mut e: ExprId) -> ExprId {
    fn is_a_tail(&self, e: ExprId) -> bool {
    fn item(&mut self, it: &Item) {
    fn lam_binder(&mut self, b: &LamBinder) {
    fn level(&mut self, l: &Level) {
    fn level_params(&mut self, l: Option<&LevelParams>) {
    fn line(&mut self, l: &Line) {
    fn member(&mut self, d: DeclId) {
    fn open(&mut self, head: &str) {
    fn record_fields(&mut self, head: &str, fields: &[RecField]) {
    fn sp(&mut self) {
    fn tok(&mut self, t: TokIx) {
    fn toks_list(&mut self, head: &str, ts: &[TokIx]) {
    fn tubes(&mut self, t: &Tubes) {
    fn typed_binder(&mut self, head: &str, t: &TypedBinder) {
    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
    for &d in &cst.file {
    let brought = (cst.uses().into_iter().filter(|_| bare)).map(|it| {
    let mut w = W {
    out: String,
    src: &'a str,
    toks: &'a Tokens,
    w.out
    w.out
    w.out.push(')');
    w.out.push_str("(file");
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `tests/fmt_properties.rs` each take it in by path, so it says `antt_elab::`, never `crate::`.
//! An S-expression rendering of the CST without spans or trivia: what the formatter's
//! parse-stability test compares, and a readable dump for debugging the parser. For tests alone: it
//! recurses as deep as the tree and never checks the stack. `src/tests/mod.rs` and
/// `bare`: parentheses count only round several items beside others, binders are written one by one, `a ∷ b ∷ []` as a list, and the header's `use` lines that apply no module as the set of what they bring.
impl<'a> W<'a> {
pub fn file(src: &str, toks: &Tokens, cst: &Cst) -> String {
pub fn file_so(src: &str, toks: &Tokens, cst: &Cst, bare: bool) -> String {
struct W<'a> {
use antt_elab::cst::*;
use antt_elab::token::{TokIx, Tokens};
}
}
}
}
