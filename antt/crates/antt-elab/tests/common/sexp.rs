// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An S-expression rendering of the CST without spans or trivia: what the formatter's
//! parse-stability test compares, and a readable dump for debugging the parser. For tests alone: it
//! recurses as deep as the tree and never checks the stack. `src/tests/mod.rs` and
//! `tests/fmt_properties.rs` each take it in by path, so it says `antt_elab::`, never `crate::`.

use antt_elab::cst::*;
use antt_elab::token::{TokIx, Tokens};

pub fn file(src: &str, toks: &Tokens, cst: &Cst) -> String {
    file_so(src, toks, cst, false)
}

/// `bare`: parentheses count only round several items beside others, binders are written one by one, `a ∷ b ∷ []` as a list, and the header's `use` lines that apply no module as the set of what they bring.
pub fn file_so(src: &str, toks: &Tokens, cst: &Cst, bare: bool) -> String {
    let mut w = W {
        src,
        toks,
        cst,
        bare,
        out: String::new(),
    };
    w.out.push_str("(file");
    let brought = (cst.uses().into_iter().filter(|_| bare)).map(|it| {
        let form = (
            it.groups.is_empty() || it.glob(src, toks),
            it.glob(src, toks),
        );
        let marks = (it.public, it.unfoldable, it.syntax, it.rooted(src, toks));
        let alias = it.alias.map(|alias| toks.text(src, alias));
        format!(" {:?}", (it.whole(src, toks), alias, form, marks))
    });
    w.out
        .extend(brought.collect::<std::collections::BTreeSet<_>>());
    for &d in &cst.file {
        w.member(d);
    }
    w.out.push(')');
    w.out
}

struct W<'a> {
    src: &'a str,
    toks: &'a Tokens,
    cst: &'a Cst,
    bare: bool,
    out: String,
}

impl<'a> W<'a> {
    fn tok(&mut self, t: TokIx) {
        // a token's text never contains whitespace; only the bracket tokens themselves could be
        // mistaken for structure, so those are quoted
        let s = self.toks.text(self.src, t);
        if s == "(" || s == ")" || s.is_empty() {
            self.out.push('"');
            self.out.push_str(s);
            self.out.push('"');
        } else {
            self.out.push_str(s);
        }
    }

    fn member(&mut self, d: DeclId) {
        let mut inner = self.cst.decl(d);
        while let Decl::Marked { inner: next, .. } = inner {
            inner = self.cst.decl(*next);
        }
        if !(self.bare && matches!(inner, Decl::Use(line) if line.applied.is_none())) {
            self.sp();
            self.decl(d);
        }
    }

    fn open(&mut self, head: &str) {
        self.out.push('(');
        self.out.push_str(head);
    }

    fn close(&mut self) {
        self.out.push(')');
    }

    fn sp(&mut self) {
        self.out.push(' ');
    }

    fn toks_list(&mut self, head: &str, ts: &[TokIx]) {
        self.open(head);
        for &t in ts {
            self.sp();
            self.tok(t);
        }
        self.close();
    }

    fn decl(&mut self, d: DeclId) {
        let cst = self.cst;
        match cst.decl(d) {
            Decl::Fixity(f) => self.fixity(f),
            Decl::Sig {
                name, levels, ty, ..
            } => {
                self.open("sig ");
                self.tok(*name);
                self.level_params(levels.as_ref());
                self.sp();
                self.expr(*ty);
                self.close();
            }
            Decl::Def { lhs, body, wh, .. } => {
                self.open("def ");
                self.expr(*lhs);
                self.sp();
                self.expr(*body);
                if let Some(b) = wh {
                    self.sp();
                    self.block("where", &b.items, |w, d| w.decl(*d));
                }
                self.close();
            }
            Decl::Data(dd) => {
                self.open("data ");
                self.tok(dd.name);
                self.level_params(dd.levels.as_ref());
                self.binders(&dd.params);
                self.sp();
                self.expr(dd.ty);
                self.sp();
                self.block("where", &dd.cons.items, |w, c| match c {
                    ConDecl::Con { names, ty, .. } => {
                        w.toks_list("con", names);
                        w.out.pop();
                        w.sp();
                        w.expr(*ty);
                        w.close();
                    }
                    ConDecl::Fixity(f) => w.fixity(f),
                });
                self.close();
            }
            Decl::Record(rd) => {
                self.open("record ");
                self.tok(rd.name);
                self.level_params(rd.levels.as_ref());
                self.binders(&rd.params);
                self.sp();
                self.expr(rd.ty);
                self.sp();
                self.block("where", &rd.fields.items, |w, f| match f {
                    FieldDecl::Field {
                        public,
                        name,
                        ty,
                        opened,
                        ..
                    } => {
                        w.open(if public.is_some() {
                            "pub-field "
                        } else {
                            "field "
                        });
                        w.tok(*name);
                        w.sp();
                        w.expr(*ty);
                        if let Some(line) = opened {
                            w.sp();
                            w.open(if line.public.is_some() {
                                "pub-open "
                            } else {
                                "open "
                            });
                            w.tok(line.field);
                            for item in line.list.iter().flat_map(|list| &list.items) {
                                item.under.iter().for_each(|field| w.tok(*field));
                                w.sp();
                                w.tok(item.name);
                                w.sp();
                                w.tok(item.local());
                            }
                            w.close();
                        }
                        w.close();
                    }
                    FieldDecl::Fixity(f) => w.fixity(f),
                });
                self.close();
            }
            Decl::Mutual(b) => self.block("mutual", &b.items, |w, d| w.decl(*d)),
            Decl::Module {
                levels,
                params,
                body,
                ..
            } => {
                self.open("module");
                if let Decl::Module {
                    name: Some(name), ..
                } = self.cst.decl(d)
                {
                    self.sp();
                    self.tok(*name);
                }
                self.level_params(levels.as_ref());
                self.binders(params);
                self.sp();
                self.open("where");
                body.items.iter().for_each(|d| self.member(*d));
                self.close();
                self.close();
            }
            Decl::Use(u) => {
                self.open("use ");
                self.use_tree(u, &u.tree);
                self.close();
            }
            Decl::Mod { name, .. } => {
                self.open("mod ");
                self.tok(*name);
                self.close();
            }
            Decl::Ruleset { name, list, .. } => {
                self.open("ruleset ");
                self.tok(*name);
                self.sp();
                self.expr(*list);
                self.close();
            }
            Decl::Open(o) => {
                self.open("open ");
                self.expr(o.value);
                self.sp();
                self.open("use");
                for it in &o.using.items {
                    self.sp();
                    for field in it.under.iter() {
                        self.tok(*field);
                        self.out.push('.');
                    }
                    match it.alias {
                        None => self.tok(it.name),
                        Some((_, b)) => {
                            self.open("");
                            self.tok(it.name);
                            self.sp();
                            self.tok(b);
                            self.close();
                        }
                    }
                }
                self.close();
                self.close();
            }
            Decl::Marked { mark, inner, .. } => {
                match mark {
                    Mark::Pub => self.open("pub "),
                    Mark::Unfoldable => self.open("unfoldable "),
                    Mark::Abbreviation => self.open("abbreviation "),
                    Mark::Axiom => self.open("axiom "),
                    Mark::Pattern => self.open("pattern "),
                    Mark::Instance => self.open("instance "),
                }
                self.decl(*inner);
                self.close();
            }
            Decl::Bundle { name, names, .. } => {
                self.open("bundle ");
                self.tok(*name);
                for n in names {
                    self.sp();
                    self.tok(*n);
                }
                self.close();
            }
            Decl::Unfolding { names, .. } => {
                self.open("unfolding");
                for n in names {
                    self.sp();
                    self.tok(*n);
                }
                self.close();
            }
        }
    }

    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
        match tree {
            UseTree::Leaf {
                syntax,
                path,
                alias,
            } => {
                self.open(if syntax.is_some() { "syntax " } else { "" });
                self.tok(*path);
                if let Some((_, b)) = alias {
                    self.sp();
                    self.tok(*b);
                }
                self.close();
            }
            UseTree::Group { path, items, .. } => {
                self.open("group ");
                self.tok(*path);
                for it in items {
                    self.sp();
                    self.use_tree(line, line.item(*it));
                }
                self.close();
            }
        }
    }

    fn block<T>(&mut self, head: &str, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.open(head);
        for it in items {
            self.sp();
            f(self, it);
        }
        self.close();
    }

    fn fixity(&mut self, f: &Fixity) {
        self.open(match f.assoc {
            Assoc::Non => "infix ",
            Assoc::Left => "infixl ",
            Assoc::Right => "infixr ",
        });
        self.tok(f.level);
        for &n in &f.names {
            self.sp();
            self.tok(n);
        }
        self.close();
    }

    fn level_params(&mut self, l: Option<&LevelParams>) {
        if let Some(l) = l {
            self.sp();
            self.toks_list("levels", &l.names);
            for bound in &l.bounds {
                self.sp();
                self.toks_list("at-least", &[bound.name]);
                self.level(&bound.least);
            }
        }
    }

    fn binders(&mut self, bs: &[Binder]) {
        for b in bs {
            self.sp();
            self.binder(b);
        }
    }

    /// `instance` for what `⦃` opens, else `in_braces`.
    fn by(&self, open: TokIx, in_braces: &'static str) -> &'static str {
        match self.toks.kind(open) {
            antt_elab::token::TokKind::LInstance => "instance",
            _ => in_braces,
        }
    }

    fn binder(&mut self, b: &Binder) {
        match b {
            Binder::Typed(t) => self.typed_binder("", t),
            Binder::Implicit(t) => self.typed_binder(self.by(t.open, "implicit"), t),
            Binder::Cof { cof, .. } => {
                self.open("[");
                self.cof(cof);
                self.out.push(']');
                self.close();
            }
        }
    }

    /// `(head x y : A)` — `toks_list` leaves `(head x y)`; reopen it for the type.
    fn typed_binder(&mut self, head: &str, t: &TypedBinder) {
        let each = if self.bare { 1 } else { t.names.len() };
        for (k, names) in t.names.chunks(each).enumerate() {
            if k > 0 {
                self.sp();
            }
            self.toks_list(head, names);
            self.out.pop();
            self.out.push_str(" : ");
            self.expr(t.ty);
            self.close();
        }
    }

    /// `e`, under `bare` without the parentheses round all of it.
    fn inside(&self, mut e: ExprId) -> ExprId {
        while let Expr::Seq(items) = self.cst.expr(e)
            && let ([Item::Paren { inner, .. }], true) = (&items[..], self.bare)
        {
            e = *inner;
        }
        e
    }

    fn lam_binder(&mut self, b: &LamBinder) {
        match b {
            LamBinder::Name(t) | LamBinder::Underscore(t) => self.tok(*t),
            LamBinder::Implicit {
                open, name, rename, ..
            } => {
                self.open(self.by(*open, "implicit"));
                self.sp();
                self.tok(*name);
                if let Some((_, y)) = rename {
                    self.out.push_str(" = ");
                    self.tok(*y);
                }
                self.close();
            }
            LamBinder::Typed(t) => self.typed_binder("", t),
            LamBinder::Tuple { elems, .. } => self.exprs("tuple", elems),
            LamBinder::Record { fields, .. } => self.record_fields("record", fields),
            LamBinder::Annotated { pat, ty, .. } => {
                self.open("annotated ");
                match pat {
                    AnnotatedPat::Tuple { elems, .. } => self.exprs("tuple", elems),
                    AnnotatedPat::Record { fields, .. } => self.record_fields("record", fields),
                }
                self.out.push_str(" : ");
                self.expr(*ty);
                self.close();
            }
        }
    }

    fn is_a_tail(&self, e: ExprId) -> bool {
        match self.cst.expr(e) {
            Expr::Seq(items) => {
                matches!(items[..], [Item::Paren { inner, .. }] if self.is_a_tail(inner))
            }
            other => !matches!(other, Expr::Pi { .. } | Expr::Arrow { .. }),
        }
    }

    /// Under `bare`, the elements of `a ∷ b ∷ []`.
    fn elements(&self, e: ExprId) -> Option<Vec<&'a [Item]>> {
        let is = |it: &Item, word| matches!(it, Item::Name(t) if self.toks.written(self.src, *t) == word);
        let nil = |it: &Item| match it {
            Item::Paren { inner, .. } => {
                matches!(self.cst.expr(self.inside(*inner)), Expr::Seq(it) if matches!(&it[..], [one] if is(one, "[]")))
            }
            _ => is(it, "[]"),
        };
        match self.cst.expr(self.inside(e)) {
            Expr::Seq(items) if self.bare => match &items[..] {
                [before @ .., sign, last] if is(sign, "∷") && nil(last) => {
