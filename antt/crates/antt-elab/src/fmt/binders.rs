// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tokens between binders that a text does not need (spec §7.5): `(x : A) → (y : B) → C` is `(x : A) (y : B) → C`, `(x : A) (y : A)` is `(x y : A)`, and `λ x. λ y. e` is `λ x y. e`.

use crate::cst::{Binder, ConDecl, Cst, Decl, Expr, ExprId, LamBinder, TypedBinder};
use crate::hash::{Set, TextSet};
use crate::token::{Rw, TokIx, TokKind, Tokens, Trivium};

/// Whether no comment stands between the tokens `from` and `to`. (To which token in between one belongs can change with the layout.)
pub(super) fn no_comment_between(toks: &Tokens, from: u32, to: u32) -> bool {
    let behind = (from..to).flat_map(|k| toks.trailing(TokIx(k)));
    let before = (from + 1..=to).flat_map(|k| toks.leading(TokIx(k)));
    !(behind.chain(before)).any(|it| matches!(it, Trivium::Comment(_)))
}

fn parts_of(name: &str) -> impl Iterator<Item = &str> {
    name.split('.').flat_map(antt_text::atoms::atoms)
}

/// Of each token, whether it stands in the body of a clause that names its own function, or in one of a `mutual` block. What a recursive call leaves out is filled once for each written call, so one text
/// cannot serve two binders.
fn in_recursive_clauses(src: &str, toks: &Tokens, cst: &Cst) -> Vec<bool> {
    let mut marked = vec![false; toks.len()];
    let blocks = cst.decls.iter().filter_map(|d| match d {
        Decl::Mutual(block) => Some((&block.items, true)),
        Decl::Module { body, .. } | Decl::Def { wh: Some(body), .. } => Some((&body.items, false)),
        _ => None,
    });
    for (items, mutual) in blocks.chain([(&cst.file, false)]) {
        let mut name = "";
        for &d in items {
            let mut inner = cst.decl(d);
            while let Decl::Marked { inner: next, .. } = inner {
                inner = cst.decl(*next);
            }
            match inner {
                Decl::Sig { name: its, .. } => name = toks.text(src, *its),
                Decl::Def { eq, body, .. } => {
                    let (from, to) = (eq.ix(), cst.expr_toks(*body).1.ix());
                    // (a call may be written by a part, a section or a list)
                    let parts = |k| parts_of(toks.text(src, TokIx(k as u32)));
                    let names_it = |it| parts_of(name).any(|part| part == it);
                    let unseen = mutual || matches!(name, "◌∷◌" | "[]");
                    let words = (from..=to).filter(|k| toks.toks[*k].kind != TokKind::Comma);
                    if unseen || words.flat_map(parts).any(names_it) {
                        marked[from..=to].fill(true);
                    }
                }
                _ => {}
            }
        }
    }
    marked
}

/// Of each token, whether it is one of those. `tactics`: the names of tactics.
pub(super) fn needless(src: &str, toks: &Tokens, cst: &Cst, tactics: &TextSet<&str>) -> Vec<bool> {
    let mut goes = vec![false; toks.len()];
    let text = |t: TokIx| toks.text(src, t);
    let range = |(from, to): (TokIx, TokIx)| (from.0..=to.0).map(TokIx);
    let quiet = |from: TokIx, to: TokIx| no_comment_between(toks, from.0 - 1, to.0 + 1);
    let typed = |it: &'_ Binder| match it {
        Binder::Typed(it) | Binder::Implicit(it) => Some(it.clone()),
        Binder::Cof { .. } => None,
    };
    let a_dimension = |it: &TypedBinder| {
        // (or a use of syntax, which may stand for `𝕀`)
        let kinds = range(cst.expr_toks(it.ty)).map(|t| toks.kind(t));
        let mut kinds = kinds.filter(|it| !matches!(it, TokKind::LParen | TokKind::RParen));
        kinds.all(|it| {
            use TokKind::{SyntaxBody, SyntaxClose, SyntaxOpen};
            matches!(
                it,
                TokKind::Rw(Rw::I) | SyntaxOpen | SyntaxBody | SyntaxClose
            )
        })
    };
    // What a form binds, what would go between it and the next form of its kind, and its body.
    let form = |e: ExprId| match cst.expr(e) {
        Expr::Pi {
            binders,
            arrow,
            cod,
        } => {
            let names = binders.iter().filter_map(typed).flat_map(|it| it.names);
            Some((Vec::from_iter(names), *arrow, *cod))
        }
        Expr::Lam {
            binders, dot, body, ..
        } => {
            // (labels count too)
            let written = |from, to| {
                range((from, to))
                    .filter(|t| toks.kind(*t) == TokKind::Name)
                    .collect()
            };
            let names = binders.iter().flat_map(|it| match it {
                LamBinder::Name(t) | LamBinder::Underscore(t) => vec![*t],
                LamBinder::Typed(it) => it.names.clone(),
                LamBinder::Annotated {
                    open, colon: to, ..
                }
                | LamBinder::Implicit {
                    open, close: to, ..
                }
                | LamBinder::Tuple {
                    open, close: to, ..
