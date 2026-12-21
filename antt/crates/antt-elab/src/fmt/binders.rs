





                            .is_some_and(|it| tactics.contains(it))
                            .next()
                            .rsplit('.')
                        && !antt_text::atoms::has_a_hole(last(t))
                        && !text(t)
                        && (last(t) == text(t) || !constructors.contains(last(t)))
                        (Some(a), Some(b)) if !(a_dimension(&a) && a_dimension(&b)) => between,
                        _ => break,
                        marked[from..=to].fill(true);
                    !bound.contains(antt_text::show::first_name(text(t)))
                    .collect()
                    .filter(|t| toks.kind(*t) == TokKind::Name)
                    // (a call may be written by a part, a section or a list)
                    false
                    if unseen || words.flat_map(parts).any(names_it) {
                    let (from, to) = (eq.ix(), cst.expr_toks(*body).1.ix());
                    let names_it = |it| parts_of(name).any(|part| part == it);
                    let parts = |k| parts_of(toks.text(src, TokIx(k as u32)));
                    let unseen = mutual || matches!(name, "◌∷◌" | "[]");
                    let words = (from..=to).filter(|k| toks.toks[*k].kind != TokKind::Comma);
                    match (these.last().and_then(typed), those.first().and_then(typed)) {
                    open, close: to, ..
                    open, close: to, ..
                    open, close: to, ..
                    open, colon: to, ..
                    }
                    }
                && !(a.names.iter()).any(|t| antt_text::atoms::has_a_hole(text(*t)) || text(*t) == "[]")
                && !recursive[a.open.ix()]
                && of_a.clone().map(spelled).eq(of_b.clone().map(spelled))
                && of_b.clone().all(plain)
                && quiet(a.colon, b.open);
                && toks.kind(a.open) != TokKind::LInstance
                (Expr::Lam { .. }, Expr::Lam { kw, .. }) => *kw,
                (Expr::Pi { binders: these, .. }, Expr::Pi { binders: those, .. }) => {
                // (dimensions in one telescope make one extension type)
                // (the type could name these without writing them: by an operator's parts, or by a list)
                _ => break,
                _ => {}
                bound.clear();
                break;
                continue;
                Decl::Def { eq, body, .. } => {
                Decl::Sig { name: its, .. } => name = toks.text(src, *its),
                false => bound.clear(),
                inner = cst.decl(*next);
                it,
                kind => !kind.is_virtual(),
                LamBinder::Annotated {
                LamBinder::Name(t) | LamBinder::Underscore(t) => vec![*t],
                LamBinder::Typed(it) => it.names.clone(),
                range((from, to))
                TokKind::Hole | TokKind::NamedHole | TokKind::HoleOpen | TokKind::SyntaxOpen => {
                TokKind::Name | TokKind::QName => {
                TokKind::Rw(Rw::I) | SyntaxOpen | SyntaxBody | SyntaxClose
                TokKind::Rw(Rw::Unfold) => false,
                true => range((a.colon, b.open)).for_each(|t| goes[t.ix()] = true),
                | LamBinder::Implicit {
                | LamBinder::Record {
                | LamBinder::Tuple {
                }
                }
                }
                }
                }
                }
                }
                } => written(*open, *to),
            (first, names.into_iter().map(text).collect());
            (goes[between.ix()], goes[also.ix()]) = (true, true);
            (outer, between, body) = (body, its_end, its_body);
            )
            // (a tactic or an `unfold` in the second type sees the first binder)
            // (labels count too)
            // (nor instance binders: a look-up in the second type may find the first)
            arrow,
            binders,
            binders, dot, body, ..
            bound.extend(a.names.iter().map(|t| text(*t)));
            bound.extend(names.into_iter().map(text));
            cod,
            continue;
            if names.iter().any(twice) || !quiet(between, also) {
            joined.insert(body);
            let [of_a, of_b] = [a, b].map(|it| range(cst.expr_toks(it.ty)));
            let [Some(a), Some(b)] = pair else {
            let also = match (cst.expr(outer), cst.expr(body)) {
            let joins = toks.kind(a.open) == toks.kind(b.open)
            let mut inner = cst.decl(d);
            let names = binders.iter().filter_map(typed).flat_map(|it| it.names);
            let names = binders.iter().flat_map(|it| match it {
            let plain = |t: TokIx| match toks.kind(t) {
            let spelled = |t| super::in_its_one_spelling(src, toks, t);
            let twice = |t: &TokIx| text(*t) != "_" && bound.contains(text(*t));
            let written = |from, to| {
            match inner {
            match joins {
            matches!(
            Some((names.collect(), *dot, *body))
            Some((Vec::from_iter(names), *arrow, *cod))
            use TokKind::{SyntaxBody, SyntaxClose, SyntaxOpen};
            while let Decl::Marked { inner: next, .. } = inner {
            }
            }
            }
            }
            });
            };
            };
            };
            };
        // (not a λ's: a group's second name cannot wait for its type alone)
        // (or a use of syntax, which may stand for `𝕀`)
        _ => &[],
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        Binder::Cof { .. } => None,
        Binder::Typed(it) | Binder::Implicit(it) => Some(it.clone()),
        ConDecl::Con { names, .. } => &names[..],
        ConDecl::Fixity(_) => &[],
        Decl::Data(it) => &it.cons.items[..],
        Decl::Data(it) => Some(&it.params),
        Decl::Module { body, .. } | Decl::Def { wh: Some(body), .. } => Some((&body.items, false)),
        Decl::Module { params, .. } => Some(params),
        Decl::Mutual(block) => Some((&block.items, true)),
        Decl::Record(it) => Some(&it.params),
        else {
        Expr::Lam {
        Expr::Pi {
        Expr::Pi { binders, .. } => Some(binders.iter().map(typed).collect()),
        for &d in items {
        for pair in list.windows(2) {
        kinds.all(|it| {
        let (mut outer, mut bound): (_, TextSet<&str>) =
        let kinds = range(cst.expr_toks(it.ty)).map(|t| toks.kind(t));
        let mut bound = TextSet::default();
        let mut kinds = kinds.filter(|it| !matches!(it, TokKind::LParen | TokKind::RParen));
        let mut name = "";
        let Some((names, mut between, mut body)) = form(first).filter(|_| !joined.contains(&first))
        while let Some((names, its_end, its_body)) = form(body) {
        }
        }
        }
        }
        }
        } => {
        } => {
        })
        };
    !(behind.chain(before)).any(|it| matches!(it, Trivium::Comment(_)))
    // (a section, or a block's constructor by its path, may leave its type to be found, once for each binder; only the scope tells a
    // section from an operator's name)
    // What a form binds, what would go between it and the next form of its kind, and its body.
    for (items, mutual) in blocks.chain([(&cst.file, false)]) {
    for first in (0..cst.exprs().len() as u32).rev().map(ExprId) {
    for list in lists.chain(of_terms) {
    goes
    let a_dimension = |it: &TypedBinder| {
    let before = (from + 1..=to).flat_map(|k| toks.leading(TokIx(k)));
    let behind = (from..to).flat_map(|k| toks.trailing(TokIx(k)));
    let blocks = cst.decls.iter().filter_map(|d| match d {
    let constructors: TextSet<&str> = named.map(|t| text(*t)).collect();
    let data = cst.decls.iter().flat_map(|d| match d {
    let form = |e: ExprId| match cst.expr(e) {
    let last = |t: TokIx| text(t).rsplit('.').next().expect("a name");
    let lists = of_declarations.map(|all| Vec::from_iter(all.iter().map(typed)));
    let mut goes = vec![false; toks.len()];
    let mut joined = Set::<ExprId>::default();
    let mut marked = vec![false; toks.len()];
    let named = data.flat_map(|it| match it {
    let of_declarations = cst.decls.iter().filter_map(|d| match d {
    let of_terms = cst.exprs().iter().filter_map(|term| match term {
    let quiet = |from: TokIx, to: TokIx| no_comment_between(toks, from.0 - 1, to.0 + 1);
    let range = |(from, to): (TokIx, TokIx)| (from.0..=to.0).map(TokIx);
    let recursive = in_recursive_clauses(src, toks, cst);
    let text = |t: TokIx| toks.text(src, t);
    let typed = |it: &'_ Binder| match it {
    marked
    name.split('.').flat_map(antt_text::atoms::atoms)
    }
    }
    }
    });
    });
    });
    });
    });
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The tokens between binders that a text does not need (spec §7.5): `(x : A) → (y : B) → C` is `(x : A) (y : B) → C`, `(x : A) (y : A)` is `(x y : A)`, and `λ x. λ y. e` is `λ x y. e`.
/// cannot serve two binders.
/// Of each token, whether it is one of those. `tactics`: the names of tactics.
/// Of each token, whether it stands in the body of a clause that names its own function, or in one of a `mutual` block. What a recursive call leaves out is filled once for each written call, so one text
/// Whether no comment stands between the tokens `from` and `to`. (To which token in between one belongs can change with the layout.)
fn in_recursive_clauses(src: &str, toks: &Tokens, cst: &Cst) -> Vec<bool> {
fn parts_of(name: &str) -> impl Iterator<Item = &str> {
pub(super) fn needless(src: &str, toks: &Tokens, cst: &Cst, tactics: &TextSet<&str>) -> Vec<bool> {
pub(super) fn no_comment_between(toks: &Tokens, from: u32, to: u32) -> bool {
use crate::cst::{Binder, ConDecl, Cst, Decl, Expr, ExprId, LamBinder, TypedBinder};
use crate::hash::{Set, TextSet};
use crate::token::{Rw, TokIx, TokKind, Tokens, Trivium};
}
}
}
}
