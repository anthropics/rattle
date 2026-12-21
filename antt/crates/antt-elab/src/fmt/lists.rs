



                        .any(|all| matches!(all, [one] if std::ptr::eq(one, it)))
                        .iter()
                    || elements
                !may_begin_one(brought.unwrap_or_default(), text(*t))
                ..*toks.get(t)
                ..tok
                around.insert(*inner, (id, &items[..], k));
                false
                is(it, "∷") || !(reserved.contains(word) || has_a_hole(word) || word == "←")
                kind: TokKind::Comma,
                kind: TokKind::Rw(Rw::LBrack),
                let word = text(*t);
                span,
                trailing: (end, end),
                || begin_clauses.contains(&open)
                || stay_last.contains(&close)
            !(listed.contains(&open) || words.bare_list((src, toks, cst), at, elements.len() - 1))
            ..*toks.get(last)
            .and_then(|it| around.get(&it.0))
            .any(|t| with_its_part(text(t)))
            .filter(|it| it.1.len() == 1)
            .skip(open.ix())
            .skip_while(|t| toks.kind(*t) != TokKind::Rw(Rw::Use));
            .then_some(Some(fixity))
            _ => true,
            ConDecl::Con { names, .. } => names.iter().any(|t| text(*t) == name),
            ConDecl::Fixity(_) => false,
            continue;
            continue;
            continue;
            if let Item::Paren { inner, .. } = item {
            Item::Name(t) => {
            Item::QName(t) => {
            Item::Times(_) | Item::SigmaBinder { .. } | Item::Sys(_) | Item::CofBrack { .. } => {
            kind: TokKind::Rw(Rw::RBrack),
            leading: (toks.get(sign).leading.0, toks.get(last).leading.1),
            let (open, close) = cst.item_toks(&items[k]);
            let at = (items, k, whole.contains_key(&term));
            let end = tok.leading.1;
            let t = cst.item_toks(it).0;
            new[t.ix()] = Some(Token {
            None => return done,
            out.toks.push(Token {
            place = Some(outer);
            Some((tree, next)) => done = Some((next, tree)),
            span: Span::new(between, nil.end as usize),
            tok.leading.0 = end;
            |it: &Item, word: &str| matches!(it, Item::Name(t) if toks.written(src, *t) == word);
            || !items.iter().all(plain)
            || !no_comment_between(toks, first.0, last.0)
            || (first.0..last.0).any(|k| toks.kind(TokIx(k)).is_virtual())
            || beside(first.0 - 1, Rw::Colon)
            || beside(last.0 + 1, Rw::Arrow)
            || elements.iter().any(|it| it.is_empty())
            || heads.contains(&id)
            || place.is_some_and(stay)
            }
            }
            }
            }
            });
            });
        // (behind `:` or before `→` it could be read as a face)
        // (of several pairs of parentheses the outermost)
        _ => None,
        data.cons.items.iter().any(|it| match it {
        Decl::Def { lhs, .. } => Some(*lhs),
        for (k, item) in items.iter().enumerate() {
        for it in items.iter().filter(|it| is(it, "∷")) {
        if !(is(sign, "∷") && is(nil, "[]"))
        if let Some(&span) = opens.get(&t) {
        let (first, last) = cst.expr_toks(id);
        let (sign, nil) = (cst.item_toks(sign).0, toks.span(cst.item_toks(nil).0));
        let (toks, cst) = done.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
        let [.., sign, nil] = &items[..] else {
        let alone = elements.iter().filter(|it| it.len() == 1);
        let beside = |t: u32, word| toks.kind(TokIx(t)) == TokKind::Rw(word);
        let between = nil.start as usize + 1;
        let elements = Vec::from_iter(items.split(|it| is(it, "∷")));
        let Expr::Seq(items) = cst.expr(id) else {
        let Expr::Seq(items) = term else { continue };
        let fixity = crate::session::operators::fixity(it[0].kind, it[1].kind)?;
        let is =
        let items = leaves.iter().filter(|it| !it.groups.is_empty());
        let line = all()
        let mut all = stated.chain(brought.map(|it| it.1)).peekable();
        let mut brought = brought.iter().filter(|it| with_its_part(&it.0)).peekable();
        let mut list = line.take_while(|t| !toks.kind(*t).is_virtual());
        let mut names = names.take_while(|t| toks.kind(*t) == TokKind::Name);
        let mut place = around.get(&id);
        let names = (k as u32 + 2..).map(TokIx);
        let next = in_brackets(src, toks, cst, brought);
        let nil = super::brackets::inside(cst, nil);
        let paths = (items.filter(move |it| brings(it, name))).map(|it| it.whole(src, toks));
        let plain = |it: &Item| match it {
        let Some(mut tok) = tok else { continue };
        let stay = |&(term, items, k): &(ExprId, &[Item], usize)| {
        let told = brought.peek().is_some() || brought_from("◌∷◌").next().is_none();
        list.any(|t| text(t).ends_with("◌∷◌") || text(t).ends_with("[]"))
        listed.extend(alone.map(|it| cst.item_toks(&it[0]).0));
        match next.and_then(|it| Some((crate::parse::parse(src, &it, stack).ok()?, it))) {
        names
        new[last.ix()] = Some(Token {
        new[sign.ix()..last.ix()].fill(None);
        opens.insert(first, Span::new(nil.start as usize, between));
        out.toks.push(tok);
        paths.map(|it| it.rsplit_once('.').expect("it has a group").0.to_string())
        told && all.peek().is_some() && all.all(|it| it.is_some_and(|it| it.assoc == Assoc::Right))
        while let Some(outer) = place
        {
        {
        || brought_from("◌∷◌").any(|path| brought_from("[]").any(|it| it == path));
        }
        }
        }
        }
        }
        }
        })
        });
        };
        };
        };
        };
    (!opens.is_empty()).then_some(())?;
    (src, toks, cst): (&str, &Tokens, &Cst),
    (to_the_right && together && alone && !opened && !late).then_some(())?;
    // (both names come from one place: in a pattern a `[]` that is no constructor would be a variable)
    // (no other operator has the part, and neither an `open` nor a `use` line among the declarations brings one of the names: its fixity is not known here)
    // (the outer first, so that its elements, by their first tokens, count as whole terms)
    // (what each token becomes, and the tokens that get a `[` before them)
    // (what stands in parentheses, with the term around them and their place in it)
    brought: Option<&[Operator]>,
    brought: Option<&[Operator]>,
    cst: &Cst,
    for (id, term) in (0..).map(ExprId).zip(cst.exprs()) {
    for (t, tok) in all().zip(new) {
    for id in (0..cst.exprs().len() as u32).rev().map(ExprId) {
    let (begin_clauses, stay_last) = super::brackets::kept_in_place(cst);
    let all = || (0..toks.len() as u32).map(TokIx);
    let alone = (names.filter(|it| with_its_part(it))).all(|it| ["∷", "◌∷◌"].contains(&it));
    let both = |d: &Decl| matches!(d, Decl::Data(it) if declares(it, "◌∷◌") && declares(it, "[]"));
    let brings = |it: &UseLeaf, name| text(it.local()).rsplit('.').next() == Some(name);
    let brought_from = |name: &'static str| {
    let declares = |data: &DataDecl, name: &str| {
    let heads = cst.decls.iter().filter_map(|d| match d {
    let heads: crate::hash::Set<ExprId> = heads.collect();
    let late = (cst.uses_in_the_body().iter()).any(|it| brings(it, "◌∷◌") || brings(it, "[]"));
    let leaves = cst.uses();
    let mut around: crate::hash::Map<ExprId, _> = Default::default();
    let mut done: Option<(Tokens, Cst)> = None;
    let mut listed = crate::hash::Set::new();
    let mut new = Vec::from_iter(toks.toks.iter().copied().map(Some));
    let mut opens = crate::hash::Map::<_, _>::default();
    let mut out = toks.clone();
    let names = all().flat_map(|t| text(t).split('.'));
    let opened = (all().filter(|t| toks.kind(*t) == TokKind::Rw(Rw::Open))).any(|open| {
    let reserved = words.reserved.as_ref()?;
    let stated = (toks.toks.windows(2).enumerate()).filter_map(|(k, it)| {
    let text = |t: TokIx| toks.text(src, t);
    let to_the_right = brought.is_none_or(|brought| {
    let together = cst.decls.iter().any(both)
    let whole = super::brackets::whole_terms(cst);
    let with_its_part = |name: &str| antt_text::atoms::atoms(name).any(|part| part == "∷");
    let words = super::brackets::Words::of(src, toks, cst);
    loop {
    out.toks.clear();
    Some(out)
    src: &str,
    stack: antt_terms::StackBudget,
    toks: &Tokens,
    }
    }
    }
    }
    });
    });
    });
    });
    };
    };
) -> Option<(Tokens, Cst)> {
) -> Option<Tokens> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `a ∷ b ∷ []` is written `[ a, b ]` (spec §7.5).
/// [`in_brackets`], for as long as it finds a chain and the result parses: the tokens and their tree. `None`: nothing changed.
/// `toks` with those chains in brackets. `None`: it has none. A chain is a whole term with no other operator or section outside its brackets, with no comment or block in it, and not in
/// `◌∷◌` must associate to the right by each fixity line and by `brought`, which must name it if the header brings it. With `None` no fixity is checked.
/// parentheses that would have to stay. The brackets have the spans of the two characters of the chain's `[]`, so spans are not in order, and a comma has the span and the text of a `∷`.
fn in_brackets(
pub(crate) fn all_in_brackets(
use antt_text::atoms::has_a_hole;
use antt_text::show::Assoc;
use crate::cst::{ConDecl, Cst, DataDecl, Decl, Expr, ExprId, Item, UseLeaf};
use crate::session::operators::{Operator, may_begin_one};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Token, Tokens};
use super::binders::no_comment_between;
}
}
