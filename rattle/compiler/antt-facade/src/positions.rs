





















                        .and_then(text_of)
                        .nth(index)
                        .unwrap_or_default(),
                    found.extend([tokens.text(file, *name), mark].map(String::from));
                    let mark = if ends_a_pattern(*name, end) { "↦" } else { "" };
                    rest.clone()
                && is_head(tokens.text(file, *name))
                );
                found.extend(sides.map(|(first, last)| first.0..=last.0));
                found.push(
                heads.insert(name.0);
                if part.is_some() {
                let sides = cases.cases.iter().map(|it| tree.expr_toks(it.lhs));
                }
            .filter(|item| !matches!(item, Item::Levels { .. }));
            .get(..span(last)?.end as usize)?
            .iter()
            .split_at_checked(span(first)?.start as usize)?;
            after.find(|it| *it != ")").is_none_or(|it| it == ",")
            continue;
            found.extend([name, "", ""].map(String::from));
            if let Item::Elim { cases, .. } = item {
            if let Item::Name(name) | Item::QName(name) = item
            let mut after = (last.0 + 1..=*pattern.end()).map(|it| tokens.text(file, TokIx(it)));
            None => Vec::new(),
            return Some(tokens.text(file, *name).to_string());
            Some(part) => vec![part.to_string(), String::new(), String::new()],
            {
            }
            }
        && let [Item::Paren { inner, .. } | Item::Tail(inner)] = &items[..]
        // `f {l}` gives a level, and no argument.
        _ => vec![""],
        around.is_some_and(|pattern| {
        for item in items.iter() {
        if is_head(name) {
        if let Item::Name(name) | Item::Underscore(name) = item {
        LamBinder::Name(name) | LamBinder::Underscore(name) => vec![spelling(name)],
        LamBinder::Typed(typed) => typed.names.iter().map(spelling).collect(),
        let (before, text) = file
        let (first, last) = tree.item_toks(item);
        let around = patterns.iter().find(|it| it.contains(&first.0));
        let column = before.chars().rev().take_while(|it| *it != '\n').count();
        let Expr::Seq(items) = expr else { continue };
        let Expr::Seq(items) = expr else { continue };
        let mut rest = items
        let Some(end) = items.last().map(|it| tree.item_toks(it).1) else {
        let unread = || match outer_part(&head) {
        Names(read_arguments(&file, &head, index, stack).unwrap_or_else(unread))
        Names(read_binders(&file, stack).unwrap_or_default())
        None => name == head || head.contains('.') && name.ends_with(&longer),
        return Names(Vec::new());
        return None;
        return None;
        Some(" ".repeat(column) + text)
        Some(first) if head.ends_with('.') => name.split(['.', '-']).next() == Some(first),
        Some(last) => name == last || name.ends_with(head),
        term = tree.expr(*inner);
        while let Some(item) = rest.next() {
        }
        }
        }
        }
        })
        };
        };
    // Anything but a name keeps its column, so that its lines still line up.
    // This only saves parsing.
    for expr in tree.exprs() {
    for expr in tree.exprs() {
    for name in elsewhere.map(|it| tokens.text(file, TokIx(it))) {
    found
    head.strip_prefix('.').or(head.strip_suffix('.'))
    if outer_part(head).is_none() && !may_spell(text, head) {
    let (file, head) = (as_file(text), head.to_string());
    let (mut found, mut heads) = (Vec::new(), BTreeSet::new());
    let (part, longer) = (outer_part(head), format!(".{head}"));
    let all = 0..tokens.toks.len() as u32;
    let Decl::Def { body, .. } = tree.decl(*tree.file.first()?) else {
    let elsewhere = all.filter(|it| part.is_some() && !heads.contains(it));
    let ends_a_pattern = |first: TokIx, last: TokIx| {
    let Expr::Lam { binders, .. } = term else {
    let file = as_file(&(" ".repeat(snippet.column as usize) + &snippet.text));
    let file = as_file(text);
    let in_patterns = patterns_in(&tree).into_iter().flatten();
    let is_head = |name: &str| match part {
    let may_have = snippet.text.contains('$') && snippet.text.contains('↦');
    let mut found = Vec::new();
    let mut term = tree.expr(*body);
    let mut words = in_patterns.map(|it| tokens.text(&file, TokIx(it)));
    let names = binders.iter().flat_map(|binder| match binder {
    let patterns = patterns_in(&tree);
    let span = |token: TokIx| Some(tokens.toks.get(token.0 as usize)?.span);
    let spelling = |token: &TokIx| tokens.text(file, *token);
    let text_of = |item: &Item| {
    let tokens = layout(&file, lex(&file).ok()?).ok()?;
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(&file, &tokens, stack).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    may_have && read_dollar_pattern(snippet, stack).unwrap_or(true)
    on_large_stack(move |stack| {
    on_large_stack(move |stack| {
    Some(found)
    Some(names.map(String::from).collect())
    Some(words.any(|word| word.len() > 1 && word.starts_with('$')))
    while let Expr::Seq(items) = term
    {
    }
    }
    }
    }
    }
    })
    })
    });
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a term has at each position of a λ or an application, from antt's parser alone.
/// `a.m.f` counts as a use of `m.f`, but not of `f`. A term that doesn't parse has no uses.
/// a tuple there. The head `f.` likewise stands for `f` and each name like `f.a` or `f-a`.
/// For each use of the name `head`, the text of its argument at `index`, which is empty if it has none.
/// other term has no binders.
/// parse has one. A use then gives that name first, then `↦` if it ends a case's pattern or an item of
/// that doesn't parse may have one.
/// The `f` of `.f` or `f.`.
/// The binders of a term that is one λ. A pattern or an implicit binder has the empty name, and any
/// The head `.f` stands for each name whose last part is `f`, wherever it is, and a term that doesn't
/// The tokens of each case's left side.
/// Whether the left side of one of the term's cases has a `$name`, which it would then bind afresh. A term
fn outer_part(head: &str) -> Option<&str> {
fn patterns_in(tree: &Cst) -> Vec<RangeInclusive<u32>> {
fn read_arguments(file: &str, head: &str, index: usize, stack: StackBudget) -> Option<Vec<String>> {
fn read_binders(file: &str, stack: StackBudget) -> Option<Vec<String>> {
fn read_dollar_pattern(snippet: &Snippet, stack: StackBudget) -> Option<bool> {
pub fn arguments(text: &str, head: &str, index: usize) -> Names {
pub fn binders(text: &str) -> Names {
pub(crate) fn has_dollar_pattern(snippet: &Snippet, stack: StackBudget) -> bool {
use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::Expr;
use antt_elab::cst::Item;
use antt_elab::cst::LamBinder;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::lex;
use antt_elab::token::TokIx;
use antt_terms::StackBudget;
use crate::outline::Names;
use crate::product::as_file;
use crate::product::may_spell;
use crate::stacks::on_large_stack;
use crate::term::Snippet;
use std::collections::BTreeSet;
use std::ops::RangeInclusive;
}
}
}
}
}
}
}
}
