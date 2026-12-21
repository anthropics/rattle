// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One form for the header's `use` lines: a flat line for each path, the lines and their names sorted (spec §7.5). It is for lines whose order the checker does not go by.

use crate::cst::{Cst, Decl, FieldDecl, UseDecl, UseLeaf, UseTree, UsingItem, UsingList};
use crate::hash::{TextMap, TextSet};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use std::collections::BTreeMap;

/// A text with some stretches written otherwise.
pub(crate) struct Rewritten {
    pub(crate) text: String,
    /// what was replaced, each with the place of what stands for it in `text`
    edits: Vec<(Span, Span)>,
}

impl Rewritten {
    /// Whether `new`, the tokens of `text`, are those of the old text where nothing was replaced, in the same blocks. (But for the empty block of a `where` that was added.)
    pub(crate) fn keeps_the_rest(&self, (src, old): (&str, &Tokens), new: &Tokens) -> bool {
        let rest = |text, toks: &Tokens, side: fn(&(Span, Span)) -> Span| {
            let replaced = |t: &Token| {
                let k = (self.edits).partition_point(|it| side(it).end <= t.span.start);
                (self.edits.get(k)).is_some_and(|it| side(it).start < t.span.end)
            };
            let added = |t: &Token| t.kind == TokKind::Rw(Rw::Where) && replaced(t);
            let stays = |&(k, t): &(usize, &Token)| match t.kind.is_virtual() {
                true => !toks.toks[k.saturating_sub(2)..k].iter().any(added),
                false => !replaced(t),
            };
            let all = toks.toks.iter().enumerate().filter(stays);
            Vec::from_iter(all.map(|(_, t)| (t.kind, t.span.text(text))))
        };
        rest(src, old, |it| it.0) == rest(&self.text, new, |it| it.1)
    }

    /// Where `at`, a place in `text`, came from.
    pub(crate) fn back(&self, at: Span) -> Span {
        let before = self.edits.partition_point(|(_, new)| new.start <= at.start);
        match before.checked_sub(1).map(|k| self.edits[k]) {
            None => at,
            Some((old, new)) if at.start < new.end => old,
            Some((old, new)) => Span {
                start: at.start - new.end + old.end,
                end: at.end - new.end + old.end,
            },
        }
    }
}

/// `src` with its imports in the forms `from a.b use c`, `use a.b t` and `open r use c`, in place, comments kept, and `mod` for `module` (on the file's own line only if `own`, the module's
/// last name, is given). A line stays if an inner group is empty or brings syntax, or its arguments need the parentheses.
// TODO: delete this once every file has the new forms
pub(crate) fn with_no_brackets(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    own: Option<&str>,
) -> Rewritten {
    let mut edits = Vec::new();
    for list in lists_of_opens(cst).filter(|it| it.open != it.kw) {
        edits.push(gone(src, toks.span(list.open)));
        edits.extend(without_the_closer(src, toks, list.close));
        let mut first =
            Vec::from_iter((list.items.iter()).map(|it| *it.under.first().unwrap_or(&it.name)));
        first.dedup();
        let stars = first.into_iter().filter(|t| toks.written(src, *t) == "*");
        edits.extend(stars.map(|t| (toks.span(t), "«*»".to_string())));
    }
    for d in &cst.decls {
        match d {
            Decl::Use(line) => edits.extend(in_its_new_form(src, toks, line).into_iter().flatten()),
            Decl::Module { kw, .. } if toks.kind(*kw) == TokKind::Rw(Rw::Mod) => {}
            Decl::Module { kw, body, .. } if d.is_the_module_line() => {
                let Some(own) = own.map(crate::names::written) else {
                    continue;
                };
                let end = toks.span(TokIx(body.kw.0 - 1)).end as usize;
                edits.push((toks.span(*kw), format!("mod {own}")));
                edits.push((Span::at(end), " where".to_string()));
            }
            Decl::Module { kw, .. } => edits.push((toks.span(*kw), "mod".to_string())),
            _ => {}
        }
    }
    edits.sort_by_key(|it| (it.0.start, it.0.end));
    let (mut text, mut made, mut from) = (String::new(), Vec::new(), 0);
    for (at, new) in edits {
        let (start, end) = (from.max(at.start as usize), from.max(at.end as usize));
        // (two brackets that touch leave one space)
        let spaced = start == from && from > 0 && text.ends_with(' ');
        text += &src[from..start];
        let begins = text.len();
        text += if new == " " && spaced { "" } else { &new };
        // (right behind a name `--` begins no comment)
        if src[end..].starts_with("--") && !text.ends_with(char::is_whitespace) {
            text.push(' ');
        }
        made.push((Span::new(start, end), Span::new(begins, text.len())));
        from = end;
    }
    text += &src[from..];
    Rewritten { text, edits: made }
}

fn lists_of_opens(cst: &Cst) -> impl Iterator<Item = &UsingList> {
    cst.decls.iter().flat_map(|d| match d {
        Decl::Open(line) => vec![&line.using],
        Decl::Record(record) => {
            Vec::from_iter(record.fields.items.iter().filter_map(|f| match f {
                FieldDecl::Field { opened, .. } => opened.as_ref()?.list.as_ref(),
                FieldDecl::Fixity(_) => None,
            }))
        }
        _ => Vec::new(),
    })
}

/// What each import brings, line by line and whatever its form, and the comments.
pub(crate) fn brought_and_comments(src: &str, toks: &Tokens, cst: &Cst) -> Vec<String> {
    let text = |t: TokIx| toks.text(src, t);
    let leaf = |it: &UseLeaf| {
        let glob = it.glob(src, toks);
        let form = (it.syntax, it.rooted(src, toks), glob, it.groups.is_empty());
        (it.whole(src, toks), it.alias.map(text), form)
    };
    let lines = cst.decls.iter().filter_map(|d| {
        let Decl::Use(line) = d else { return None };
        let given =
            (line.applied.as_ref()).map(|it| (text(cst.expr_toks(it.whole).1), it.rest.is_some()));
        let ends = [line.leaves(false, false), line.empty_groups()];
        let ends = ends.map(|all| Vec::from_iter(all.iter().map(leaf)));
        Some(format!("{given:?} {ends:?}"))
    });
    let field = |it: &UsingItem| {
        let path = it.under.iter().chain([&it.name]).map(|t| text(*t));
        (Vec::from_iter(path), text(it.local()))
    };
    let lists = lists_of_opens(cst).map(|it| Vec::from_iter(it.items.iter().map(field)));
    let comments = toks.trivia.iter().filter_map(|it| match it {
        Trivium::Comment(at) => Some(at.text(src).to_string()),
        Trivium::Blank(_) => None,
    });
    (lines
        .chain(lists.map(|it| format!("{it:?}")))
        .chain(comments))
    .collect()
}

/// The edit that removes the bracket at `at`, with the spaces or the line that it leaves over.
fn gone(src: &str, at: Span) -> (Span, String) {
    let start = src[..at.start as usize].trim_end_matches(' ').len();
    let end = src.len() - src[at.end as usize..].trim_start_matches(' ').len();
    let heads = src[..start].ends_with('\n');
    let ends = end == src.len() || src[end..].starts_with('\n');
    let (start, new) = match (heads, ends) {
        (true, true) => (start - 1, ""),
        // (a closer may stand at its block's column: a space keeps the rest a continuation line)
        (true, false) if at.text(src).ends_with([')', '}']) => (at.start as usize, " "),
        (true, false) => (at.start as usize, ""),
        (false, false) if !src[end..].starts_with('}') => (start, " "),
        (false, _) => (start, ""),
    };
    (Span::new(start, end), new.to_string())
}

/// The edits that give `line` its new form, if it has one.
fn in_its_new_form(src: &str, toks: &Tokens, line: &UseDecl) -> Option<Vec<(Span, String)>> {
    let mut edits = Vec::new();
    let (mut put, mut go) = (Vec::<(TokIx, String)>::new(), Vec::new());
    let parenthesized = |it: &&crate::cst::Applied| toks.kind(it.open) == TokKind::LParen;
    if let Some(it) = line.applied.as_ref().filter(parenthesized) {
        if !it.fits_a_from_line(toks) {
            return None;
        }
        go.extend([it.open, it.close].map(|t| toks.span(t)));
    }
    let leaves = line.leaves(false, false);
    match &line.tree {
        _ if line.from.is_some() => return None,
        UseTree::Leaf { path, .. } if line.applied.is_none() => {
            let module = toks.written(src, *path).strip_suffix(".*")?;
            put.extend([(line.kw, "from".into()), (*path, format!("{module} use *"))]);
        }
        UseTree::Leaf { .. } => {}
        UseTree::Group { dot, open, .. } => {
            let inner = |it: &UseLeaf| it.syntax && it.groups.len() > 1;
            if leaves.iter().any(inner)
                || line.empty_groups().iter().any(|it| !it.groups.is_empty())
            {
                return None;
            }
            let word = if go.is_empty() { " use" } else { "use" };
            put.extend([(line.kw, "from".into()), (*dot, word.into())]);
            go.push(toks.span(*open));
        }
    }
    for leaf in leaves.iter().filter(|it| !it.groups.is_empty()) {
        let own = match toks.written(src, leaf.path) {
            "*" => "«*»",
            own => own,
        };
        let inner = leaf.groups[1..].iter().map(|t| toks.written(src, *t));
        put.push((leaf.path, Vec::from_iter(inner.chain([own])).join(".")));
    }
    for tree in &line.below {
        if let UseTree::Group { path, open, .. } = tree {
            go.push(toks.span(*path).join(toks.span(*open)));
        }
    }
    let changes = |(t, new): &(TokIx, String)| toks.written(src, *t) != new;
    edits.extend((put.into_iter().filter(changes)).map(|(t, new)| (toks.span(t), new)));
    edits.extend(go.into_iter().map(|at| gone(src, at)));
    for tree in line.below.iter().chain([&line.tree]) {
        if let UseTree::Group { close, .. } = tree {
            edits.extend(without_the_closer(src, toks, *close));
        }
