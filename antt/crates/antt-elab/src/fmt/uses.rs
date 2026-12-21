


















                    continue;
                (self.edits.get(k)).is_some_and(|it| side(it).start < t.span.end)
                .collect::<String>()
                .iter()
                .map(|t| toks.written(src, *t).len())
                .replace(",}", "}")
                .sum::<usize>()
                edits.push((Span::at(end), " where".to_string()));
                edits.push((toks.span(*kw), format!("mod {own}")));
                end: at.end - new.end + old.end,
                false => !replaced(t),
                false => format!("{begins}{written}{tail}"),
                false => key(&read, 0, alias),
                FieldDecl::Field { opened, .. } => opened.as_ref()?.list.as_ref(),
                FieldDecl::Fixity(_) => None,
                let end = toks.span(TokIx(body.kw.0 - 1)).end as usize;
                let k = (self.edits).partition_point(|it| side(it).end <= t.span.start);
                let Some(own) = own.map(crate::names::written) else {
                return None;
                run.1 = last;
                run.2.extend(leaves);
                start: at.start - new.end + old.end,
                true => !toks.toks[k.saturating_sub(2)..k].iter().any(added),
                true => format!("{begins}{} use *{tail}", above(&written)),
                true => key(&above(&read), 2, alias),
                || k > first && toks.leading(k).iter().any(is_a_comment)
                || line.empty_groups().iter().any(|it| !it.groups.is_empty())
                };
            "*" => "«*»",
            (!from, "use "),
            (*from, "from "),
            (false, false) => format!("{head}.{{ {items} }}"),
            (false, true) => format!("{head} use {items}"),
            (leaf.alias).map_or(String::new(), |it| format!(" as {}", toks.written(src, it)));
            (leaf.public, "pub "),
            (leaf.rooted(src, toks), "package."),
            (leaf.unfoldable, "unfoldable "),
            (line.applied.as_ref()).map(|it| (text(cst.expr_toks(it.whole).1), it.rest.is_some()));
            (names, kind, alias, marks, *from, begins.clone())
            (run.1.0 + 1..first.0).all(parts) && !toks.leading(first).iter().any(is_a_comment)
            (Span { start, end }, String::new())
            (true, _) => head,
            .filter(|it| it.groups.len() > 1 || toks.kind(it.path) == TokKind::QName);
            .iter()
            .map(|it| last_name(toks.text(src, it.local())));
            // (`{-` would open a comment)
            _ => crate::names::written(name),
            _ => {}
            _ if *from && name == "*" => "«*»".into(),
            alone if !alone.contains('.') => alone.into(),
            continue;
            continue;
            continue;
            Decl::Module { kw, .. } => edits.push((toks.span(*kw), "mod".to_string())),
            Decl::Module { kw, .. } if toks.kind(*kw) == TokKind::Rw(Rw::Mod) => {}
            Decl::Module { kw, body, .. } if d.is_the_module_line() => {
            Decl::Use(line) => edits.extend(in_its_new_form(src, toks, line).into_iter().flatten()),
            edits.extend(without_the_closer(src, toks, *close));
            go.push(toks.span(*open));
            go.push(toks.span(*path).join(toks.span(*open)));
            if leaves.iter().any(inner)
            it.groups
            leaf.syntax || name == "_" || name.starts_with('?')
            let (start, end) = (toks.span(before).end, toks.span(close).end);
            let added = |t: &Token| t.kind == TokKind::Rw(Rw::Where) && replaced(t);
            let all = toks.toks.iter().enumerate().filter(stays);
            let inner = |it: &UseLeaf| it.syntax && it.groups.len() > 1;
            let key = match glob {
            let line = match from {
            let marks = begins.len() - usize::from(*from);
            let module = toks.written(src, *path).strip_suffix(".*")?;
            let name = last_name(toks.text(src, leaf.path));
            let names = Vec::from_iter(path.split('.').map(String::from));
            let replaced = |t: &Token| {
            let stays = |&(k, t): &(usize, &Token)| match t.kind.is_virtual() {
            let word = if go.is_empty() { " use" } else { "use" };
            lines.entry(key).or_insert((line, *from, BTreeMap::new()));
            None => (behind.entry(first_name(src, toks, line)).or_default()).extend(names),
            None => at,
            None => runs.push((first, last, leaves)),
            own => own,
            put.extend([(line.kw, "from".into()), (*dot, word.into())]);
            put.extend([(line.kw, "from".into()), (*path, format!("{module} use *"))]);
            return None;
            return;
            Some((old, new)) => Span {
            Some((old, new)) if at.start < new.end => old,
            Some(_) => todo.extend(names),
            Some(run) => {
            text.push(' ');
            text.split_whitespace()
            todo.extend(behind.remove(name).into_iter().flatten());
            toks.trailing(k).iter().any(is_a_comment)
            Vec::from_iter((list.items.iter()).map(|it| *it.under.first().unwrap_or(&it.name)));
            Vec::from_iter(all.map(|(_, t)| (t.kind, t.span.text(text))))
            Vec::from_iter(record.fields.items.iter().filter_map(|f| match f {
            {
            || !line.empty_groups().is_empty()
            || applied.contains(first_name(src, toks, line))
            || has_a_comment(src, toks, (first, last))
            || leaves.iter().any(odd)
            }
            }
            }
            }))
            },
            };
            };
            };
            };
        && (above.iter().skip_while(|it| !is_a_comment(it))).all(is_a_comment);
        (false, _) => (start, ""),
        (false, false) if !src[end..].starts_with('}') => (start, " "),
        (it.whole(src, toks), it.alias.map(text), form)
        (line.2.entry((an_operator, name.to_string(), alias))).or_insert(format!("{shown}{tail}"));
        (true, false) => (at.start as usize, ""),
        (true, false) if at.text(src).ends_with([')', '}']) => (at.start as usize, " "),
        (true, true) => (start - 1, ""),
        (Vec::from_iter(path), text(it.local()))
        .chain(comments))
        .chain(lists.map(|it| format!("{it:?}")))
        // (`T._` and `T.?x` have no flat form)
        // (a closer may stand at its block's column: a space keeps the rest a continuation line)
        // (a long path over thousands of groups would be written out for each)
        // (behind a dot it may have stood without the escape that it needs alone)
        // (right behind a name `--` begins no comment)
        // (two brackets that touch leave one space)
        ];
        _ => false,
        _ => Vec::new(),
        _ if line.from.is_some() => return None,
        Decl::Open(line) => vec![&line.using],
        Decl::Record(record) => {
        edits.extend(stars.map(|t| (toks.span(t), "«*»".to_string())));
        edits.extend(without_the_closer(src, toks, list.close));
        edits.push((old, Span::new(start, text.len())));
        edits.push(gone(src, toks.span(list.open)));
        false => gone(src, toks.span(close)),
        first.0 -= 1;
        first.dedup();
        from = end;
        from = old.end as usize;
        go.extend([it.open, it.close].map(|t| toks.span(t)));
        if !a_blank && written == words(&new.concat()) {
        if !it.fits_a_from_line(toks) {
        if all.insert(name) {
        if glob || leaf.groups.is_empty() {
        if let UseTree::Group { close, .. } = tree {
        if let UseTree::Group { path, open, .. } = tree {
        if line.applied.is_some()
        if nested.map(path).sum::<usize>() > 32 * written.len() {
        if src[end..].starts_with("--") && !text.ends_with(char::is_whitespace) {
        let (first, last) = with_its_marks(toks, line);
        let (start, end) = (from.max(at.start as usize), from.max(at.end as usize));
        let a_blank = (first.0 + 1..=last.0).any(|k| !toks.leading(TokIx(k)).is_empty());
        let above = |whole: &'_ str| whole.rsplit_once('.').map_or("", |it| it.0).to_string();
        let alias = leaf.alias.map(|it| toks.text(src, it));
        let an_operator = antt_text::atoms::has_a_hole(name);
        let before = self.edits.partition_point(|(_, new)| new.start <= at.start);
        let before = src[..old.start as usize].rsplit('\n').next().unwrap_or("");
        let begins = [
        let begins = text.len();
        let begins: String = begins.iter().filter(|it| it.0).map(|it| it.1).collect();
        let Decl::Use(line) = d else { continue };
        let Decl::Use(line) = d else { return None };
        let Decl::Use(line) = d else { return };
        let ends = [line.leaves(false, false), line.empty_groups()];
        let ends = ends.map(|all| Vec::from_iter(all.iter().map(leaf)));
        let follows = |run: &&mut (TokIx, TokIx, _)| {
        let form = (it.syntax, it.rooted(src, toks), glob, it.groups.is_empty());
        let given =
        let glob = it.glob(src, toks);
        let glob = leaf.glob(src, toks);
        let head = format!("{begins}{}", above(&written));
        let inner = leaf.groups[1..].iter().map(|t| toks.written(src, *t));
        let items = Vec::from_iter(items.into_values()).join(", ");
        let key = |path: &str, kind: u8, alias| {
        let leaves = line.leaves(false, false);
        let leaves = line.leaves(public, unfoldable);
        let leaves = Vec::from_iter(leaves.into_iter().map(|it| (it, line.from.is_some())));
        let line = line.or_insert((head, *from, BTreeMap::new()));
        let line = lines.entry(key(&above(&read), 1, None));
        let mut first =
        let name = last_name(&read);
        let names = leaves
        let nested = (leaves.iter().map(|it| &it.0))
        let new = sorted(src, toks, &leaves);
        let odd = |leaf: &UseLeaf| {
        let old = toks.span(first).join(toks.span(last));
        let own = match toks.written(src, leaf.path) {
        let parts = (leaf.groups.iter().chain([&leaf.path])).chain(&star);
        let parts = |k| toks.kind(TokIx(k)) == TokKind::VSep;
        let path = it.under.iter().chain([&it.name]).map(|t| text(*t));
        let path = |it: &UseLeaf| {
        let read = leaf.whole(src, toks);
        let rest = |text, toks: &Tokens, side: fn(&(Span, Span)) -> Span| {
        let shown = match toks.written(src, leaf.path) {
        let spaced = start == from && from > 0 && text.ends_with(' ');
        let star = leaf.star_apart(src, toks);
        let stars = first.into_iter().filter(|t| toks.written(src, *t) == "*");
        let start = text.len();
        let tail =
        let words = |text: &str| {
        let written = Vec::from_iter(parts.map(|t| toks.written(src, *t))).join(".");
        let written = words(old.text(src));
        made.push((Span::new(start, end), Span::new(begins, text.len())));
        match (items.is_empty(), from) {
        match before.checked_sub(1).map(|k| self.edits[k]) {
        match d {
        match line.applied {
        match runs.last_mut().filter(follows) {
        put.push((leaf.path, Vec::from_iter(inner.chain([own])).join(".")));
        rest(src, old, |it| it.0) == rest(&self.text, new, |it| it.1)
        Some(format!("{given:?} {ends:?}"))
        Some(Trivium::Comment(at)) => column(at.start) > column(toks.span(first).start),
        text += &new.join(&format!("\n{}", " ".repeat(before.chars().count())));
        text += &src[from..old.start as usize];
        text += &src[from..start];
        text += if new == " " && spaced { "" } else { &new };
        Trivium::Blank(_) => None,
        Trivium::Comment(at) => Some(at.text(src).to_string()),
        true => {
        UseTree::Group { dot, open, .. } => {
        UseTree::Leaf { .. } => {}
        UseTree::Leaf { path, .. } if line.applied.is_none() => {
        {
        || (first.0..=last.0).map(TokIx).any(|k| {
        || above.last().is_some_and(is_a_comment) && !opens_the_file
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        };
        };
        };
    (!edits.is_empty()).then_some(Rewritten { text, edits })
    (first, last)
    (lines
    (Span::new(start, end), new.to_string())
    .collect()
    // (each leaf with whether its line begins with `from`)
    /// what was replaced, each with the place of what stands for it in `text`
    /// Where `at`, a place in `text`, came from.
    /// Whether `new`, the tokens of `text`, are those of the old text where nothing was replaced, in the same blocks. (But for the empty block of a `where` that was added.)
    all
    antt_text::show::first_name(toks.text(src, line.tree.span_tokens().0))
    below
    comma.into_iter().chain([brace]).collect()
    cst.decls.iter().flat_map(|d| match d {
    cst.each_header_line(|public, unfoldable, d| {
    cst: &Cst,
    edits.extend((put.into_iter().filter(changes)).map(|(t, new)| (toks.span(t), new)));
    edits.extend(go.into_iter().map(|at| gone(src, at)));
    edits.sort_by_key(|it| (it.0.start, it.0.end));
    edits: Vec<(Span, Span)>,
    for (at, new) in edits {
    for (first, last, leaves) in runs {
    for (leaf, from) in leaves {
    for d in &cst.decls {
    for d in &cst.decls {
    for leaf in leaves.iter().filter(|it| !it.groups.is_empty()) {
    for list in lists_of_opens(cst).filter(|it| it.open != it.kw) {
    for tree in &line.below {
    for tree in line.below.iter().chain([&line.tree]) {
    if let Some(it) = line.applied.as_ref().filter(parenthesized) {
    let (mut behind, mut todo) = (TextMap::<&str, Vec<&str>>::default(), Vec::new());
    let (mut first, last) = line.span_tokens();
    let (mut put, mut go) = (Vec::<(TokIx, String)>::new(), Vec::new());
    let (mut text, mut edits, mut from) = (String::new(), Vec::new(), 0);
    let (mut text, mut made, mut from) = (String::new(), Vec::new(), 0);
    let (start, new) = match (heads, ends) {
    let a_mark = |k| matches!(toks.kind(TokIx(k)), TokKind::Rw(Rw::Pub | Rw::Unfoldable));
    let above = toks.leading(first);
    let applied = names_of_applied_modules(src, toks, cst);
    let before = TokIx(close.0 - 1);
    let below = match next.and_then(|k| toks.leading(k).iter().find(|it| is_a_comment(it))) {
    let brace = match super::binders::no_comment_between(toks, before.0, close.0) {
    let changes = |(t, new): &(TokIx, String)| toks.written(src, *t) != new;
    let column = |at: u32| at as usize - src[..at as usize].rfind('\n').map_or(0, |it| it + 1);
    let comma = (toks.kind(before) == TokKind::Comma).then(|| (toks.span(before), String::new()));
    let comments = toks.trivia.iter().filter_map(|it| match it {
    let end = src.len() - src[at.end as usize..].trim_start_matches(' ').len();
    let ends = end == src.len() || src[end..].starts_with('\n');
    let field = |it: &UsingItem| {
    let heads = src[..start].ends_with('\n');
    let leaf = |it: &UseLeaf| {
    let leaves = line.leaves(false, false);
    let line = |(head, from, items): (String, bool, BTreeMap<_, String>)| {
    let lines = cst.decls.iter().filter_map(|d| {
    let lists = lists_of_opens(cst).map(|it| Vec::from_iter(it.items.iter().map(field)));
    let mut all = TextSet::default();
    let mut edits = Vec::new();
    let mut edits = Vec::new();
    let mut lines = BTreeMap::<_, (String, bool, BTreeMap<_, String>)>::new();
    let mut runs: Vec<(TokIx, TokIx, Vec<_>)> = Vec::new();
    let next = (last.0 + 1..toks.len() as u32).map(TokIx);
    let next = next.into_iter().find(|k| !toks.kind(*k).is_virtual());
    let opens_the_file = (0..first.0).all(|k| toks.kind(TokIx(k)).is_virtual())
    let parenthesized = |it: &&crate::cst::Applied| toks.kind(it.open) == TokKind::LParen;
    let start = src[..at.start as usize].trim_end_matches(' ').len();
    let text = |t: TokIx| toks.text(src, t);
    lines.into_values().map(line).collect()
    match &line.tree {
    matches!(it, Trivium::Comment(_))
    own: Option<&str>,
    path.rsplit('.').next().expect("a path has a name")
    pub(crate) fn back(&self, at: Span) -> Span {
    pub(crate) fn keeps_the_rest(&self, (src, old): (&str, &Tokens), new: &Tokens) -> bool {
    pub(crate) text: String,
    Rewritten { text, edits: made }
    Some(edits)
    src: &str,
    text += &src[from..];
    text += &src[from..];
    toks: &Tokens,
    while first.0 > 0 && a_mark(first.0 - 1) {
    while let Some(name) = todo.pop() {
    }
    }
    }
    }
    }
    }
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
    });
    });
    });
    };
    };
    };
    };
    };
    };
) -> Rewritten {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// TODO: delete this once every file has the new forms
//! One form for the header's `use` lines: a flat line for each path, the lines and their names sorted (spec §7.5). It is for lines whose order the checker does not go by.
/// `None`: the lines have that form. A line stays as and where it is if it applies a module or begins with a name that such a line brings, if it brings syntax, or has an empty group or a comment.
/// `src` with its imports in the forms `from a.b use c`, `use a.b t` and `open r use c`, in place, comments kept, and `mod` for `module` (on the file's own line only if `own`, the module's
/// A leaf keeps the form of its line.
/// A text with some stretches written otherwise.
/// It parts the runs that are sorted, as a `mod` or `module` line does, and a comment that stands by itself.
/// last name, is given). A line stays if an inner group is empty or brings syntax, or its arguments need the parentheses.
/// The edit that removes the bracket at `at`, with the spaces or the line that it leaves over.
/// The edits that give `line` its new form, if it has one.
/// The edits that remove a list's closing brace, with the comma before it, and with the line's end before it if no comment stands there.
/// The lines that bring `leaves`: of one path the module's line, then its items', operators last, then its glob. They are ordered and told apart by the names as they are read, whatever escapes are written.
/// The names that lines which apply a module bring, and those that lines bring which begin with one of them. The checker reads such lines in their order.
/// What each import brings, line by line and whatever its form, and the comments.
/// Whether a comment stands in the line, behind it, indented below it, or right above it. (One that opens the file is the file's, up to a blank line.)
fn first_name<'s>(src: &'s str, toks: &'s Tokens, line: &UseDecl) -> &'s str {
fn gone(src: &str, at: Span) -> (Span, String) {
fn has_a_comment(src: &str, toks: &Tokens, (first, last): (TokIx, TokIx)) -> bool {
fn in_its_new_form(src: &str, toks: &Tokens, line: &UseDecl) -> Option<Vec<(Span, String)>> {
fn is_a_comment(it: &Trivium) -> bool {
fn last_name(path: &str) -> &str {
fn lists_of_opens(cst: &Cst) -> impl Iterator<Item = &UsingList> {
fn names_of_applied_modules<'s>(src: &'s str, toks: &'s Tokens, cst: &Cst) -> TextSet<&'s str> {
fn sorted(src: &str, toks: &Tokens, leaves: &[(UseLeaf, bool)]) -> Vec<String> {
fn with_its_marks(toks: &Tokens, line: &UseDecl) -> (TokIx, TokIx) {
fn without_the_closer(src: &str, toks: &Tokens, close: TokIx) -> Vec<(Span, String)> {
impl Rewritten {
pub(crate) fn brought_and_comments(src: &str, toks: &Tokens, cst: &Cst) -> Vec<String> {
pub(crate) fn in_one_form(src: &str, toks: &Tokens, cst: &Cst) -> Option<Rewritten> {
pub(crate) fn with_no_brackets(
pub(crate) struct Rewritten {
use crate::cst::{Cst, Decl, FieldDecl, UseDecl, UseLeaf, UseTree, UsingItem, UsingList};
use crate::hash::{TextMap, TextSet};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use std::collections::BTreeMap;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
