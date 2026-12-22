








                        .collect(),
                        .map(|a| shown_pattern(el, own, a))
                    (None, _) => return None,
                    (None, Spelling::OutOfReach(ways)) => from_a_library(&ways.first()?.path()),
                    (Some(text), _) => crate::names::written(&text).into_owned(),
                    c.data,
                    data,
                    format!("({s})")
                    None => (ArgPat::written_and_passed_over(pats).0.iter())
                    s
                    seen.texts_before_a_constructor(sort).find(as_a_qualifier),
                    Some(args) => args.into_iter().map(|a| pat(el, own, a, true)).collect(),
                    sort: decl.con(c).sort,
                "{} = {}",
                (written.iter()).fold(con, |s, a| s + " " + &shown_pattern(el, own, a))
                );
                crate::names::record_pattern(parts, labels.rest)
                crate::names::shown(el.text(n.tok)),
                false => crate::names::written(whole).into_owned(),
                format!("({})", ps.join(" , "))
                if atom && !args.is_empty() {
                inside.map_or(whole.clone(), str::to_string)
                let (con, span, pats) = (case.con.clone(), case.con_span, case.pats.clone());
                let (data, text) = (
                let (written, _) = ArgPat::written_and_passed_over(&case.pats);
                let args: Vec<String> = match el.arguments_as_written(p) {
                let by_a_line = || seen.by_a_line(place, Referent::Sort(sort));
                let con = head_as_a_term(el, (con, own), *span);
                let inside = whole.strip_prefix('(').and_then(|it| it.strip_suffix(')'));
                let label = |t| el.named_at(t).spelled().to_string();
                let mark = seen.out_of_reach_mark(whole);
                let parts = labels.iter().zip(ps);
                let parts = parts.map(|(t, p)| (label(*t), pat(el, own, p, false)));
                let ps: Vec<String> = ps.iter().map(|p| pat(el, own, p, false)).collect();
                let s = args.iter().fold(con, |s, a| s + " " + a);
                let sort = antt_terms::syntax::SortRef {
                let text = match (text, way) {
                let text = text.map(Into::into).or_else(by_a_line);
                let whole = shown_pattern(el, own, &ArgPat::Explicit(Pat::Con { con, span, pats }));
                mark
                marks.borrow_mut().push(mark.clone());
                None => whole,
                pat(el, own, p, false)
                Some(behind) => return Some(behind),
                Some(format!("{text}.{own}"))
                true => crate::names::written_behind_package(whole),
                }
                } else {
                };
                };
                };
            !hidden(first)
            ),
            _ => behind_its_type().unwrap_or_else(|| {
            _ => None,
            _ if case.con == PatHead::Rest => con,
            antt_text::atoms::has_a_hole,
            el.module_prefix_of(&row)? != (0, 0) && !el.seen.keeps_to_the_blocks(&el.place());
            false => crate::names::written(&path).into_owned(),
            false => text.clone(),
            false => {
            format_args!(
            g.map_or("", |g| antt_text::names::bare(el.seen.row(*g).name)),
            let first = text.split('.').next().unwrap_or(text);
            match behind_its_type() {
            match seen.hides_a_library(place, crate::session::PRIM_MODULE_NAME) {
            n.instance,
            None => from_a_library(whole),
            None => None,
            None => whole,
            Pat::Anon(_) => "_".to_string(),
            Pat::Con { con, span, pats } => {
            Pat::Record(_, labels, ps) => {
            Pat::Tuple(ps) => {
            Pat::Tuple(ps) if ps.is_empty() => "_".to_string(),
            Pat::Var(x) if el.binder_id(*x).is_inserted() => "_".to_string(),
            Pat::Var(x) | Pat::Hyp(x, _) => crate::names::shown(el.text(*x)).into_owned(),
            PatHead::Con(all) => all.first(),
            PatHead::Def(g) | PatHead::As(g, _) => Some(g),
            return Some(format!("{}.{own}", crate::names::written(text)));
            return text;
            Some(behind) => return Some(behind),
            Some(Spelling::Through(path)) => Some(format!("{}.{own}", from_a_library(&path))),
            Some(Spelling::Through(path)) if !shared() => from_a_library(&path),
            Some(way) => {
            true => crate::names::written_behind_package(&path),
            true => format!("{path}{}", crate::names::written(name)),
            true => {
            |message| message.add_aside(&crate::matter::a_motive_binds_the_indices_first(indices)),
            || crate::elab::shows::own_item_named(seen, bare)
            || seen.header_brings(bare);
            || Some(crate::matter::Added::AMotiveBindsTheIndicesFirst { indices }),
            }
            }
            }
            }
            }
            }
            }
            }
            }),
        && !super::scan::holds_an_elim(el.ast, body, &[])
        && let Some(name) = seen.by_a_line(place, Referent::Con(c))
        && refusal.kind == EK::TypeMismatch
        (binds, body) = (binds + binders.len(), *under);
        (whole.strip_prefix(crate::session::PRIM_PREFIX)).filter(|b| !b.contains('.'))
        ),
        );
        );
        .unwrap_or_else(|| crate::names::written(seen.row(g).name).into_owned());
        // (A constructor of this module whose bare name is hidden or taken stands behind its type, as in a printed term. So does another module's whose name this module's own constructors share.)
        // (else it was brought under a plain name)
        // (recurses once for each level of pattern nesting)
        // (Whole where a path leads to its module: there the pattern's type tells two of one name apart. Else as a printed term writes what no path
        // leads to.)
        _ => None,
        _ => None,
        apart.then(|| el.whole_name_of(row.kernel))?
        apart: (apart != pat).then(|| el.quoted_as_kept(&apart)),
        ArgPat::Explicit(p) => pat(el, own, p, true),
        ArgPat::Named(n, p) => crate::names::brackets(
        brought.unwrap_or_else(|| match a_part {
        el.metas.probe_stack();
        false => written,
        has_a_blank: pat.split([' ', '(', ')']).any(|word| word == "_"),
        if !of_a_list && (has_a_hole(&text) || !has_a_hole(name)) {
        if let Some(text) = seen.texts(sort).find(as_a_qualifier) {
        KernelRef::Con(c) => Some(c.data),
        let (has_a_hole, name) = (
        let (path, last) = text.split_at(text.rfind('.').map_or(0, |it| it + 1));
        let a_part = of_a_list || name.split(antt_text::atoms::HOLE).any(|it| it == last);
        let apart =
        let as_a_qualifier = |text: &&str| {
        let brought = row(con).and_then(|_| constructor_to_write(el.seen, &el.place(), *g?));
        let con = head_as_a_term(el, (&case.con, own), case.con_span);
        let decl = seen.data_read(c.data)?;
        let g = match con {
        let hidden = seen.means_something_of_the_declaration(place, bare)
        let of_a_list = matches!(&*text, "[" | "," | "]");
        let own = crate::names::written(antt_text::names::bare(row.name));
        let path = seen.by_the_mounts(path);
        let row = row(con).filter(|_| own.is_none_or(|own| data(own) != data(con)))?;
        let sort = &decl.sorts[decl.con(c).sort as usize].name;
        let text = el.quoted_at(at).to_string();
        match el.patterns.is_empty() {
        match first(&path).is_some_and(|library| seen.hides_a_library(place, &library)) {
        match p {
        match seen.out_of_reach(sort) {
        None => crate::names::written(seen.row(g).name),
        None => whole,
        None if seen.short(whole).len() < whole.len() || seen.shares_with_the_header(whole) => {
        PatHead::Con(all) if all.len() == 1 => Some(el.seen.row(all[0])),
        pattern: el.quoted_as_kept(&pat),
        refusal.message.adding(
        return hidden.then(|| {
        return None;
        return Some(crate::names::written(&name).into_owned());
        return Some(match seen.out_of_reach(whole) {
        Some(_) => match behind_its_type() {
        Some(text) if !shared() => text,
        Some(written) => std::borrow::Cow::Borrowed(written.as_str()),
        true => Some(format!("({word})")),
        variable: crate::elab::shows::named_bare_with_no_whole_name(name),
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
        },
        };
        };
    (con, own): (&PatHead, Option<&PatHead>),
    (path != row.name || path.contains('.')).then(|| crate::names::written(path).into_owned())
    // (a path that begins with a library's name)
    // (at an operator's place stands its first part alone)
    // (No part of an operator's name holds a `.`, a `◌` or a `‹`: of a path, an operator's own name or a mark the question is not asked, which saves a read.)
    // (The first name of a way, or the whole of a bare one, must not be hidden where a pattern stands. A parameter of the blocks around the declaration hides a constructor
    // (The prelude's names are in scope unasked; one that something nearer is spelled like is written behind `Prim`. A module below `Prim`,
    // (Two constructors of another module that share a name share their whole name. The header's texts go by that name, and so does the way through a
    // module that passes an item on: so either may be the other constructor's. Such a one is written behind its data type, as in a printed term.)
    // of its spelling, and so does a `where`-bound function above the function in its block. Every `where`-bound function of the declaration counts here, also one that the
    // of the declaration hides, or, where no path leads to it, through a module that passes it on. `None` if it can be written in neither way.
    // pattern cannot see, which costs a longer print.)
    // such as `Prim.Native.Nat`, is not the prelude.)
    // The constructor behind its data type, `M.z`, which is read wherever the type is. The type stands in the best way that nothing
    at: crate::span::Span,
    Case {
    el: &Elab<'_>,
    el: &Elab<'_>,
    fn pat(el: &Elab<'_>, own: Option<&PatHead>, p: &Pat, atom: bool) -> String {
    g: GlobalId,
    g: GlobalId,
    g: GlobalId,
    if (1..=indices).contains(&binds)
    if let Some(bare) =
    if path == &**whole {
    if row.name.contains('.')
    indices: usize,
    let (mut binds, mut body) = (0, motive);
    let (pat, apart) = (shown(Some(&case.con)), shown(None));
    let behind_its_type = || {
    let data = |it| match row(it)?.kernel {
    let first = |path: &str| path.split_once('.').map(|(first, _)| first.to_string());
    let free = |path: &&str| !hidden(&first(path).unwrap_or_else(|| path.to_string()));
    let from_a_library = |path: &str| {
    let hidden = |name: &str| seen.means_something_of_the_declaration(place, name);
    let KernelRef::Con(c) = row.kernel else {
    let marks = std::cell::RefCell::new(Vec::new());
    let path = match seen.texts(whole).find(free) {
    let row = seen.row(g);
    let row = |it: &PatHead| match it {
    let shared = || seen.short(whole).len() == whole.len() && seen.con_shares_its_name(c);
    let shown = |own| {
    let whole = &seen.data_read(c.data)?.con(c).name;
    let whole = || {
    let word = match &written {
    let written = constructor_as_written(seen, place, g, &marks)
    let written = constructor_by_a_name(seen, place, g, marks);
    let written = || {
    marks.borrow().is_empty().then_some(written)
    marks: &std::cell::RefCell<Vec<String>>,
    marks: &std::cell::RefCell<Vec<String>>,
    match !word.contains(['.', antt_text::atoms::HOLE, '‹']) && seen.names_a_part_at(place, &word)
    match a {
    motive: TmRef,
    mut refusal: ElabError,
    place: &crate::elab::shows::Place,
    place: &crate::elab::shows::Place,
    place: &crate::elab::shows::Place,
    refusal
    seen: crate::elab::shows::seen::Seen<'_>,
    seen: crate::elab::shows::seen::Seen<'_>,
    seen: crate::elab::shows::seen::Seen<'_>,
    use antt_text::{copy::Referent, show::Spelling};
    use crate::ast::{ArgPat, Pat};
    use crate::ast::{ArgPat, Pat};
    while let Tm::Lam(binders, under) = el.ast.get(body) {
    whole().map_or_else(written, |it| el.whole_name_said(it))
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
#[inline(never)]
) -> ElabError {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Words on an `elim` expression and on a recursive call, made from the text.
/// [`constructor_as_written`], before the parentheses. `None`: by its own bare name.
/// `case` of an `elim` on the variable `name`, as a datum of a message.
/// `own`: a constructor whose type is taken to have them.
/// `refusal`, of `motive`, with an aside if it is a mismatch in a λ that binds no more names than there are `indices`. (Not where the λ holds an `elim`, whose cases may bind the rest.)
/// An argument pattern as the term it matches, in the user's names.
/// How the constructor `g` is written in the clauses of the declaration at `place`. What a message proposes is there to be pasted, and a pattern is read
/// How the file can write the constructor `g` in a pattern of the declaration at `place`, if it can ([`constructor_as_written`]).
/// it is put on `marks` too. One bare word that is a part of the name of an operator in scope, `x` under `◌x◌`, would be read as the part: it stands in
/// parentheses, `(x)`, as in a printed term.
/// proposed line takes from a constructor's field name is not seen here.) Where the answer is a mark, which nobody can write,
/// The head of a pattern as a term writes it: by its whole path if its type takes parameters of a block around, which need not be those of the value.
/// under the variables of the patterns before it. So a qualifier, or a bare name, that something of the declaration's own is spelled like, or that a reader takes for something of the declaration's or of the file's, is not written: the next
/// way to write the constructor counts, and for one of this module that is `D.c`, behind its data type. And a whole name whose first segment something nearer is spelled like is written behind `package.`. (A variable that the
fn constructor_as_written(
fn constructor_by_a_name(
fn head_as_a_term(
fn shown_pattern(el: &Elab<'_>, own: Option<&PatHead>, a: &crate::ast::ArgPat) -> String {
pub(crate) fn case_as_data(el: &Elab<'_>, name: &str, case: &crate::ast::Case) -> Case {
pub(crate) fn constructor_to_write(
pub(crate) fn with_what_a_motive_binds(
use crate::ast::{GlobalId, PatHead, Tm, TmRef};
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::{Elab, KernelRef};
use crate::matter::scrutinee_in_case::Case;
}
}
}
}
}
}
}
