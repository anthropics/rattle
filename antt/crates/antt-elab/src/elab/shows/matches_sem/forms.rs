// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on an `elim` expression and on a recursive call, made from the text.

use crate::ast::{GlobalId, PatHead, Tm, TmRef};
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::{Elab, KernelRef};
use crate::matter::scrutinee_in_case::Case;

/// How the file can write the constructor `g` in a pattern of the declaration at `place`, if it can ([`constructor_as_written`]).
pub(crate) fn constructor_to_write(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
) -> Option<String> {
    let marks = std::cell::RefCell::new(Vec::new());
    let written = constructor_as_written(seen, place, g, &marks)
        .unwrap_or_else(|| crate::names::written(seen.row(g).name).into_owned());
    marks.borrow().is_empty().then_some(written)
}

/// `refusal`, of `motive`, with an aside if it is a mismatch in a λ that binds no more names than there are `indices`. (Not where the λ holds an `elim`, whose cases may bind the rest.)
#[cold]
#[inline(never)]
pub(crate) fn with_what_a_motive_binds(
    el: &Elab<'_>,
    motive: TmRef,
    indices: usize,
    mut refusal: ElabError,
) -> ElabError {
    let (mut binds, mut body) = (0, motive);
    while let Tm::Lam(binders, under) = el.ast.get(body) {
        (binds, body) = (binds + binders.len(), *under);
    }
    if (1..=indices).contains(&binds)
        && refusal.kind == EK::TypeMismatch
        && !super::scan::holds_an_elim(el.ast, body, &[])
    {
        refusal.message.adding(
            || Some(crate::matter::Added::AMotiveBindsTheIndicesFirst { indices }),
            |message| message.add_aside(&crate::matter::a_motive_binds_the_indices_first(indices)),
        );
    }
    refusal
}

/// How the constructor `g` is written in the clauses of the declaration at `place`. What a message proposes is there to be pasted, and a pattern is read
/// under the variables of the patterns before it. So a qualifier, or a bare name, that something of the declaration's own is spelled like, or that a reader takes for something of the declaration's or of the file's, is not written: the next
/// way to write the constructor counts, and for one of this module that is `D.c`, behind its data type. And a whole name whose first segment something nearer is spelled like is written behind `package.`. (A variable that the
/// proposed line takes from a constructor's field name is not seen here.) Where the answer is a mark, which nobody can write,
/// it is put on `marks` too. One bare word that is a part of the name of an operator in scope, `x` under `◌x◌`, would be read as the part: it stands in
/// parentheses, `(x)`, as in a printed term.
fn constructor_as_written(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
    marks: &std::cell::RefCell<Vec<String>>,
) -> Option<String> {
    let written = constructor_by_a_name(seen, place, g, marks);
    let word = match &written {
        Some(written) => std::borrow::Cow::Borrowed(written.as_str()),
        None => crate::names::written(seen.row(g).name),
    };
    // (No part of an operator's name holds a `.`, a `◌` or a `‹`: of a path, an operator's own name or a mark the question is not asked, which saves a read.)
    match !word.contains(['.', antt_text::atoms::HOLE, '‹']) && seen.names_a_part_at(place, &word)
    {
        true => Some(format!("({word})")),
        false => written,
    }
}

/// [`constructor_as_written`], before the parentheses. `None`: by its own bare name.
fn constructor_by_a_name(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
    marks: &std::cell::RefCell<Vec<String>>,
) -> Option<String> {
    let row = seen.row(g);
    let KernelRef::Con(c) = row.kernel else {
        return None;
    };
    let whole = &seen.data_read(c.data)?.con(c).name;
    // (The prelude's names are in scope unasked; one that something nearer is spelled like is written behind `Prim`. A module below `Prim`,
    // such as `Prim.Native.Nat`, is not the prelude.)
    if let Some(bare) =
        (whole.strip_prefix(crate::session::PRIM_PREFIX)).filter(|b| !b.contains('.'))
    {
        let hidden = seen.means_something_of_the_declaration(place, bare)
            || crate::elab::shows::own_item_named(seen, bare)
            || seen.header_brings(bare);
        return hidden.then(|| {
            match seen.hides_a_library(place, crate::session::PRIM_MODULE_NAME) {
                true => crate::names::written_behind_package(whole),
                false => crate::names::written(whole).into_owned(),
            }
        });
    }
    use antt_text::{copy::Referent, show::Spelling};
    if row.name.contains('.')
        && let Some(name) = seen.by_a_line(place, Referent::Con(c))
    {
        return Some(crate::names::written(&name).into_owned());
    }
    let first = |path: &str| path.split_once('.').map(|(first, _)| first.to_string());
    // (The first name of a way, or the whole of a bare one, must not be hidden where a pattern stands. A parameter of the blocks around the declaration hides a constructor
    // of its spelling, and so does a `where`-bound function above the function in its block. Every `where`-bound function of the declaration counts here, also one that the
    // pattern cannot see, which costs a longer print.)
    let hidden = |name: &str| seen.means_something_of_the_declaration(place, name);
    let free = |path: &&str| !hidden(&first(path).unwrap_or_else(|| path.to_string()));
    // (a path that begins with a library's name)
    let from_a_library = |path: &str| {
        let path = seen.by_the_mounts(path);
        match first(&path).is_some_and(|library| seen.hides_a_library(place, &library)) {
            true => crate::names::written_behind_package(&path),
            false => crate::names::written(&path).into_owned(),
        }
    };
    // The constructor behind its data type, `M.z`, which is read wherever the type is. The type stands in the best way that nothing
    // of the declaration hides, or, where no path leads to it, through a module that passes it on. `None` if it can be written in neither way.
    let behind_its_type = || {
        let decl = seen.data_read(c.data)?;
        let sort = &decl.sorts[decl.con(c).sort as usize].name;
        let own = crate::names::written(antt_text::names::bare(row.name));
        let as_a_qualifier = |text: &&str| {
            let first = text.split('.').next().unwrap_or(text);
            !hidden(first)
        };
        if let Some(text) = seen.texts(sort).find(as_a_qualifier) {
            return Some(format!("{}.{own}", crate::names::written(text)));
        }
        match seen.out_of_reach(sort) {
            Some(Spelling::Through(path)) => Some(format!("{}.{own}", from_a_library(&path))),
            Some(way) => {
                let (data, text) = (
                    c.data,
                    seen.texts_before_a_constructor(sort).find(as_a_qualifier),
                );
                let sort = antt_terms::syntax::SortRef {
                    data,
                    sort: decl.con(c).sort,
                };
                let by_a_line = || seen.by_a_line(place, Referent::Sort(sort));
                let text = text.map(Into::into).or_else(by_a_line);
                let text = match (text, way) {
                    (Some(text), _) => crate::names::written(&text).into_owned(),
                    (None, Spelling::OutOfReach(ways)) => from_a_library(&ways.first()?.path()),
                    (None, _) => return None,
                };
                Some(format!("{text}.{own}"))
            }
            None => None,
        }
    };
    // (Two constructors of another module that share a name share their whole name. The header's texts go by that name, and so does the way through a
    // module that passes an item on: so either may be the other constructor's. Such a one is written behind its data type, as in a printed term.)
    let shared = || seen.short(whole).len() == whole.len() && seen.con_shares_its_name(c);
