// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of `simp`, `grw` and `reify`, and those that they share with `rw`.

use super::sentences::filled;
use super::{Fields, Maker, field};
use crate::elab::shows::ElabError;
use crate::elab::shows::error::ElabErrorKind as EK;
use crate::elab::shows::forms::simp;
use crate::matter::{Datum, Part, Wording};
use crate::report::NoteKind::{
    Tactic as Plain, TacticIdleEntry as IdleEntry, TacticReadByOthers as ReadByOthers,
};

type By<'b, 'x, 't, 'a, 'g, 'v> = &'b mut Maker<'x, 't, 'a, 'g, 'v>;

pub(super) const LOOKED_UP: &str = "a lemma's argument in `⦃ ⦄` is also looked up where the call stands: if no instance fits there, or two do, list the one that is meant";
const LOOKED_UP_OR_WRITTEN: &str = "a lemma's argument in `⦃ ⦄` is looked up where the call stands: if no instance fits there, or two do, or the goal has another, write it in the list, in its place among the arguments: `lemma ⦃x = …⦄`";
pub(super) const ATOMS: &str = "reify-took-as-atoms";
const NOT_USED: [&str; 2] = [
    ". Clauses not used: `",
    ". A clause is used if its head is an operation that does not compute (an `abbrev` such as `&&` does: use a shut copy) and it shows each field in one way: as it is, or in one call that names nothing else of the clause. No field is seen under `coe`, `hcom`, a path constructor, a face, or a type of lines other than a path in one type",
];

/// A member at what its `use` line passes, with `_` for its own levels. `None`: that is long, or the text cannot write it where the call stands.
fn with_its_arguments(by: By<'_, '_, '_, '_, '_, '_>, it: &Fields) -> Option<String> {
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::syntax::Tm as K;
    let ((cx, mut head), &Part::Number(_, own)) =
        (by.placed(field(it, "term")?)?, field(it, "own")?)
    else {
        return None;
    };
    let (ts, mut given) = (by.t.el.terms(), Vec::new());
    while let K::App(f, u) = ts.get(head) {
        given.push(u);
        head = f;
    }
    let K::Def(def, levels) = ts.get(head) else {
        return None;
    };
    let blanks = Vec::from_iter((0..own as u32).map(|j| LevelParam((3 << 30) + j)));
    let passed = (0..levels.len() - own as usize).map(|j| ts.level_arg(levels, j));
    let levels = Vec::from_iter(
        passed
            .chain(blanks.iter().map(|p| Level::param(*p, 0)))
            .map(|l| ts.level(l)),
    );
    let term = given
        .into_iter()
        .rev()
        .fold(ts.add(K::Def(def, ts.level_args(&levels))), |f, u| {
            ts.add(K::App(f, u))
        });
    let shown = by
        .at(&cx, |on, st| on.show_an_entry_if_named(st, term))?
        .print()
        .into_text();
    (shown.len() <= 1_000 && !shown.contains(['‹', '@'])).then_some(())?;
    // (the print binds the implicit arguments that come next; an entry stays a function of them)
    let mut call = &*shown;
    if let Some((bound, body)) = shown.strip_prefix("λ ").and_then(|it| it.split_once(". ")) {
        call = bound.rsplit(' ').try_fold(body, |call, x| {
            Some(
                call.strip_suffix(['}', '⦄'])?
                    .strip_suffix(x)?
                    .strip_suffix(" = ")?
                    .rsplit_once(' ')?
                    .0,
            )
        })?;
    }
    let shown = blanks.iter().fold(call.to_string(), |text, p| {
        text.replace(&format!("α{}", p.0), "_")
    });
    let shown = shown
        .strip_suffix(&[" {", &vec!["_"; own as usize].join(", "), "}"].concat())
        .unwrap_or(&shown);
    Some(format!(
        "{}{shown}",
        if filled(by, "{whole}", it).starts_with("← ") {
            "← "
        } else {
            ""
        }
    ))
}

pub(super) fn account(by: By<'_, '_, '_, '_, '_, '_>, fields: &Fields) -> String {
    let one = |it: &Part| match it {
        Part::Row(it) => with_its_arguments(by, it).unwrap_or_else(|| filled(by, "{whole}", it)),
        _ => by.said(it),
    };
    let used = Vec::from_iter(list(fields, "used").iter().map(one));
    let said = filled(
        by,
        "`simp`: {rounds} round(s); # of the {of} entries of its list were used (each member of a set counts as an entry): ",
        fields,
    );
    format!(
        "{}`({})`",
        said.replace('#', &used.len().to_string()),
        used.join(", ")
    )
}

pub(super) fn doing(
    by: By<'_, '_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<[String; 2]> {
    if code == "reify-reading-off-values" {
        return Some(["which values are given for the atoms (`reify`)".into(), "`reify` reads them off number by number, and needs a look-up that comes to an end: make the list of values a field of the goal, or let the look-up go by the list first".into()]);
    }
    let crate::ast::Tm::Tactic { args, .. } = by.t.el.ast.get(by.call) else {
        return None;
    };
    let written =
        by.t.el
            .as_a_call_writes(&by.cx, *args.first().filter(|_| code == "simp-rounds")?);
    let what = filled(
        by,
        "where the equations of `{tactic}`'s list `#` apply in {whole}",
        fields,
    )
    .replace('#', &crate::message::antt_syntax::clipped(&written, 120));
    let over = if field(fields, "in_a_condition") == Some(&Part::Flag(true)) {
        " over a side condition of one of its equations"
    } else {
        ""
    };
    let so_far = match list(fields, "last") {
