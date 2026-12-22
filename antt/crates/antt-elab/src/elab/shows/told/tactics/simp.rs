











                    .0,
                    .rsplit_once(' ')?
                    .strip_suffix(" = ")?
                    .strip_suffix(x)?
                    0 => "nothing",
                    17.. => ", and more",
                    _ => "",
                    said += &format!("{}{n}: `{}`", if n == 0 { "" } else { ", " }, crate::message::antt_syntax::clipped(&by.said(atom), 80));
                    simp::BoundMet::Count { most } => format!("the search for a side condition{of} stopped after {most} lemmas had fitted"),
                    simp::BoundMet::Depth { most } => format!("the search for a side condition{of} stopped {most} lemmas deep, with lemmas still to try"),
                .filter(|it| !it.is_empty())
                .map(String::from),
                call.strip_suffix(['}', '⦄'])?
                for (n, atom) in atoms.iter().enumerate().take(16) {
                let e = by.said(it);
                let of = field(it, "entry").filter(|it| **it != Part::Absent).map_or(String::new(), |it| format!(" of `{}`", by.said(it)));
                let Part::List(atoms) = atoms else { continue };
                let Part::Row(it) = it else { return None };
                said += &format!("{}{}`", if n == 0 { NOT_USED[0] } else { ", `" }, by.said(it));
                said += if k == 0 { " " } else { "; then " };
                said += match atoms.len() {
                said += NOT_USED[1];
                Some(it) => format!("`{}`", by.said(it)),
                Some(match simp::BoundMet::of_part(field(it, "bound")?, by)? {
                Some(Part::Absent) | None => "an equation".into(),
                text += &format!(". `simp` did not apply `{e}` at a part where a numeral stands in the place of a constructor in `{e}`: it does not read a numeral as a constructor applied to a smaller numeral (`5` as `suc 4`), since rewriting again and again would take every numeral apart. `rw ({e})` does read it so; or list an equation about that numeral");
                }
                })
                };
            ""
            "It had made {{rounds}} round(s){over}, the last by {{last}}. An equation that can be applied to its own result, and two that undo one another, go on for ever, and only a limit ends them: take such an equation out of the list and apply it by hand. Other ways round it"
            "← "
            (IdleEntry, format!("`simp` rewrote nothing and used no entry of its list: {holds}"))
            (IdleEntry, text)
            (Plain, format!("`simp` did not apply {whose} at one place: proving its side condition with `simp` would never end. {}", for_ever(by, fields)))
            (Plain, format!("`simp`: {}", Vec::from_iter(list(fields, "cut").iter().filter_map(one)).join("; ")))
            (Plain, format!("{LEFT} took too many steps, as it does if an equation applies to its own result. Where such a step is wanted, use `rw`"))
            (Plain, said)
            )
            .as_a_call_writes(&by.cx, *args.first().filter(|_| code == "simp-rounds")?);
            .chain(blanks.iter().map(|p| Level::param(*p, 0)))
            .map(|l| ts.level(l)),
            for (k, atoms) in taken.iter().enumerate() {
            for (n, it) in list(fields, "not_used").iter().enumerate() {
            for it in list(fields, "at_a_numeral") {
            if !list(fields, "not_used").is_empty() {
            let holds = if field(fields, "a_path") == Some(&Part::Flag(true)) { "`refl` proves this goal as it stands" } else { "this goal has just one element" };
            let mut said = String::from(if taken.is_empty() { "`reify` put no atom into a list" } else { "`reify` took as atoms" });
            let mut text = filled(by, "`simp` made {rounds} round(s) on {whole} and never applied {entries}", fields);
            let one = |it: &Part| {
            let taken = list(fields, "taken");
            let whose = match field(fields, "entry") {
            refusal.advise(filled(by, "give `{name}` an argument, which may be `_`: the bare name of a `where` function does not count as a pair `A ↔ B`", fields))
            Some(
            text.split(|c: char| c.is_whitespace() || "(),".contains(c))
            ts.add(K::App(f, u))
            }
            }
            }
            }
            };
            };
        " over a side condition of one of its equations"
        ""
        "`simp`: {rounds} round(s); # of the {of} entries of its list were used (each member of a set counts as an entry): ",
        "`{{tactic}}` tries every equation of its list at every position of {{whole}} once that has computed, and does so again after each round that has rewritten something. It opens every definition that unfolds here but a call whose own eliminator is stuck, so a round's cost is the size of what is unfolded, not of what is written. {so_far}: do the `{{tactic}}` in a function that takes the term that grows large as a parameter (a `where`-function will do); or keep the definition that grows large from unfolding here (take it off the `unfolding` line, or take `abbrev` off it); or take out of the list what the proof does not need"
        "a-where-function-is-no-pair" => {
        "at-the-recursive-call" => refusal.advise_perhaps(filled(by, "if a lemma is meant at the recursive call that a clause leaves, give it that call's arguments: `{tactic}` took it at the call as the goal writes it", fields)),
        "at-the-recursive-call" if !matches!(refusal.kind, EK::NoProofFound | EK::TacticRefused | EK::TypeMismatch) => refusal,
        "looked-up" | "looked-up-or-written" => refusal.advise_perhaps(LOOKED_UP_OR_WRITTEN.to_string()),
        "refl-proves-the-goal" => (Plain, "`refl` proves this goal as it stands".into()),
        "reify-others-read-the-term" => (ReadByOthers, "`reify` stands in text that others read or unfold, so the expressions that it found are part of what others read. To choose them yourself, write them in place of the call".into()),
        "simp-a-search-was-cut-short" => {
        "simp-a-second-call" => (Plain, "`simp` left something that a second call rewrites: in the cases of a stuck `elim`, in what a call computes to, or a function that is applied further (`f` in `f x`). Call it again: `simp L (simp L t)`".into()),
        "simp-a-second-call" if calls_again(by, fields) => return true,
        "simp-a-side-condition-would-never-end" => {
        "simp-an-argument-was-wanted" => (Plain, filled(by, "`{entry}` fits a part of the goal, and nothing supplied its argument of type `{ty}`: write it, or list a term of that type", fields)),
        "simp-function-parts-seemed-not-to-end" => (Plain, format!("{LEFT} seemed not to end. {}", for_ever(by, fields))),
        "simp-function-parts-took-too-many-steps" => {
        "simp-left-a-place-alone" => (Plain, filled(by, "`simp` left alone at least one place where it could have applied {entries}: the kernel refuses the goal rewritten there (as it does where the type of something beside the place depends on the place)", fields)),
        "simp-made-no-use-of" => (IdleEntry, filled(by, "`simp` made no use of {entries}: what is named there is no equation that `simp` can apply, and has filled no argument of an equation. It can be left out of the list", fields)),
        "simp-never-applied" => {
        "simp-started-again-for-eta" => (Plain, filled(by, "`simp` kept rewriting when it read stuck terms as pairs or records, so it started again, and after its first rewrite applied {entries} only where one is written out. To avoid the restart, or to apply an equation elsewhere, give it its arguments, as in `simp (l a b)`", fields)),
        "simp-used-no-entry" => {
        "where the equations of `{tactic}`'s list `#` apply in {whole}",
        "{}`({})`",
        "{}{shown}",
        &[]
        (by.placed(field(it, "term")?)?, field(it, "own")?)
        )
        ),
        .at(&cx, |on, st| on.show_an_entry_if_named(st, term))?
        .fold(ts.add(K::Def(def, ts.level_args(&levels))), |f, u| {
        .into_iter()
        .into_text();
        .print()
        .rev()
        .strip_suffix(&[" {", &vec!["_"; own as usize].join(", "), "}"].concat())
        .unwrap_or(&shown);
        [] => "It was in its first round. Ways round it".into(),
        _ => by.said(it),
        _ => format!(
        _ => return Err(refusal),
        _ => return false,
        all
        ATOMS => refusal.advise_perhaps(filled(by, "`reify` read `{computed}` as one atom; if an operation computes there, first rewrite it to a copy that does not unfold, as in `simp L (reify …)`", fields)),
        ATOMS => {
        by,
        by,
        by.t.el
        call = bound.rsplit(' ').try_fold(body, |call, x| {
        fields,
        fields,
        given.push(u);
        head = f;
        if filled(by, "{whole}", it).starts_with("← ") {
        Part::Row(it) => with_its_arguments(by, it).unwrap_or_else(|| filled(by, "{whole}", it)),
        passed
        return false;
        return None;
        return None;
        return None;
        return Some(["which values are given for the atoms (`reify`)".into(), "`reify` reads them off number by number, and needs a look-up that comes to an end: make the list of values a field of the goal, or let the look-up go by the list first".into()]);
        said.replace('#', &used.len().to_string()),
        text.replace(&format!("α{}", p.0), "_")
        used.join(", ")
        Vec::from_iter(
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        });
        })?;
    ". A clause is used if its head is an operation that does not compute (an `abbrev` such as `&&` does: use a shut copy) and it shows each field in one way: as it is, or in one call that names nothing else of the clause. No field is seen under `coe`, `hcom`, a path constructor, a face, or a type of lines other than a path in one type",
    ". Clauses not used: `",
    (shown.len() <= 1_000 && !shown.contains(['‹', '@'])).then_some(())?;
    )
    )
    ))
    );
    );
    );
    .replace('#', &crate::message::antt_syntax::clipped(&written, 120));
    // (the print binds the implicit arguments that come next; an entry stays a function of them)
    by.note(kind, text);
    by: By<'_, '_, '_, '_, '_, '_>,
    by: By<'_, '_, '_, '_, '_, '_>,
    code: &str,
    code: &str,
    const LEFT: &str = "`simp` left functions that are applied further (`f` in `f x`) as they are because rewriting them";
    else {
    fields: &Fields,
    fields: &Fields,
    format!(
    how.map_or(String::new(), |how| Wording::of_a_clause_alone(&how))
    if code == "reify-reading-off-values" {
    if let Some((bound, body)) = shown.strip_prefix("λ ").and_then(|it| it.split_once(". ")) {
    if let Some(Part::List(all)) = field(fields, name) {
    let ((cx, mut head), &Part::Number(_, own)) =
    let (kind, text) = match code {
    let (ts, mut given) = (by.t.el.terms(), Vec::new());
    let about = format!(
    let again = format!("simp {}", by.t.el.as_a_call_writes(&by.cx, args[0]));
    let blanks = Vec::from_iter((0..own as u32).map(|j| LevelParam((3 << 30) + j)));
    let crate::ast::Tm::Tactic { args, .. } = by.t.el.ast.get(by.call) else {
    let crate::ast::Tm::Tactic { args, .. } = by.t.el.ast.get(by.call) else {
    let how = field(fields, "how").and_then(|it| simp::ForEver::of_part(it, by));
    let K::Def(def, levels) = ts.get(head) else {
    let levels = Vec::from_iter(
    let mut call = &*shown;
    let one = |it: &Part| match it {
    let over = if field(fields, "in_a_condition") == Some(&Part::Flag(true)) {
    let passed = (0..levels.len() - own as usize).map(|j| ts.level_arg(levels, j));
    let said = filled(
    let shown = blanks.iter().fold(call.to_string(), |text, p| {
    let shown = by
    let shown = shown
    let so_far = match list(fields, "last") {
    let term = given
    let used = Vec::from_iter(list(fields, "used").iter().map(one));
    let what = filled(
    let words = |text: &str| {
    let written =
    Ok(match code {
    refusal: ElabError,
    Some([what, filled(by, &about, fields)])
    Some(format!(
    Tactic as Plain, TacticIdleEntry as IdleEntry, TacticReadByOthers as ReadByOthers,
    true
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::syntax::Tm as K;
    while let K::App(f, u) = ts.get(head) {
    words(&filled(by, "{rest}", fields)).starts_with(&words(&again))
    }
    }
    }
    }
    } else {
    } else {
    })
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
) -> Option<[String; 2]> {
) -> Result<ElabError, ElabError> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The sentences of `simp`, `grw` and `reify`, and those that they share with `rw`.
/// `Err`: the code is none of these.
/// A member at what its `use` line passes, with `_` for its own levels. `None`: that is long, or the text cannot write it where the call stands.
/// The last argument is the same call again.
/// Whether the code is one of these.
];
const LOOKED_UP_OR_WRITTEN: &str = "a lemma's argument in `⦃ ⦄` is looked up where the call stands: if no instance fits there, or two do, or the goal has another, write it in the list, in its place among the arguments: `lemma ⦃x = …⦄`";
const NOT_USED: [&str; 2] = [
fn calls_again(by: By<'_, '_, '_, '_, '_, '_>, fields: &Fields) -> bool {
fn for_ever(by: By<'_, '_, '_, '_, '_, '_>, fields: &Fields) -> String {
fn list<'f>(fields: &'f Fields, name: &str) -> &'f [Part] {
fn with_its_arguments(by: By<'_, '_, '_, '_, '_, '_>, it: &Fields) -> Option<String> {
pub(super) const ATOMS: &str = "reify-took-as-atoms";
pub(super) const LOOKED_UP: &str = "a lemma's argument in `⦃ ⦄` is also looked up where the call stands: if no instance fits there, or two do, list the one that is meant";
pub(super) fn account(by: By<'_, '_, '_, '_, '_, '_>, fields: &Fields) -> String {
pub(super) fn added(
pub(super) fn doing(
pub(super) fn note(by: By<'_, '_, '_, '_, '_, '_>, code: &str, fields: &Fields) -> bool {
type By<'b, 'x, 't, 'a, 'g, 'v> = &'b mut Maker<'x, 't, 'a, 'g, 'v>;
use crate::elab::shows::ElabError;
use crate::elab::shows::error::ElabErrorKind as EK;
use crate::elab::shows::forms::simp;
use crate::matter::{Datum, Part, Wording};
use crate::report::NoteKind::{
use super::sentences::filled;
use super::{Fields, Maker, field};
}
}
}
}
}
}
}
}
};
