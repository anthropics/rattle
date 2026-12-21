// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of `rw` that its pages' fields do not give by themselves.

use super::{Fields, Maker, field};
use crate::elab::shows::forms::{self, rw};
use crate::elab::shows::{Asker, ElabError, KernelRef};
use crate::matter::{self, Datum, NamedItem, NotYet, Outstanding, Part, ShownTerm};
use crate::names::shown;
use crate::report::NoteKind;
use crate::span::Span;
use crate::tactic::{At, KernelSaid};
use antt_terms::syntax::{ConRef, DataId, DefId, Tm as K};
use antt_tree::finding::Shown;

fn number(fields: &Fields, name: &str) -> u64 {
    if let Some(Part::Number(_, n)) = field(fields, name) {
        *n
    } else {
        0
    }
}

fn list<'f>(fields: &'f Fields, name: &str) -> &'f [Part] {
    if let Some(Part::List(all)) = field(fields, name) {
        all
    } else {
        &[]
    }
}

fn row(part: Option<&Part>) -> &Fields {
    if let Some(Part::Row(it) | Part::Form(_, it)) = part {
        it
    } else {
        &[]
    }
}

fn s(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn ticked(by: &mut Maker<'_, '_, '_, '_, '_>, all: &[Part]) -> String {
    by.said(&Part::List(all.to_vec()))
}

/// A head's name, and the marks of its arguments.
fn head(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    part: &Part,
) -> (String, Vec<Option<crate::ast::ImplicitBinder>>) {
    let el = &*by.t.el;
    let marks = |of: [KernelRef; 2]| {
        el.seen
            .row_of_kernel(&of)
            .map_or(Vec::new(), |row| row.telescope.to_vec())
    };
    let stated = |name: &str| {
        if name.contains('.') {
            el.said(name).to_string()
        } else {
            name.to_string()
        }
    };
    match part {
        Part::Ref(0, d) => (
            stated(&by.whole(0, *d).unwrap_or_default()),
            marks([KernelRef::Def(DefId(*d)), KernelRef::Sealed(DefId(*d))]),
        ),
        Part::Ref(table, id) => (
            stated(&by.whole(*table, *id).unwrap_or_default()),
            Vec::new(),
        ),
        Part::Form(form, it) => match (&**form, field(it, "of"), number(it, "at") as u32) {
            ("con", Some(Part::Ref(_, d)), con) => {
                let c = ConRef {
                    data: DataId(*d),
                    con,
                };
                (
                    stated(
                        &el.data_read(c.data)
                            .map_or(String::new(), |it| it.con(c).name.to_string()),
                    ),
                    marks([KernelRef::Con(c); 2]),
                )
            }
            ("local", Some(of), _) => (by.said(of), Vec::new()),
            (form, Some(Part::Ref(_, d)), sort) => {
                let name = stated(
                    &el.data_read(DataId(*d))
                        .map_or(String::new(), |it| it.sorts[sort as usize].name.to_string()),
                );
                (
                    if form == "elim" {
                        format!("elim {name}")
                    } else {
                        name
                    },
                    Vec::new(),
                )
            }
            _ => ("a stuck cubical operation".into(), Vec::new()),
        },
        _ => (by.said(part), Vec::new()),
    }
}

fn place(by: &mut Maker<'_, '_, '_, '_, '_>, whole: &str, it: &Part) -> String {
    let step = |it: &Part| {
        let Part::Form(form, it) = it else {
            return by.said(it);
        };
        let (of, n) = (
            field(it, "of").unwrap_or(&Part::Absent),
            number(it, "number"),
        );
        match &**form {
            "again" => format!("(a term met before, holding {n} occurrence{})", s(n)),
            "face" | "tube" => format!("{form} {n} {}", by.said(of)),
            "projection" => format!("projection .{}", by.said(of)),
            "applied" if n == 0 => format!("`{}`", shown(&head(by, of).0)),
            "applied" => format!(
                "`{}` applied to its first {n} argument{}",
                shown(&head(by, of).0),
                s(n)
            ),
            "argument" => {
                let (name, marks) = head(by, of);
                let marked = |k: u64| marks.get(k as usize).and_then(Option::as_ref);
                match marked(n - 1) {
                    Some(mark) => format!("implicit {} of `{}`", mark.shown(), shown(&name)),
                    None => format!(
                        "argument {} of `{}`",
                        (0..n).filter(|&k| marked(k).is_none()).count(),
                        shown(&name)
                    ),
                }
            }
            _ => format!("{form} `{}`", shown(&by.said(of))),
        }
    };
    let steps = Vec::from_iter(list(row(Some(it)), "way").iter().map(step));
    [vec![whole.to_string()], steps].concat().join(" › ")
}

fn stand(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, places, all) = (
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        list(it, "places"),
        number(it, "all"),
    );
    let one = |(it, k): (&Part, u32)| match (
        place(by, &whole, it),
        ticked(by, list(row(Some(it)), "through")),
    ) {
        (place, through) if through.is_empty() => format!("({k}) {place}"),
        (place, through) => format!("({k}) {place}, after unfolding {through}"),
    };
    let mut items = Vec::from_iter(places.iter().take(6).zip(1..).map(one));
    let more = all - items.len() as u64;
    items.extend((more > 0).then(|| format!("… and {more} more")));
    items.join("; ")
}

const A_BOX: &str = "the components of a box (formal composite introduction)";

fn aside(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, places, untested) = (
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        list(it, "places"),
        number(it, "untested"),
    );
    let told = Vec::from_iter(
        places
            .iter()
            .map(|it| format!("{A_BOX} (at {})", place(by, &whole, it))),
    )
    .join(", ");
    let left = format!(
        "{} position(s) of a shape this version does not search inside were left as they stand: {told}",
        places.len()
    );
    let untyped = format!(
        "{untested} position(s) whose type the search could not derive were searched inside but not tested themselves"
    );
    Vec::from_iter(
        [(!places.is_empty(), left), (untested > 0, untyped)]
            .into_iter()
            .filter(|it| it.0)
            .map(|it| it.1),
    )
    .join("; ")
}

pub(super) fn not_yet(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(Outstanding, String)> {
    match code {
        "where-occurrences-stand" => Some((Outstanding::WhereOccurrencesStand, stand(by, fields))),
        "left-unsearched" => Some((Outstanding::WhatASearchLeftUnsearched, aside(by, fields))),
        _ => None,
    }
}

fn ours(by: &mut Maker<'_, '_, '_, '_, '_>, part: Option<&Part>) -> Option<NotYet> {
    let (code, fields) = matter::form_of(part?)?;
    not_yet(by, code, fields).map(|(what, said)| NotYet::of_our_tactics(what, said.into()))
}

fn faces(by: &mut Maker<'_, '_, '_, '_, '_>) -> Vec<ShownTerm> {
    let (ts, here) = (by.t.el.terms(), by.cx.k.lvl().0);
    let last = |t| {
        if let K::CofAnd(_, last) = ts.get(t) {
            last
        } else {
            t
        }
    };
    let all = by
        .cx
        .assumed
        .clone()
        .into_iter()
        .filter(|it| !matches!(ts.get(last(it.0)), K::CofSym(_)));
    let one = |(t, depth): (_, u32)| {
        ShownTerm::of(
            &by.t
                .el
                .shown_tm(
                    &by.cx,
                    by.t.st,
                    crate::elab::termmap::shifted(ts, t, 0, here.saturating_sub(depth)),
                )
                .0,
        )
        .plain()
    };
    all.map(one).collect()
}

fn two(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    names: [&str; 2],
) -> Option<[ShownTerm; 2]> {
    let [
        Some(Part::Term(a, _) | Part::Written(a, _)),
        Some(Part::Term(b, _) | Part::Written(b, _)),
    ] = names.map(|it| field(fields, it))
    else {
        return None;
    };
    let [a, b] = [a, b].map(|it| by.t.val(Shown(*it)));
    Some(
        by.t.el
            .shown_together(&by.cx, by.t.st, None, [&a, &b], false, false)
            .map(|(shown, metas)| {
                by.unnamed.extend(metas.not_in_scope);
                ShownTerm::of(&shown)
            }),
    )
}

fn of<T: Datum>(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    name: &'static str,
) -> Option<T> {
    matter::field(fields, name, by)
}

/// The refusals that are not made of their fields alone.
pub(super) fn refusal(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    at: Span,
    fields: &Fields,
) -> Option<ElabError> {
    use rw::Finding as F;
    let back = |it: &Fields| matches!(field(it, "tactic"), Some(Part::Word(it)) if it == "rw⁻¹");
    let back = back(fields)
        || ["looks_like", "what", "motive"]
            .iter()
            .any(|it| back(row(field(fields, it))));
    let tactic = NamedItem::as_code_spells_it(if back { "rw⁻¹" } else { "rw" });
    Some(match code {
        "rw-equation-is-no-path"
        | "rw-equation-shows-not-both-ends"
        | "rw-equation-lies-over-a-line-that-varies" => {
            let (Part::Term(ty, _) | Part::Written(ty, _)) = field(fields, "its_type")? else {
                return None;
            };
            let ty = by.t.val(Shown(*ty));
            let (shown, metas, _) = by.t.el.shown_with_its_term(&by.cx, by.t.st, &ty, false);
            let (its_type, legend, it_is) = (
                ShownTerm::of(&shown),
                by.t.el.whose(&metas),
                field(fields, "it_is").and_then(|it| Datum::of_part(it, by)),
            );
            let it = At(at).found_with(legend, |whose| match it_is {
                Some(it_is) => F::EquationIsNoPath {
                    tactic,
                    its_type,
                    it_is,
                    whose,
                },
                None if code.ends_with("ends") => F::EquationShowsNotBothEnds {
                    tactic,
                    its_type,
                    whose,
                },
                None => F::EquationLiesOverALineThatVaries {
                    tactic,
                    its_type,
                    whose,
                },
            });
            it.with_sides(None, Some(shown))
        }
        "rw-equation-has-an-unknown-type" => {
            let (t, mut open) = (by.placed(field(fields, "its_type")?)?.1, Vec::new());
            by.t.el.metas.unsolved_in(by.t.el.terms(), t, &mut open);
            let (meta, el) = (*open.first()?, &*by.t.el);
            let unknown = crate::tactic::Unknown {
                meta,
                is: Box::new(el.undetermined_as_data(meta)),
                place: el.place_of(meta),
            };
            At(at).found_about(unknown, |its_type| F::EquationHasAnUnknownType {
                tactic,
                its_type,
            })
        }
        "rw-path-is-not-determined" | "rw-what-it-rewrites-is-not-determined" => {
            let (held, rewrites) = (
                by.held(field(fields, "refusal")?)?,
                of(by, fields, "rewrites")?,
            );
            let (part, an_end_is_open) = (
                field(fields, "part").and_then(|it| Datum::of_part(it, by)),
                of(by, fields, "an_end_is_open")?,
            );
            At::told_anew(held, |refusal| match part {
                Some(part) => F::PathIsNotDetermined {
                    tactic,
                    rewrites,
                    part,
                    refusal,
                },
                None => F::WhatItRewritesIsNotDetermined {
                    tactic,
                    rewrites,
                    an_end_is_open,
                    refusal,
                },
            })
        }
        "rw-no-part-is-an-instance" => {
            let ([whole, side], rewrites) = (
                two(by, fields, ["whole", "side"])?,
                of(by, fields, "rewrites")?,
            );
            At(at).found(F::NoPartIsAnInstance {
                tactic,
                rewrites,
                whole,
                side,
                the_other_side_fits: of(by, fields, "the_other_side_fits")?,
            })
        }
        "rw-part-cannot-be-checked-yet" | "rw-part-is-not-of-the-arguments-type" => {
            let it = row(field(fields, "looks_like"));
            let ([whole, side], rewrites) =
                (two(by, it, ["whole", "side"])?, of(by, it, "rewrites")?);
            let (stands_there, argument) = (of(by, it, "stands_there")?, of(by, it, "argument")?);
            let looks_like = Box::new(rw::LooksLikeAnInstance {
                tactic,
                rewrites,
                whole,
                side,
                stands_there,
                argument,
            });
            At(at).found(if code.ends_with("yet") {
                F::PartCannotBeCheckedYet { looks_like }
            } else {
                F::PartIsNotOfTheArgumentsType { looks_like }
