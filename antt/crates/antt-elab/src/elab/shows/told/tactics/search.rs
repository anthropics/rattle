// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of `search`, `assumption` and `hlevel`.

use super::sentences::filled;
use super::writable;
use super::{Fields, Maker, field};
use crate::elab::shows::error::PartLeft;
use crate::elab::shows::forms::simp;
use crate::elab::shows::{Cx, Printed};
use crate::matter::{self, Part};
use crate::report::NoteKind;
use antt_terms::syntax::{Ix, Tm as K, TmId};

type By<'x, 't, 'a, 'g, 'v> = Maker<'x, 't, 'a, 'g, 'v>;

/// What a refusal tells beside its finding: what was searched in vain, and the parts that are left.
pub(super) fn besides(by: &mut By<'_, '_, '_, '_, '_>, fields: &Fields) {
    if let Some(vain) = field(fields, "@vain") {
        let term = matter::form_of(vain)
            .and_then(|it| field(it.1, ""))
            .unwrap_or(vain);
        let had = (
            std::mem::take(&mut by.unnamed),
            std::mem::take(&mut by.printed),
        );
        if let (Some(shown), Some((cx, t))) = (by.term(vain), by.placed(term)) {
            let v = cx.k.eval(by.t.st, t);
            by.t.el.look_later_for_what_it_is_stuck_on(
                &cx,
                by.t.st,
                by.at,
                &shown.part().print(),
                (v, t),
            );
        }
        (by.unnamed, by.printed) = had;
    }
    let Some(Part::List(parts)) = field(fields, "@parts") else {
        return;
    };
    for part in parts {
        let Part::Row(it) = part else { continue };
        let number = |name| {
            if let Some(Part::Number(_, n)) = field(it, name) {
                Some(*n as u32)
            } else {
                None
            }
        };
        let within = number("outside").zip(
            field(it, "record")
                .and_then(|it| by.placed(it))
                .map(|it| it.1),
        );
        if let Some((cx, t)) = field(it, "part").and_then(|it| by.placed(it)) {
            a_part(by, cx, (t, number("binders").unwrap_or(0)), within);
        }
    }
}

fn a_part<'g, 'v>(
    by: &mut By<'_, '_, '_, 'g, 'v>,
    mut cx: Cx,
    (mut part, binders): (TmId, u32),
    within: Option<(u32, TmId)>,
) {
    let (el, st) = (&*by.t.el, &mut *by.t.st);
    let (ts, mut bound, mut record, mut around) = (el.terms(), vec![], None, Vec::new());
    for under in 0..=binders {
        if let Some((_, it)) = within.filter(|it| it.0 == under) {
            record = Some((under, el.shown_tm(&cx, st, it)));
        }
        if let (true, K::Pi(name, dom, rest)) = (under < binders, ts.get(part)) {
            let (shown, _, print) = el.shown_tm(&cx, st, dom);
            around.push(print);
            let dom = cx.k.eval(st, dom);
            cx = cx.bind_unwritten(st, name, dom);
            bound.push((el.shown_tm(&cx, st, ts.add(K::Var(Ix(0)))).2.quoted, shown));
            part = rest;
        }
    }
    let (stated, _, print) = el.shown_tm(&cx, st, part);
    let (within, its_print) = record.map(|(under, it)| ((under, it.0), it.2)).unzip();
    let left = |binders, stated, within| PartLeft {
        binders,
        stated,
        computed: None,
        normal: None,
        within,
    };
    for (print, which) in around
        .into_iter()
        .zip((0..).map(Some))
        .chain(its_print.map(|it| (it, None)))
    {
        let a_part = Some(Box::new((
            left(Vec::new(), crate::message::words(""), None),
            Some(which),
        )));
        by.printed.push(Printed { a_part, ..print });
    }
    by.printed.push(Printed {
        a_part: Some(Box::new((left(bound, stated, within), None))),
        ..print
    });
}

pub(super) fn doing(
    by: &mut By<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<[String; 2]> {
    let found = field(fields, "found")
        .and_then(|it| by.held(it))
        .map_or(String::new(), |it| it.message.finding());
