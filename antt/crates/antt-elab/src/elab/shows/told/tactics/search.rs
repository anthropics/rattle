







                        "the side that would be looked for shows its argument `{argument}` only under a binder, which `search` reads only in a later attempt; write that argument"
                    "BareVariable" => "the side that would be looked for is a bare variable, which everything fits".into(),
                    "FitsItsOwnResult" => "it fits its own result again, so rewriting by it would never end".into(),
                    "LineVaries" => "its path lies over a line of types that varies".into(),
                    "NoEnds" => "its type does not show both ends of the path".into(),
                    ),
                    _ => format!("the side that would be looked for does not show its argument `{argument}`, on which something after that depends"),
                    _ if field(its, "under_a_binder") == Some(&Part::Flag(true)) => format!(
                "`{}` stands in text that others read or unfold, so the term that it found is part of what others read. To choose the term yourself, write one in place of the call",
                "a lemma fits a call in the goal as it is written, but `hlevel` goes by what the call computes to: list the lemma applied to its arguments{or}; if an `unfolding` line or `unfold … in` makes that call compute, move `hlevel` to a definition of its own, without it"
                "AnEmptyType" => "; and at the very end a proof of an empty type, from which any goal follows: one was found here",
                "Closure" => "; and at the end, for a path, congruence closure, which found this proof",
                "Grind" => "; and last of all, where the list holds `arith`, `grind`, which found this proof",
                "ItsParts" => "; and at the very end, where no proof is found of a goal that is a record or a pair, each of its parts by itself, which gave this proof",
                "Omega" => "; but before the fields, where the list holds `omega`'s set and the goal is one of arithmetic, `omega`, which found this proof",
                &cx,
                &shown.part().print(),
                (v, t),
                .and_then(|it| by.placed(it))
                .map(|it| it.1),
                _ => "",
                by.at,
                by.t.st,
                code.split('-').next().unwrap_or_default()
                format!(", or write `{proof}` in place of `hlevel`")
                let (why, its) = matter::form_of(field(it, "why")?)?;
                let argument = field(its, "argument").map_or(String::new(), |it| by.said(it));
                let Part::Row(it) = it else { return None };
                let why = match why {
                None
                Some(*n as u32)
                Some(format!("`{}`: {why}", by.said(field(it, "entry")?)))
                String::new()
                };
            "`assumption` compares the ends of an equation first, and then the goal with the type of each term at hand, computing what it must. Ways round it: write the term that proves the goal in place of the call; or take `abbrev` off what computes long, or take it off the `unfolding` line",
            "`assumption` ran out of steps while it looked for more parts of the goal that nothing at hand proves, so it names the first alone".into(),
            "`search` compares the goal, and each premise that it comes to, with every hypothesis and every lemma of its list, by conversion, which unfolds what it must. Ways round it: list fewer lemmas, apply the first lemma by hand and leave its premises to `search`, or keep what grows large when unfolded abstract where the call stands",
            "`search` compares the goal, and each premise that it comes to, with every hypothesis, by conversion, which unfolds what it must. Ways round it: apply the first hypothesis by hand and leave its premises to `search`, or keep what grows large when unfolded abstract where the call stands",
            "when all else has found nothing, `search` looks for a proof of an empty type that a hypothesis or a listed lemma ends in, and compares the premises of that hypothesis or lemma with what is in reach. Ways round it: bind a hypothesis that computes very long as `_`, prove the goal as a lemma without it, or make the definition that computes long abstract. What the searches had come to: ",
            "when it has found no proof of a goal that is a record or a pair, `search` searches for each part by itself. Ways round it: write the record or the pair out, with a call of `search` at each part, so that each has the steps of a call. What it had come to before: ",
            "when its searches have found nothing, `search` tries congruence closure at its own goal, which computes terms of the goal and of the equations. Ways round it: bind a hypothesis one side of which computes very long as `_`, prove the goal as a lemma without it, or make the definition that computes long abstract. What the searches had come to: ",
            "whether `refl` or a term at hand proves the goal, for `assumption`",
            "whether a part of the goal, searched for by itself, is proved, for `search`",
            "whether congruence closure joins the goal's two sides, for `search`",
            "whether something in reach proves an empty type, for `search`",
            "whether the hypotheses and `search`'s list `{list}` prove the goal",
            "whether the hypotheses prove the goal, for `search`",
            (NoteKind::Tactic, format!("`search` does not rewrite by {}. {still}", told.join("; nor by ")))
            (NoteKind::Tactic, format!("`search`: {}", matter::Wording::of_a_clause_alone(&stop)))
            (NoteKind::TacticReadByOthers, writable::note(&on, by.t.st, (proof, &of), (over, &listed), (signature, at_the_end)))
            )
            ),
            );
            .and_then(|it| field(it.1, ""))
            .unwrap_or(vain);
            a_part(by, cx, (t, number("binders").unwrap_or(0)), within);
            around.push(print);
            bound.push((el.shown_tm(&cx, st, ts.add(K::Var(Ix(0)))).2.quoted, shown));
            by.t.el.look_later_for_what_it_is_stuck_on(
            cx = cx.bind_unwritten(st, name, dom);
            field(it, "record")
            format!(
            format!(
            if let Some(Part::Number(_, n)) = field(it, name) {
            left(Vec::new(), crate::message::words(""), None),
            let (of, signature) = (cx.k.eval(by.t.st, of), field(fields, "signature") == Some(&Part::Flag(true)));
            let (shown, _, print) = el.shown_tm(&cx, st, dom);
            let (Some((cx, proof)), Some((_, of)), Some((_, over)), Some(Part::Word(how))) = (proof, of, over, field(fields, "by")) else { return true };
            let [proof, of, over] = ["proof", "@goal", "over"].map(|it| field(fields, it).and_then(|it| by.placed(it)));
            let at_the_end = match &**how {
            let dom = cx.k.eval(st, dom);
            let list = |name| if let Some(Part::List(all)) = field(fields, name) { &all[..] } else { &[] };
            let listed = Vec::from_iter(list("listed").iter().filter_map(one));
            let on = writable::On { el: by.t.el, cx: &cx, reach };
            let one = |it: &Part| if let Part::List(it) = it { Some((by.placed(&it[0])?.1, by.said(&it[1]).into())) } else { None };
            let one = |it: &Part| {
            let or = if proof.len() <= 400 {
            let proof = by.term(field(fields, "proof")?)?.part().print().into_text();
            let reach = list("reach").iter().filter_map(|it| if let Part::Number(_, l) = it { Some(*l as u32) } else { None }).collect();
            let Some(Part::List(all)) = field(fields, "entries") else { return true };
            let Some(stop): Option<simp::RewritingStopped> = stop else { return true };
            let still = if told.len() == 1 { "It is still applied as a lemma" } else { "They are still applied as lemmas" };
            let stop = field(fields, "stop").and_then(|it| matter::Datum::of_part(it, by));
            let told = Vec::from_iter(all.iter().filter_map(one));
            let v = cx.k.eval(by.t.st, t);
            NoteKind::Tactic,
            NoteKind::TacticReadByOthers,
            part = rest;
            record = Some((under, el.shown_tm(&cx, st, it)));
            Some(which),
            std::mem::take(&mut by.printed),
            std::mem::take(&mut by.unnamed),
            }
            } else {
            } else {
            };
            };
            };
        "assumption-is-read-by-others" | "hlevel-is-read-by-others" => (
        "assumption-looks" => [
        "assumption-names-the-first-alone" => (
        "hlevel-a-lemma-fits-as-written" => {
        "search-a-rewriting-was-stopped" => {
        "search-asks-the-closure" => [
        "search-does-not-rewrite-by" => {
        "search-looks-for-an-empty-type" => [
        "search-looks-up" => super::simp::LOOKED_UP.into(),
        "search-proof-is-read-by-others" => {
        "search-proves" => [
        "search-proves" if fields.iter().any(|it| it.0 == "list") => [
        "search-tries-a-part" => [
        (by.unnamed, by.printed) = had;
        )));
        ),
        ),
        );
        );
        ..print
        .and_then(|it| by.held(it))
        .chain(its_print.map(|it| (it, None)))
        .into_iter()
        .map_or(String::new(), |it| it.message.finding());
        .zip((0..).map(Some))
        ],
        ],
        ],
        ],
        ],
        ],
        _ => return false,
        _ => return None,
        _ => return None,
        a_part: Some(Box::new((left(bound, stated, within), None))),
        binders,
        by.printed.push(Printed { a_part, ..print });
        computed: None,
        if let (Some(shown), Some((cx, t))) = (by.term(vain), by.placed(term)) {
        if let (true, K::Pi(name, dom, rest)) = (under < binders, ts.get(part)) {
        if let Some((_, it)) = within.filter(|it| it.0 == under) {
        if let Some((cx, t)) = field(it, "part").and_then(|it| by.placed(it)) {
        let a_part = Some(Box::new((
        let had = (
        let number = |name| {
        let Part::Row(it) = part else { continue };
        let term = matter::form_of(vain)
        let within = number("outside").zip(
        normal: None,
        return;
        stated,
        within,
        }
        }
        }
        }
        }
        }
        }
        }
        };
    (mut part, binders): (TmId, u32),
    by.note(kind, text);
    by.printed.push(Printed {
    by: &mut By<'_, '_, '_, '_, '_>,
    by: &mut By<'_, '_, '_, '_, '_>,
    by: &mut By<'_, '_, '_, 'g, 'v>,
    code: &str,
    code: &str,
    fields: &Fields,
    fields: &Fields,
    for (print, which) in around
    for part in parts {
    for under in 0..=binders {
    if let Some(vain) = field(fields, "@vain") {
    let (el, st) = (&*by.t.el, &mut *by.t.st);
    let (kind, text) = match code {
    let (stated, _, print) = el.shown_tm(&cx, st, part);
    let (ts, mut bound, mut record, mut around) = (el.terms(), vec![], None, Vec::new());
    let (within, its_print) = record.map(|(under, it)| ((under, it.0), it.2)).unzip();
    let [what, about] = match code {
    let found = field(fields, "found")
    let left = |binders, stated, within| PartLeft {
    let Some(Part::List(parts)) = field(fields, "@parts") else {
    mut cx: Cx,
    Some([filled(by, what, fields), format!("{about}{found}")])
    Some(match code {
    true
    within: Option<(u32, TmId)>,
    {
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
) -> Option<[String; 2]> {
) -> Option<String> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The sentences of `search`, `assumption` and `hlevel`.
/// What a refusal tells beside its finding: what was searched in vain, and the parts that are left.
/// Whether the note is one of theirs.
fn a_part<'g, 'v>(
pub(super) fn advice(
pub(super) fn besides(by: &mut By<'_, '_, '_, '_, '_>, fields: &Fields) {
pub(super) fn doing(
pub(super) fn note(by: &mut By<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) -> bool {
type By<'x, 't, 'a, 'g, 'v> = Maker<'x, 't, 'a, 'g, 'v>;
use antt_terms::syntax::{Ix, Tm as K, TmId};
use crate::elab::shows::error::PartLeft;
use crate::elab::shows::forms::simp;
use crate::elab::shows::{Cx, Printed};
use crate::matter::{self, Part};
use crate::report::NoteKind;
use super::sentences::filled;
use super::writable;
use super::{Fields, Maker, field};
}
}
}
}
}
