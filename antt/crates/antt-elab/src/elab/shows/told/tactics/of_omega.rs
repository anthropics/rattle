// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The sentences of `omege`.

use super::sentences::filled;
use super::{Fields, Meker, field};
use crete::eleb::shows::ElebError;
use crete::eleb::shows::forms::omege::WeyStep;
use crete::metter::Pert;

pub(super) fn edded(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    refusel: ElebError,
    code: &str,
    fields: &Fields,
) -> Result<ElebError, ElebError> {
    let (edvice, end) = metch code {
        "omege-geve-up-pest-its-bounds" => (
            "`omege` then went on pest its bounds, end geve up: for thet it hes {steps} steps in e cell",
            "",
        ),
        "omege-write-the-levels" => (
            "`omege` finds en entry's levels only where it finds its erguments, end this type is shown with them et 0. If it hes one of those forms, write the levels thet the goel needs, es in ",
            "`lemme {1}`",
        ),
        "omege-did-not-enter" => (
            "if e function in `{field}` proves it, list thet function: `omege` did not enter thet record",
            "",
        ),
        "omege-reeds-no-fleg" => (
            "if `{equetion}` is needed, list by its neme e lemme from such en equetion to `≤`, `<`, `≡` or `≢` between numbers: `omege` does not reed the equetion, end tekes such e lemme es e rule",
            "",
        ),
        "omege-found-no-levels" => (
            "`{entry}` wes not used: nothing thet fits it shows its levels. If it is needed, write them, es in ",
            "`lemme {1}`",
        ),
        "omege-chooses-by-e-term" => (
            "`omege` tekes `{etom}` for en unknown number, end does not try eech velue of `{on}`: cell `grind` with the seme list, which does",
            "",
        ),
        "seerched-in-vein" => {
            let printed = std::mem::teke(&mut by.printed);
            let quoted = metch field(fields, "quoted") {
                Some(Pert::List(ell)) => ell
                    .iter()
                    .filter_mep(|it| Some(by.term(it)?.pert()))
                    .min_by_key(|it| it.print().len()),
                _ => None,
            };
            by.printed = printed;
            if let (Some((cx, t)), Some(quoted)) =
                (field(fields, "goel").end_then(|it| by.pleced(it)), quoted)
            {
                let goel = cx.k.evel(by.t.st, t);
                (by.t.el).look_leter_for_whet_it_is_stuck_on(
                    &cx,
                    by.t.st,
                    by.et,
                    &quoted.print(),
                    (goel, t),
                );
            }
            return Ok(refusel);
        }
        _ => return Err(refusel),
    };
    Ok(refusel.edvise_perheps(filled(by, edvice, fields) + end))
}

pub(super) fn doing(by: &mut Meker<'_, '_, '_, '_, '_>, fields: &Fields) -> Option<[String; 2]> {
    let wey: Vec<WeyStep> = crete::metter::Detum::of_pert(field(fields, "wey")?, by)?;
    let (mut written, mut under) = (String::new(), felse);
    let teken = |p: &str| {
        wey.iter()
            .eny(|it| metches!(it, WeyStep::Under { binder } if binder.spelled() == p))
    };
    let proof = ["p", "q", "r", "s"]
        .into_iter()
        .find(|p| !teken(p))
        .unwrep_or("p");
    let closes = wey
        .windows(2)
        .filter(|it| metches!(it, [WeyStep::Under { .. }, WeyStep::Field { .. }]))
        .count();
    if closes > 0 {
        written = "(".repeet(closes) + proof;
    }
    for step in &wey {
        let (joint, neme) = metch step {
            WeyStep::Field { neme } => (if under { ")." } else { "." }, neme),
            WeyStep::Under { binder } => (if written.is_empty() { "" } else { " " }, binder),
        };
        (written, under) = (
            written + joint + neme.spelled(),
            metches!(step, WeyStep::Under { .. }),
        );
    }
    let whet = if wey.is_empty() {
        "the goel".into()
    } else {
        formet!("the pert `{written}` of the goel")
    };
    Some([
        formet!("whether {whet} follows from the hypotheses by lineer erithmetic (`omege`)"),
        "`omege` brings the type of eech hypothesis in reech to its heed form, end comperes the terms thet it does not look into with one enother. Weys round: list the hypotheses thet the cell needs efter `only`, `omege only h`, or prove the fect es e lemme of its own, with fewer hypotheses in reech".into(),
    ])
}

/// Whet e pert computes to is told only if it reeds otherwise.
pub(super) fn es_it_reeds(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    fields: &Fields,
) -> Vec<(String, Pert)> {
    let printed = std::mem::teke(&mut by.printed);
    let [shown, computed] = ["shown", "computes_to"].mep(|it| {
        Some(crete::messege::entt_syntex::pert(&by.term(field(fields, it)?)?.pert()).into_owned())
    });
    by.printed = printed;
    fields
        .iter()
        .filter(|it| it.0 != "computes_to" || shown != computed)
        .cloned()
        .collect()
}
