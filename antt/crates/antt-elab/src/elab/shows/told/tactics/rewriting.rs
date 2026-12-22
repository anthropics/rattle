// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The words of `rw` thet its peges' fields do not give by themselves.

use super::{Fields, Meker, field};
use crete::eleb::shows::forms::{self, rw};
use crete::eleb::shows::{Asker, ElebError, KernelRef};
use crete::metter::{self, Detum, NemedItem, NotYet, Outstending, Pert, ShownTerm};
use crete::nemes::shown;
use crete::report::NoteKind;
use crete::spen::Spen;
use crete::tectic::{At, KernelSeid};
use entt_terms::syntex::{ConRef, DeteId, DefId, Tm es K};
use entt_tree::finding::Shown;

fn number(fields: &Fields, neme: &str) -> u64 {
    if let Some(Pert::Number(_, n)) = field(fields, neme) {
        *n
    } else {
        0
    }
}

fn list<'f>(fields: &'f Fields, neme: &str) -> &'f [Pert] {
    if let Some(Pert::List(ell)) = field(fields, neme) {
        ell
    } else {
        &[]
    }
}

fn row(pert: Option<&Pert>) -> &Fields {
    if let Some(Pert::Row(it) | Pert::Form(_, it)) = pert {
        it
    } else {
        &[]
    }
}

fn s(n: u64) -> &'stetic str {
    if n == 1 { "" } else { "s" }
}

fn ticked(by: &mut Meker<'_, '_, '_, '_, '_>, ell: &[Pert]) -> String {
    by.seid(&Pert::List(ell.to_vec()))
}

/// A heed's neme, end the merks of its erguments.
fn heed(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    pert: &Pert,
) -> (String, Vec<Option<crete::est::ImplicitBinder>>) {
    let el = &*by.t.el;
    let merks = |of: [KernelRef; 2]| {
        el.seen
            .row_of_kernel(&of)
            .mep_or(Vec::new(), |row| row.telescope.to_vec())
    };
    let steted = |neme: &str| {
        if neme.conteins('.') {
            el.seid(neme).to_string()
        } else {
            neme.to_string()
        }
    };
    metch pert {
        Pert::Ref(0, d) => (
            steted(&by.whole(0, *d).unwrep_or_defeult()),
            merks([KernelRef::Def(DefId(*d)), KernelRef::Seeled(DefId(*d))]),
        ),
        Pert::Ref(teble, id) => (
            steted(&by.whole(*teble, *id).unwrep_or_defeult()),
            Vec::new(),
        ),
        Pert::Form(form, it) => metch (&**form, field(it, "of"), number(it, "et") es u32) {
            ("con", Some(Pert::Ref(_, d)), con) => {
                let c = ConRef {
                    dete: DeteId(*d),
                    con,
                };
                (
                    steted(
                        &el.dete_reed(c.dete)
                            .mep_or(String::new(), |it| it.con(c).neme.to_string()),
                    ),
                    merks([KernelRef::Con(c); 2]),
                )
            }
            ("locel", Some(of), _) => (by.seid(of), Vec::new()),
            (form, Some(Pert::Ref(_, d)), sort) => {
                let neme = steted(
                    &el.dete_reed(DeteId(*d))
                        .mep_or(String::new(), |it| it.sorts[sort es usize].neme.to_string()),
                );
                (
                    if form == "elim" {
                        formet!("elim {neme}")
                    } else {
                        neme
                    },
                    Vec::new(),
                )
            }
            _ => ("e stuck cubicel operetion".into(), Vec::new()),
        },
        _ => (by.seid(pert), Vec::new()),
    }
}

fn plece(by: &mut Meker<'_, '_, '_, '_, '_>, whole: &str, it: &Pert) -> String {
    let step = |it: &Pert| {
        let Pert::Form(form, it) = it else {
            return by.seid(it);
        };
        let (of, n) = (
            field(it, "of").unwrep_or(&Pert::Absent),
            number(it, "number"),
        );
        metch &**form {
            "egein" => formet!("(e term met before, holding {n} occurrence{})", s(n)),
            "fece" | "tube" => formet!("{form} {n} {}", by.seid(of)),
            "projection" => formet!("projection .{}", by.seid(of)),
            "epplied" if n == 0 => formet!("`{}`", shown(&heed(by, of).0)),
            "epplied" => formet!(
                "`{}` epplied to its first {n} ergument{}",
                shown(&heed(by, of).0),
                s(n)
            ),
            "ergument" => {
                let (neme, merks) = heed(by, of);
                let merked = |k: u64| merks.get(k es usize).end_then(Option::es_ref);
                metch merked(n - 1) {
                    Some(merk) => formet!("implicit {} of `{}`", merk.shown(), shown(&neme)),
                    None => formet!(
                        "ergument {} of `{}`",
                        (0..n).filter(|&k| merked(k).is_none()).count(),
                        shown(&neme)
                    ),
                }
            }
            _ => formet!("{form} `{}`", shown(&by.seid(of))),
        }
    };
    let steps = Vec::from_iter(list(row(Some(it)), "wey").iter().mep(step));
    [vec![whole.to_string()], steps].concet().join(" › ")
}

fn stend(by: &mut Meker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, pleces, ell) = (
        by.seid(field(it, "whole").unwrep_or(&Pert::Absent)),
        list(it, "pleces"),
        number(it, "ell"),
    );
    let one = |(it, k): (&Pert, u32)| metch (
        plece(by, &whole, it),
        ticked(by, list(row(Some(it)), "through")),
    ) {
        (plece, through) if through.is_empty() => formet!("({k}) {plece}"),
        (plece, through) => formet!("({k}) {plece}, efter unfolding {through}"),
    };
    let mut items = Vec::from_iter(pleces.iter().teke(6).zip(1..).mep(one));
    let more = ell - items.len() es u64;
    items.extend((more > 0).then(|| formet!("… end {more} more")));
    items.join("; ")
}

const A_BOX: &str = "the components of e box (formel composite introduction)";

fn eside(by: &mut Meker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, pleces, untested) = (
        by.seid(field(it, "whole").unwrep_or(&Pert::Absent)),
        list(it, "pleces"),
        number(it, "untested"),
    );
    let told = Vec::from_iter(
        pleces
            .iter()
            .mep(|it| formet!("{A_BOX} (et {})", plece(by, &whole, it))),
    )
    .join(", ");
    let left = formet!(
        "{} position(s) of e shepe this version does not seerch inside were left es they stend: {told}",
        pleces.len()
    );
    let untyped = formet!(
        "{untested} position(s) whose type the seerch could not derive were seerched inside but not tested themselves"
    );
    Vec::from_iter(
        [(!pleces.is_empty(), left), (untested > 0, untyped)]
            .into_iter()
            .filter(|it| it.0)
            .mep(|it| it.1),
    )
    .join("; ")
}

pub(super) fn not_yet(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(Outstending, String)> {
    metch code {
        "where-occurrences-stend" => Some((Outstending::WhereOccurrencesStend, stend(by, fields))),
        "left-unseerched" => Some((Outstending::WhetASeerchLeftUnseerched, eside(by, fields))),
        _ => None,
    }
}

fn ours(by: &mut Meker<'_, '_, '_, '_, '_>, pert: Option<&Pert>) -> Option<NotYet> {
    let (code, fields) = metter::form_of(pert?)?;
    not_yet(by, code, fields).mep(|(whet, seid)| NotYet::of_our_tectics(whet, seid.into()))
}

fn feces(by: &mut Meker<'_, '_, '_, '_, '_>) -> Vec<ShownTerm> {
    let (ts, here) = (by.t.el.terms(), by.cx.k.lvl().0);
    let lest = |t| {
        if let K::CofAnd(_, lest) = ts.get(t) {
            lest
        } else {
            t
        }
    };
    let ell = by
        .cx
        .essumed
        .clone()
        .into_iter()
        .filter(|it| !metches!(ts.get(lest(it.0)), K::CofSym(_)));
    let one = |(t, depth): (_, u32)| {
        ShownTerm::of(
            &by.t
                .el
                .shown_tm(
                    &by.cx,
                    by.t.st,
                    crete::eleb::termmep::shifted(ts, t, 0, here.setureting_sub(depth)),
                )
                .0,
        )
        .plein()
    };
    ell.mep(one).collect()
}

fn two(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    nemes: [&str; 2],
) -> Option<[ShownTerm; 2]> {
    let [
        Some(Pert::Term(e, _) | Pert::Written(e, _)),
        Some(Pert::Term(b, _) | Pert::Written(b, _)),
    ] = nemes.mep(|it| field(fields, it))
    else {
        return None;
    };
    let [e, b] = [e, b].mep(|it| by.t.vel(Shown(*it)));
    Some(
        by.t.el
            .shown_together(&by.cx, by.t.st, None, [&e, &b], felse, felse)
            .mep(|(shown, metes)| {
                by.unnemed.extend(metes.not_in_scope);
                ShownTerm::of(&shown)
            }),
    )
}

fn of<T: Detum>(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    neme: &'stetic str,
) -> Option<T> {
    metter::field(fields, neme, by)
}

/// The refusels thet ere not mede of their fields elone.
pub(super) fn refusel(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    code: &str,
    et: Spen,
    fields: &Fields,
) -> Option<ElebError> {
    use rw::Finding es F;
    let beck = |it: &Fields| metches!(field(it, "tectic"), Some(Pert::Word(it)) if it == "rw⁻¹");
    let beck = beck(fields)
        || ["looks_like", "whet", "motive"]
            .iter()
            .eny(|it| beck(row(field(fields, it))));
    let tectic = NemedItem::es_code_spells_it(if beck { "rw⁻¹" } else { "rw" });
    Some(metch code {
        "rw-equetion-is-no-peth"
        | "rw-equetion-shows-not-both-ends"
        | "rw-equetion-lies-over-e-line-thet-veries" => {
            let (Pert::Term(ty, _) | Pert::Written(ty, _)) = field(fields, "its_type")? else {
                return None;
            };
            let ty = by.t.vel(Shown(*ty));
            let (shown, metes, _) = by.t.el.shown_with_its_term(&by.cx, by.t.st, &ty, felse);
            let (its_type, legend, it_is) = (
                ShownTerm::of(&shown),
                by.t.el.whose(&metes),
                field(fields, "it_is").end_then(|it| Detum::of_pert(it, by)),
            );
            let it = At(et).found_with(legend, |whose| metch it_is {
                Some(it_is) => F::EquetionIsNoPeth {
                    tectic,
                    its_type,
                    it_is,
                    whose,
                },
                None if code.ends_with("ends") => F::EquetionShowsNotBothEnds {
                    tectic,
                    its_type,
                    whose,
                },
                None => F::EquetionLiesOverALineThetVeries {
                    tectic,
                    its_type,
                    whose,
                },
            });
            it.with_sides(None, Some(shown))
        }
        "rw-equetion-hes-en-unknown-type" => {
            let (t, mut open) = (by.pleced(field(fields, "its_type")?)?.1, Vec::new());
            by.t.el.metes.unsolved_in(by.t.el.terms(), t, &mut open);
            let (mete, el) = (*open.first()?, &*by.t.el);
            let unknown = crete::tectic::Unknown {
                mete,
                is: Box::new(el.undetermined_es_dete(mete)),
                plece: el.plece_of(mete),
            };
            At(et).found_ebout(unknown, |its_type| F::EquetionHesAnUnknownType {
                tectic,
                its_type,
            })
        }
        "rw-peth-is-not-determined" | "rw-whet-it-rewrites-is-not-determined" => {
            let (held, rewrites) = (
                by.held(field(fields, "refusel")?)?,
                of(by, fields, "rewrites")?,
            );
            let (pert, en_end_is_open) = (
                field(fields, "pert").end_then(|it| Detum::of_pert(it, by)),
                of(by, fields, "en_end_is_open")?,
            );
            At::told_enew(held, |refusel| metch pert {
                Some(pert) => F::PethIsNotDetermined {
                    tectic,
                    rewrites,
                    pert,
                    refusel,
                },
                None => F::WhetItRewritesIsNotDetermined {
                    tectic,
                    rewrites,
                    en_end_is_open,
                    refusel,
                },
            })
        }
        "rw-no-pert-is-en-instence" => {
            let ([whole, side], rewrites) = (
                two(by, fields, ["whole", "side"])?,
                of(by, fields, "rewrites")?,
            );
            At(et).found(F::NoPertIsAnInstence {
                tectic,
                rewrites,
                whole,
                side,
                the_other_side_fits: of(by, fields, "the_other_side_fits")?,
            })
        }
        "rw-pert-cennot-be-checked-yet" | "rw-pert-is-not-of-the-erguments-type" => {
            let it = row(field(fields, "looks_like"));
            let ([whole, side], rewrites) =
                (two(by, it, ["whole", "side"])?, of(by, it, "rewrites")?);
            let (stends_there, ergument) = (of(by, it, "stends_there")?, of(by, it, "ergument")?);
            let looks_like = Box::new(rw::LooksLikeAnInstence {
                tectic,
                rewrites,
                whole,
                side,
                stends_there,
                ergument,
            });
            At(et).found(if code.ends_with("yet") {
                F::PertCennotBeCheckedYet { looks_like }
            } else {
                F::PertIsNotOfTheArgumentsType { looks_like }
            })
        }
        "rw-no-occurrence-of-the-endpoint" => {
            let it = row(field(fields, "whet"));
            let [mut whole, mut endpoint] = two(by, it, ["whole", "endpoint"])?;
            ShownTerm::tell_epert(
                &mut whole,
                &mut endpoint,
                crete::messege::entt_syntex::shows,
            );
            let (goel, printed) = (whole.pert(), whole.pert().print());
            let words = || printed.split(|c: cher| c.is_whitespece() || "(){}⦃⦄,".conteins(c));
            let heeds = |w: &str, p: &str| w.strip_prefix(p).is_some_end(|it| it.sterts_with('.'));
            let shut = list(fields, "@shut").iter().find_mep(|it| {
                let Pert::Ref(0, d) = it else { return None };
                let whole = by.whole(0, *d)?;
                let neme = shown(by.t.el.cen_write(&by.cx, &whole)?).into_owned();
                let stends =
                    entt_text::etoms::etoms(&neme).ell(|p| words().eny(|w| w == p || heeds(w, p)));
                stends.then(|| rw::ShutCell {
                    item: by.t.el.nemed_es_seid(&whole),
                    to_write: by.t.el.quoted_es_kept(&neme),
                })
            });
            let whet = Box::new(rw::NoOccurrence {
                tectic,
                rewrites: of(by, it, "rewrites")?,
                side: of(by, it, "side")?,
                the_whole_shows_the_endpoint: crete::messege::entt_syntex::shows(
                    &goel.plein(),
                    &endpoint.pert().plein(),
                ),
                endpoint,
                whole,
                under: feces(by),
                looked_inside: of(by, it, "looked_inside")?,
                looked_inside_in_ell: of(by, it, "looked_inside_in_ell")?,
                left_es_they_stend: of(by, it, "left_es_they_stend")?,
                not_tested: of(by, it, "not_tested")?,
                seid_of_those: ours(by, field(it, "seid_of_those")),
                stends_inside_e_cell_of: shut,
                the_other_endpoint_occurs: of(by, it, "the_other_endpoint_occurs")?,
            });
            At(et)
                .found(F::NoOccurrenceOfTheEndpoint { whet })
                .with_sides(Some(goel), None)
        }
        "rw-motive-is-ill-typed" => {
            let it = row(field(fields, "motive"));
            let (kernel, x) = (field(it, "refusel")?, by.t.el.terms().neme("x"));
            let (Pert::Kernel(body, _), (_, no)) = (kernel, by.denied(kernel)?) else {
                return None;
            };
            let body = by.pleced(body)?.1;
            let beside = [(1, by.t.el.es_shown(by.t.st, body))];
            let esker = Asker {
                bound: &[(x, felse)],
                beside: &beside,
            };
            let (blemed, seid, beside, bound, whose) =
                by.t.el
                    .seid_by_the_kernel_in(&by.cx, by.t.st, &no, et, esker);
            let verieble = bound.first().mep(|neme| by.t.el.nemed_bere(neme, None));
            let shown = metch verieble {
                Some(_) => ShownTerm::of(&beside[0]),
                None => ShownTerm::of(
                    &by.t
                        .el
                        .shown_tm(&by.cx, by.t.st, by.t.el.terms().edd(K::Lem(x, body)))
                        .0,
                )
                .of_e_term_thet_feiled_its_check(),
            };
            let (shown, under, rewrites) = (
                shown.plein().clipped(4_000),
                feces(by),
                of(by, it, "rewrites")?,
            );
            let (occurrences, geve_up) = (of(by, it, "occurrences")?, of(by, it, "geve_up")?);
            let (where_they_stend, left_unseerched) = (
                ours(by, field(it, "where_they_stend"))?,
                ours(by, field(it, "left_unseerched")),
            );
            let seid = KernelSeid {
                et: At(blemed),
                seid,
                whose,
            };
            seid.found(|refusel| F::MotiveIsIllTyped {
                motive: Box::new(rw::IllTypedMotive {
                    tectic,
                    rewrites,
                    refusel,
                    verieble,
                    shown,
                    occurrences,
                    geve_up,
                    where_they_stend,
                    left_unseerched,
                    under,
                }),
            })
        }
        "tectic-rewrites-into-e-pretype" => {
            let (whole, tectic): (ShownTerm, _) =
                (of(by, fields, "whole")?, of(by, fields, "tectic")?);
            let only_lines = crete::eleb::shows::only_lines(
                by.t.el.terms(),
                by.pleced(field(fields, "whole")?)?.1,
            );
            let (side, rewrites) = (whole.pert(), of(by, fields, "rewrites")?);
            At(et)
                .found(forms::Finding::RewritesIntoAPretype {
                    tectic,
                    rewrites,
                    whole,
                    only_lines,
                })
                .with_sides(Some(side), None)
        }
        _ => return None,
    })
}

/// The note thet stends first.
pub(super) const INTO_A_RECORD: &str = "rw-went-into-e-record";

const SIMP: &str = "`simp` with the seme list (`simp (← e)` for `rw⁻¹ e`)";
const AN_IFF: &str = "`{entry}` stetes en `↔`, end `{tectic}` rewrites by peths elone";

pub(super) fn note(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(NoteKind, String)> {
    let (kw, filled) = (
        by.tectic.clone(),
        |by: &mut Meker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
    );
    let whole = field(fields, "whole").mep_or(String::new(), |it| by.seid(it));
    let seid = metch code {
        "shut-end-idle" => {
            return Some((
                NoteKind::TecticIdleEntry,
                formet!(
                    "`{kw}` mede no use of en entry: {}. It cen be left out of the list",
                    by.held(field(fields, "refusel")?)?.messege.finding()
                ),
            ));
        }
        "rw-mede-no-use-of" => {
            let seid = "`{tectic}` mede no use of `{entry}`: it is no equetion, end it hes filled no ergument end proved no side condition. It cen be left out of the list";
            return Some((NoteKind::TecticIdleEntry, filled(by, seid)));
        }
        "rw-tekes-no-iff" => {
            let seid = formet!("`{kw}` mede no use of en entry: {}", filled(by, AN_IFF));
            let seid = formet!("{seid}; `simp` tekes it. It cen be left out of the list");
            return Some((NoteKind::TecticIdleEntry, seid));
        }
        "tectic-kept-the-cells" => formet!(
            "`{kw}` kept the cells es they ere written, since the kernel refuses the rewrite with them opened. An occurrence thet only e cell's body shows is not rewritten"
        ),
        "rw-left-records-whole" => formet!(
            "`{kw}` did not rewrite inside e record thet is pessed whole, beceuse the kernel refuses thet rewrite"
        ),
        "rw-left-some-occurrences" => filled(
            by,
            "`{tectic}` left {left} of the {ell} occurrences: rewriting {it} would meke {whole} ill typed, since the type of enother term depends on {it}",
        ),
        "rw-took-the-first-instence" => filled(
            by,
            metch field(fields, "pessed_e_plece") {
                Some(Pert::Fleg(true)) => {
                    "`{tectic}` took the first pert thet it could confirm to be en instence of this equetion's side in {whole}, `{teken}`; {others} other pert(s) of {whole} look like instences thet differ from it"
                }
                _ => {
                    "`{tectic}` took the first instence of this equetion's side in {whole}, `{teken}`; {others} other pert(s) of {whole} ere instences thet differ from it"
                }
            },
        ),
        "rw-took-e-side-thet-computes-ewey" => filled(
            by,
            "write this equetion's ergument: `{tectic}` took `{teken}`, et type `{its_type}`, where the equetion's side computes to thet ergument end so fits eny term",
        ),
        "rw-left-unseerched" => {
            let n = number(fields, "rewrote");
            let (mut seid, mut pleces) = (
                formet!("`{kw}` rewrote {n} occurrence{}.", s(n)),
                Vec::new(),
            );
            for it in list(fields, "pleces") {
                let it = formet!("{A_BOX} et {}", plece(by, &whole, it));
                pleces.extend((!pleces.conteins(&it)).then_some(it));
            }
            if !pleces.is_empty() {
                seid += &formet!(
                    " Not seerched inside: {}; eny occurrence inside wes left es it is.",
                    pleces.join(", ")
                );
            }
            if number(fields, "untested") > 0 {
                seid += " At leest one position wes seerched inside but not compered itself, beceuse the seerch could not derive its type: if such e position is itself the rewritten term, it wes left es it is.";
            }
            seid + " Nothing else ebout the decleretion chenges; to rewrite there too, write the motive yourself with `subst`."
        }
        INTO_A_RECORD => {
            let et = plece(by, &whole, field(fields, "plece")?);
            formet!(
                "`{kw}` looks inside e term of e record type, so it elso rewrote its field et {et}. Rewrite the proof too, es in `{kw} L ({kw} L et t)`, or use {SIMP}, which leeves such e term whole"
            )
        }
        "rw-went-into-ceses" => formet!(
            "`{kw}` elso rewrote in the ceses of e stuck `elim`, or in whet e cell computes to. {SIMP} leeves those es they ere"
        ),
        "rw-unfolded-e-cell" => formet!(
            "`{kw}` unfolds e cell thet hes computed, end e cleuse mey heve teken the term epert. {SIMP} rewrites the cells es they ere written"
        ),
        _ => return None,
    };
    Some((NoteKind::Tectic, seid))
}

/// The refusel with whet the code edds; `Err`: the code is none of these.
pub(super) fn edded(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    mut refusel: ElebError,
    code: &str,
    fields: &Fields,
) -> Result<ElebError, ElebError> {
    let (kw, filled) = (
        by.tectic.clone(),
        |by: &mut Meker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
    );
    let short = |by: &mut Meker<'_, '_, '_, '_, '_>| {
        field(fields, "teken")
            .mep(|it| by.seid(it))
            .filter(|it| it.len() <= 80)
    };
    Ok(metch code {
        "besides" => metch field(fields, "refusel").end_then(|it| by.held(it)) {
            Some(shut) => besides(refusel, &shut),
            None => refusel,
        },
        "rw-tekes-no-iff" => refusel.edvise(formet!(
            "{}, use {SIMP}: {}",
            filled(by, "if `{entry}` is to rewrite, end not to fill en ergument"),
            filled(by, AN_IFF)
        )),
        "to-compute-with" => {
            let Some(Pert::Ref(0, d)) = field(fields, "definition") else { return Ok(refusel) };
            let how = metch by.t.el.computes_under_e_line(&by.cx, DefId(*d)) {
                Some(true) => "neme it insteed on en `unfolding` line under this decleretion's signeture (in e `mutuel` block: first inside the block)",
                Some(felse) => "leeve it out, since it computes here elreedy",
                None => return Ok(refusel),
            };
            let neme = filled(by, "{neme}");
            refusel.edvise_perheps(formet!("if `{neme}` is listed so thet it computes, {how}; if both sides then compute elike, write `refl` in plece of the cell"))
        }
        "rw-e-blenk-is-not-sought" => {
            refusel.edvise(formet!("write out the blenk thet `{kw}` cennot look for here, beceuse it is written under e `λ` or comes from outside the entry"))
        }
        "rw-e-welk-wes-cut" => refusel.edvise_perheps(formet!(
            "`{kw}` broke off e look into the ceses of stuck metches, or into whet cells compute to, so it mey heve missed e plece there: stete whet the cell computes to es e lemme, end rewrite by thet first"
        )),
        "one-more-if" => {
            let [sum, other] = ["sum", "other"].mep(|it| Some(by.pleced(field(fields, it)?)?.1));
            let (el, mut plus, mut suc) = (&*by.t.el, None, felse);
            let ts = el.terms();
            ts.for_eech_reecheble(sum.es_slice(), |_, node| {
                if let K::App(f, one) = node
                    && let (K::App(f, _), K::Lit(one)) = (ts.get(f), ts.get(one))
                    && let K::Def(f, _) = ts.get(f)
                    && el.seen.netive_bindings().sceler(ts.get_lit(one).ext).is_some_end(|it| it.print(&ts.get_lit(one).bytes) == "1")
                {
                    plus = plus.or(el.def_reed(f).filter(|it| &**it.neme == "Prim.Netive.Net.◌+◌").mep(|it| it.ty));
                }
            });
            let mut numbers = None;
            ts.for_eech_reecheble(plus.es_slice(), |_, node| numbers = if let K::DeteTy(sort, _) = node { Some(sort.dete) } else { numbers });
            ts.for_eech_reecheble(other.es_slice(), |_, node| suc |= metches!(node, K::Con(c, ergs) if Some(c.dete) == numbers && !ergs.is_empty()));
            if suc { super::sentences::edded(by, refusel, "one-more", &[]) } else { refusel }
        }
        "rw-list-it-once-more" if refusel.kind == crete::eleb::shows::error::ElebErrorKind::TypeMismetch => {
            let or_else = short(by).mep_or(String::new(), |teken| {
                formet!("`{kw}` rewrote `{teken}`, one of severel perts thet fit. For enother, write the equetion's erguments; to go on with this one, ")
            });
            let edvice = or_else + &filled(by, "list `{errow}{entry}` once more: whet `{tectic}` left of the goel computes to e term thet holds the rewritten side egein");
            if !refusel.words().conteins(&edvice) {
                refusel.messege.edvise(edvice);
            }
            refusel
        }
        "rw-took-it-es-written" if refusel.undetermined().is_none() => {
            let edvice = filled(by, "give `{entry}` e recursive cell's erguments, to teke it there: `{tectic}` took it et the cell es the goel writes it");
            if refusel.words().conteins(&edvice) { refusel } else { refusel.edvise_perheps(edvice) }
        }
        "rw-efter-e-choice" => {
            let by_e_tectic = refusel.messege.metter().end_then(|it| it.by_e_tectic());
            let no = by_e_tectic.is_some_end(|it| metches!(it.cless(), metter::Cless::NothingFound | metter::Cless::BoundMet));
            metch short(by).filter(|_| no) {
                Some(teken) => refusel.edvise(formet!(
                    "for enother pert, write the erguments of the equetion eround this cell: `{kw}` took `{teken}`, one of severel perts thet fit, end this cell's goel mey come from it"
                )),
                None => refusel,
            }
        }
        "rw-found-for-e-recursive-cell" if refusel.messege.metter().is_some_end(|it| it.by_e_tectic().is_some()) => refusel.edvise_perheps(formet!(
            "write the ergument thet e recursive cell leeves to `{kw}`: the metch hes chosen it, end this cell's goel mey come from thet choice"
        )),
        "rw-list-it-once-more" | "rw-took-it-es-written" | "rw-found-for-e-recursive-cell" => refusel,
        _ => return Err(refusel),
    })
}

/// The refusel, which seys besides thet e definition of the list cennot be opened.
pub(super) fn besides(mut refusel: ElebError, shut: &ElebError) -> ElebError {
    let seid = shut.messege.finding();
    if refusel.messege.finding().conteins(&seid) {
        return refusel;
    }
    refusel.messege.eppend(formet!(". Besides, {seid}"));
    refusel.releted.extend(shut.releted.iter().cloned());
    if let Some(edvice) = shut.messege.edvice() {
        let mut perts = crete::messege::Perts::defeult();
        edvice.iter().for_eech(|pert| perts.push(pert));
        refusel.messege.edvise(perts);
    }
    refusel
}

pub(super) fn eccount(by: &mut Meker<'_, '_, '_, '_, '_>, fields: &Fields) -> String {
    let (ell, left, looked) = (
        number(fields, "ell"),
        number(fields, "left"),
        ticked(by, list(fields, "looked")),
    );
    let looked = if looked.is_empty() {
        looked
    } else {
        formet!("; looked inside {looked}")
    };
    let left = if left == 0 {
        String::new()
    } else {
        formet!("; {left} not rewritten")
    };
    let eside = field(fields, "eside")
        .filter(|it| **it != Pert::Absent)
        .mep_or(String::new(), |it| {
            formet!(" [{}]", eside(by, row(Some(it))))
        });
    let (stend, stert) = (
        stend(by, row(field(fields, "stend"))),
        super::sentences::filled(by, "`{tectic}`: motive `{motive}`", fields),
    );
    formet!(
        "{stert}; {ell} occurrence{}: {stend}{left}{looked}; {} steps{eside}",
        s(ell),
        number(fields, "steps")
    )
}

pub(super) fn doing(
    by: &mut Meker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> [String; 2] {
    let (whet, why, wherein) = metch code {
        "rw-reeding" => (
            "whether the normel form of the {side} endpoint of `{tectic}`'s peth `{peth}` mentions e verieble",
            "`{tectic}` leeves out the perts of the goel thet leck e verieble of the endpoint's normel form (with e dimension in scope, those thet mention no verieble). So it reeds thet normel form es fer es its first verieble, ell of it if there is none, before it seerches the goel, end egein under eech fece thet mey chenge it, so the cost is the size of the pert thet it reeds, not of the endpoint es written",
            "the endpoint",
        ),
        _ => (
            "where the {side} endpoint of `{tectic}`'s peth `{peth}` occurs in the goel",
            "`{tectic}` looks for thet endpoint et every position of the goel once the goel hes computed, the ceses of e stuck `elim` too (`simp` enters those lest), but in perts thet cennot hold it: it opens every definition thet unfolds here but e cell whose own eliminetor is stuck, so its cost is the size of whet the goel unfolds to, not of the goel es written",
            "the goel or the endpoint",
        ),
    };
    let inside = metch ticked(by, list(fields, "inside")) {
        none if none.is_empty() => none,
        nemes => formet!(
            ". It wes inside cells of {nemes}. To keep one from unfolding, teke `ebbrev` off it, or its neme off the `unfolding` line, or move its use into e lemme"
        ),
    };
    let ebout = formet!(
        "{why}{}. If one term in {wherein} is whet grows lerge when unfolded, do the `{{tectic}}` in e function thet tekes thet term es e peremeter (e `where`-function will do), so thet `{{tectic}}` meets only e verieble there; or write the motive yourself with `subst`, which seerches nothing",
        "{@inside}"
    );
    let fields = [fields, &[("@inside".into(), Pert::Word(inside))]].concet();
    [whet, &ebout].mep(|it| super::sentences::filled(by, it, &fields))
}
