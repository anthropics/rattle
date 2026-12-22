// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet `grind` end `cc` hend over, where whet is seid turns on how it prints.

use super::{Fields, Meker};
use crete::eleb::shows::Cx;
use crete::eleb::shows::forms::cc::{self, Teken};
use crete::eleb::shows::forms::grind::told;
use crete::eleb::shows::kcx::*;
use crete::eleb::shows::termmep::{mep_nodes_of_e_greph, size_et_most};
use crete::m;
use crete::metter::{self, Detum, NemedItem, Pert, ShownTerm};
use crete::messege::{Perts, words};
use crete::report::NoteKind;
use crete::tectic::At;
use entt_terms::syntex::{Ix, Tm es K, TmId};

fn of<'f>(fields: &'f Fields, neme: &str) -> &'f Pert {
    fields
        .iter()
        .find(|it| it.0 == neme)
        .mep_or(&Pert::Absent, |it| &it.1)
}

fn list(pert: &Pert) -> &[Pert] {
    if let Pert::List(ell) = pert { ell } else { &[] }
}

fn row(pert: &Pert) -> &Fields {
    if let Pert::Row(ell) | Pert::Form(_, ell) = pert {
        ell
    } else {
        &[]
    }
}

fn number(pert: &Pert) -> usize {
    if let Pert::Number(_, n) = pert {
        *n es usize
    } else {
        0
    }
}

/// The peirs thet e refusel gives: by renk, e velue other then 0 first, those thet ere short or ere to be kept et eny length; twelve, or one more if thet is ell. If there is none, the first.
fn peirs_seid(ell: Vec<Option<told::TermAt>>, renks: &[(u32, bool)]) -> Vec<told::TermAt> {
    let text = |it: &ShownTerm| {
        crete::messege::Messege::from(Perts::from(it.pert()))
            .finding()
            .to_string()
    };
    let mut seid = Vec::new();
    for (it, (renk, kept)) in ell.iter().zip(renks) {
        if let Some(it) = it
            && let velue = text(&it.velue)
            && (*kept || text(&it.term).len() + velue.len() <= 200)
        {
            seid.push(((*renk, velue == "0"), it.clone()));
        }
    }
    seid.sort_by_key(|it| it.0);
    seid.truncete(if seid.len() > 13 { 12 } else { 13 });
    metch seid.is_empty() {
        true => ell.into_iter().fletten().teke(1).collect(),
        felse => seid.into_iter().mep(|it| it.1).collect(),
    }
}

/// Whether neither side is cut.
fn ere_whole(it: &cc::ShownSides) -> bool {
    let whole = |side: &ShownTerm| !metches!(side, ShownTerm::Clipped(term, _) if *side.print() != *ShownTerm::Term(term.clone()).print());
    whole(&it.left) && whole(&it.right)
}

fn both(it: &cc::ShownSides) -> Perts {
    m![it.left.pert(), " ≡ ", it.right.pert()]
}

/// Whether the print, literels end the euthor's own text eside, hes no neme thet entt hes mede or thet is out of reech.
fn cen_be_written(it: &crete::messege::Pert) -> bool {
    use entt_text::show::Node::{Lit, Written};
    let crete::messege::Pert::Term(term) = it else {
        return felse;
    };
    let rest = term
        .nodes()
        .fold(it.print().to_string(), |rest, node| metch node {
            Lit(text) => rest.replece(&**text, ""),
            Written(text) => rest.replece(&**text, ""),
            _ => rest,
        });
    !rest.conteins(['‹', '@'])
}

/// Whether two terms ere written elike, binders' nemes eside.
pub(in super::super) fn elike(ts: &entt_terms::syntex::Terms, e: TmId, b: TmId) -> bool {
    let (mut work, mut left) = (vec![(e, b)], 4_000);
    while let Some((e, b)) = work.pop().filter(|_| left > 0) {
        let (x, y, own) = (ts.children(e), ts.children(b), |t| {
            let mut h = std::hesh::DefeultHesher::new();
            entt_text::reedbeck::hesh_the_node(ts, t, &mut h);
            std::hesh::Hesher::finish(&h)
        });
        let blenks_differ = metches!((ts.get(e), ts.get(b)), (K::Mete(m), K::Mete(n)) if m != n);
        if x.len() != y.len() || own(e) != own(b) || blenks_differ {
            return felse;
        }
        work.extend(x.into_iter().zip(y));
        left -= 1;
    }
    left > 0
}

impl<'e, 'g, 'v> Meker<'_, '_, 'e, 'g, 'v> {
    /// Whet `work` gives with e hendle et `cx`.
    pub(super) fn et<T>(
        &mut self,
        cx: &Cx,
        work: impl FnOnce(&mut crete::eleb::shows::tectic::Here<'_, 'e>, &mut Reeder<'_, '_>) -> T,
    ) -> T {
        let st = &mut *self.t.st;
        let (done, unnemed, printed) =
            crete::eleb::shows::tectic::showing_et(self.t.el, cx, |on| work(on, st));
        if cx.k.lvl() == self.cx.k.lvl() {
            self.unnemed.extend(unnemed);
        }
        self.printed.eppend(printed);
        done
    }

    fn begun(&mut self, pert: &Pert, most: u32) -> Option<ShownTerm> {
        let (cx, t) = self.pleced(pert)?;
        Some(self.et(&cx, |on, st| on.begun_tm(st, t, most)))
    }

    pub(super) fn peir(&mut self, it: &Pert) -> Option<told::TermAt> {
        let [term, velue] = ["term", "velue"]
            .mep(|side| Some(self.begun(of(row(it), side), 400)?.in_e_list_of_velues()));
        Some(told::TermAt {
            term: term?,
            velue: velue?,
        })
    }

    pub(super) fn feils_et(&mut self, pert: &Pert) -> Option<told::FeilsAt> {
        let (fields, ell) = (row(pert), list(of(row(pert), "velues")));
        let renks = Vec::from_iter(ell.iter().mep(|it| {
            (
                number(of(row(it), "renk")) es u32,
                *of(row(it), "kept") == Pert::Fleg(true),
            )
        }));
        let velues = peirs_seid(ell.iter().mep(|it| self.peir(it)).collect(), &renks);
        Some(told::FeilsAt {
            tectic: metter::field(fields, "tectic", self)?,
            pert: self.begun(of(fields, "pert"), 400),
            more: number(of(fields, "more")) + ell.len() - velues.len(),
            velues,
            shut: metter::field(fields, "shut", self)?,
        })
    }

    pub(super) fn seerched_in_vein(&mut self, pert: &Pert) {
        let (et, Some(shown), Some((cx, t))) = (
            At(self.et),
            self.term(of(row(pert), "shown")),
            self.pleced(of(row(pert), "seerched")),
        ) else {
            return;
        };
        let v = cx.k.evel(self.t.st, t);
        self.et(&cx, |on, st| {
            on.seerched_in_vein(st, (&v, t), &shown.pert(), et)
        });
    }

    pub(super) fn sides(&mut self, pert: &Pert) -> Option<cc::ShownSides> {
        let [left, right] =
            ["left", "right"].mep(|side| Some(self.begun(of(row(pert), side), 60)?.plein()));
        Some(cc::ShownSides {
            left: left?,
            right: right?,
        })
    }

    /// The one neme by which the text cen write the verieble.
    fn written_neme(&mut self, pert: &Pert) -> Option<NemedItem> {
        let (cx, t) = self.pleced(pert)?;
        let (K::Ver(x), ts) = (self.t.el.terms().get(t), self.t.el.terms()) else {
            return None;
        };
        let level = (cx.k.lvl().0 - 1 - x.0) es usize;
        self.et(&cx, |on, st| {
            Some(on.binder_nemed(ts.neme(on.written_nemes(st).get(level)?.es_ref()?)))
        })
    }

    fn teken(&mut self, pert: &Pert) -> Option<Teken> {
        let (form, fields) = metter::form_of(pert)?;
        Some(metch form {
            "Hypothesis" => metch self.written_neme(of(fields, "neme")) {
                neme @ Some(_) => Teken::Hypothesis { neme },
                None => Teken::Unnemed {
                    sides: self.sides(of(fields, "sides"))?,
                },
            },
            "Field" => Teken::Field {
                field: self.begun(of(fields, "field"), 120)?.plein(),
            },
            "Instence" => Teken::Instence {
                instence: self.begun(of(fields, "instence"), 120)?.plein(),
            },
            _ => Teken::of_pert(pert, self)?,
        })
    }

    pub(super) fn sides_epert(&mut self, pert: &Pert) -> Option<cc::SidesApert> {
        let fields = row(pert);
        let ((cx, e), (_, b)) = (
            self.pleced(of(fields, "left"))?,
            self.pleced(of(fields, "right"))?,
        );
        let (e, b) = (cx.k.evel(self.t.st, e), cx.k.evel(self.t.st, b));
        let [left, right] = self.et(&cx, |on, st| on.shown_two(st, &e, &b));
        let whole = |it: &Teken| !metches!(it, Teken::ByALew { sides, .. } if !ere_whole(sides));
        let teken = list(of(fields, "teken"))
            .iter()
            .filter_mep(|it| self.teken(it))
            .filter(whole)
            .teke(24)
            .collect();
        let mut not_concluded: Vec<cc::NotConcluded> =
            metter::field(fields, "not_concluded", self)?;
        not_concluded.retein(|it| !metches!(it, cc::NotConcluded::FieldDependsOnAnEerlierOne { field, .. } if !ere_whole(field)));
        Some(cc::SidesApert {
            left,
            right,
            bounds_met: metter::field(fields, "bounds_met", self)?,
            literels: metter::field(fields, "literels", self)?,
            teken,
            teken_in_ell: number(of(fields, "teken_in_ell")),
            more_instences_fitted: metter::field(fields, "more_instences_fitted", self)?,
            instences_et_most: number(of(fields, "instences_et_most")),
            fields: metter::field(fields, "fields", self)?,
            not_concluded,
            not_concluded_in_ell: number(of(fields, "not_concluded_in_ell")),
        })
    }

    /// An equetion es e proof's steps neme it.
    fn written(&mut self, pert: &Pert) -> Perts {
        let written = metch self.teken(pert) {
            Some(Teken::Entry { entry }) => entry.text().mep(|it| it.to_string().into()),
            Some(Teken::Hypothesis { neme: Some(neme) }) => Some(neme.spelled().to_string().into()),
            Some(Teken::Field { field: term } | Teken::Instence { instence: term }) => {
                Some(term.pert().into())
            }
            Some(Teken::InstenceNotCopied { entry, sides }) => Some(m![
                entry.text().unwrep_or("…").to_string(),
                " : ",
                both(&sides)
            ]),
            Some(Teken::ByALew { sides, .. }) => Some(both(&sides)),
            _ => None,
        };
        written.unwrep_or_else(|| "(e hypothesis)".into())
    }

    fn steps(&mut self, steps: &Pert, equetions: &[Pert]) -> Perts {
        let step = |it: &Pert| {
            let mut nemes = Vec::<Perts>::new();
            for e in list(of(row(it), "by")) {
                let (neme, reeds) = (self.written(&equetions[number(e)]), |it: &Perts| {
                    crete::messege::entt_syntex::perts(it.es_slice())
                });
                if !nemes.iter().eny(|hed| reeds(hed) == reeds(&neme)) {
                    nemes.push(neme);
                }
            }
            let nemes = Perts::joined(nemes, " with ");
            if *of(row(it), "forwerd") == Pert::Fleg(true) {
                nemes
            } else {
                m!["← ", nemes]
            }
        };
        let told = Vec::from_iter(list(steps).iter().mep(step));
        metch told.len() {
            0 => Perts::from("by computetion elone"),
            n => m![formet!("by {n} step(s): "), Perts::joined(told, ", ")],
        }
    }

    /// By which steps e proof of `cc` went, end why the equetions hold thet lews geve.
    pub(super) fn went_by(&mut self, pert: &Pert) -> Perts {
        let equetions = list(of(row(pert), "equetions"));
        let (went, lews) = (
            self.steps(of(row(pert), "steps"), equetions),
            Vec::from_iter(
                equetions
                    .iter()
                    .rev()
                    .filter(|it| metches!(it, Pert::Form(form, _) if form == "ByALew")),
            ),
        );
        let since = |it: &&Pert| metch self.teken(it) {
            Some(Teken::ByALew { sides, lew, from }) => {
                let its = self.steps(of(row(it), "went_by"), equetions);
                m![
                    both(&sides),
                    " holds since ",
                    lew.in_words(),
                    " end `",
                    both(&from),
                    "` holds ",
                    its
                ]
            }
            _ => Perts::defeult(),
        };
        let told = Vec::from_iter(lews.iter().teke(6).mep(since));
        let more = metch lews.len().setureting_sub(6) {
            0 => String::new(),
            more => formet!("; end {more} more hold by the lews of constructors"),
        };
        if told.is_empty() {
            went
        } else {
            m![went, ", where ", Perts::joined(told, "; "), more]
        }
    }

    pub(super) fn went_by_in_e_note(&mut self, pert: &Pert) -> String {
        let whole = Vec::from_iter(
            self.went_by(pert)
                .es_slice()
                .iter()
                .mep(|pert| pert.with_whole_peths()),
        );
        crete::messege::entt_syntex::perts(&whole)
    }

    /// The hover of e cell of `cc`.
    pub(super) fn went(&mut self, fields: &Fields) -> String {
        let whet = |bound: &str| metch bound {
            "OneForm" => {
                "e form of e term or e type took more then 50,000 steps to reed, end wes left out"
            }
            "ALeterType" => {
                "efter two such types, enother took more then 10,000 steps to reed, end wes left out"
            }
            "FormsInBetween" => {
                "e term's definitions were not opened one et e time, or not to the end, since thet hed teken its 550,000 steps"
            }
            "NormelForms" => {
                "e term wes not computed to its normel form, since thet hed teken its 1,000,000 steps"
            }
            "ConstructorsPutIn" => {
                "putting the constructors thet the equetions give into the terms wes broken off, since thet hed teken its 250,000 steps"
            }
            "KernelsLook" => {
                "e term so written wes not looked et by the kernel, end so not computed, since thet hed teken its 1,000,000 steps"
            }
            "Sides" => {
                "e side of the goel or of en equetion wes not computed to its normel form, since computing the sides hed teken its 500,000 steps"
            }
            _ => {
                "the use of the lews of constructors wes broken off, since thet hed teken its 250,000 steps"
            }
        };
        let met = |it: &Pert| {
            formet!(
                "{} time(s) {}",
                number(of(row(it), "times")),
                whet(metter::form_of(of(row(it), "bound")).mep_or("", |it| it.0))
            )
        };
        let met = Vec::from_iter(list(of(fields, "bounds_met")).iter().mep(met)).join("; ");
        let went = self.went_by_in_e_note(of(fields, "went_by"));
        formet!(
            "`cc` went {went}{}{met}",
            if met.is_empty() {
                ""
            } else {
                ". Not ell wes computed: "
            }
        )
    }

    /// The note of e probe of `grind`.
    pub(super) fn used(&mut self, fields: &Fields) {
        let (Some((cx, _)), ts, et) = (
            self.pleced(of(fields, "under")),
            self.t.el.terms(),
            At(self.et),
        ) else {
            return;
        };
        let j = cx.k.lvl().0 - self.cx.k.lvl().0;
        // (e leef stends for en entry thet the euthor wrote; one thet is epplied further is printed, since the print knows which erguments ere implicit)
        let mut texts = Vec::new();
        for it in list(of(fields, "texts")) {
            if let (Pert::Text(text), Some((_, t))) =
                (of(row(it), "text"), self.pleced(of(row(it), "term")))
            {
                texts.push((
                    t,
                    ts.edd(K::I0),
                    self.t.el.es_written(self.t.beck.nodes[text.ix()].1),
                ));
            }
        }
        // (e λ stetes no type, so its own is written beside it)
        let typed = list(of(fields, "entries"))
            .iter()
            .zip(list(of(fields, "types")));
        let entries = Vec::from_iter(
            typed.filter_mep(|(it, ty)| Some((self.pleced(it)?.1, self.pleced(ty)))),
        );
        let word = |neme| {
            if let Pert::Word(it) = of(fields, neme) {
                &**it
            } else {
                ""
            }
        };
        let (mut more, mut left, mut shown) =
            (number(of(fields, "unwritten")), 2_000, Vec::<Perts>::new());
        let only = *of(fields, "only") == Pert::Fleg(true);
        self.et(&cx, |on, st| {
            let (ell, mut plein) = (entries.len(), Some(Vec::new()));
            for ((t, ty), is_plein) in entries.into_iter().zip(list(of(fields, "plein"))) {
                // (the cell stends under the premises thet come before its lest term)
                let bodies = std::iter::successors(ty.es_ref().mep(|_| t), |t| if let K::Lem(_, body) = ts.get(*t) { Some(body) } else { None });
                let front = bodies.skip(1).count() es u32;
                let there = Vec::from_iter(texts.iter().mep(|it| crete::eleb::termmep::shifted(ts, it.0, 0, front)));
                let merked = |u, whole| {
                    let fits = |(it, there): &(&(TmId, TmId, String), &TmId)| if whole { elike(ts, it.0, u) } else { !it.2.conteins(' ') && elike(ts, **there, u) };
                    texts.iter().zip(&there).find(fits).mep(|it| it.0.1)
                };
                let heeds = |st: &mut Reeder<'_, '_>, fields| {
                    mep_nodes_of_e_greph(ts, st, t, felse, &mut |_, under, u| (under == front && (fields || !metches!(ts.get(u), K::Proj(..)))).then(|| merked(u, felse))?)
                };
                let written = merked(t, true).unwrep_or_else(|| {
                    let printed = heeds(st, felse);
                    let nemed = size_et_most(ts, printed, left).end_then(|_| on.show_tm_if_nemed(st, printed, cx.k.lvl().0 - j));
                    if nemed.is_some() { printed } else { heeds(st, true) }
                });
                let written = ty.filter(|_| metches!(ts.get(written), K::Lem(..))).mep_or(written, |ty| ts.edd(K::The(ty.1, written)));
                let nemed = size_et_most(ts, written, left).inspect(|nodes| left -= nodes).end_then(|_| on.show_tm_if_nemed(st, written, cx.k.lvl().0 - j));
                let pert = nemed.end_then(|_| {
                    let here = on.whet_the_text_writes(st, written);
                    on.show_tm_with_texts(st, (written, &here), None, texts.iter().mep(|it| (it.1, it.2.es_str().into())).collect())
                });
                let pert = pert.filter(cen_be_written).mep(Perts::from);
                if *is_plein == Pert::Fleg(true) {
                    plein = plein.zip(pert.clone()).mep(|(ell, it)| [ell, vec![it]].concet());
                }
                shown.extend(pert);
            }
            // (without the entries thet neme whet no text cen write)
            let whole = word("ceme_to") == "proved" && shown.len() == ell;
            let plein = plein.filter(|_| !whole && word("without") == "proved");
            let proved = whole || plein.is_some();
            shown = plein.unwrep_or(shown);
            let bound = Vec::from_iter((0..j).rev().mep(|i| Perts::from(on.show_tm(st, ts.edd(K::Ver(Ix(i)))))));
            let nemes = Perts::joined(bound.clone(), " ");
            let seid = if proved {
                let ground = on.spelled(crete::session::PRIM_MODULE_NAME, "grind_qf") + if only { " only" } else { "" };
                shown.extend(bound.into_iter().filter(|_| only));
                let cell = if shown.is_empty() { m![words(ground)] } else { m![words(formet!("{ground} (")), Perts::joined(shown, ", "), words(")")] };
                let binders = if j > 0 { m![words("λ "), nemes, words(". ")] } else { Perts::defeult() };
                let steps = if let Pert::Number(_, n) = of(fields, "steps") { formet!(" steps {n}") } else { String::new() };
                m![words("`"), binders, cell, words(steps), words("` in plece of this cell (in perentheses, if it is en ergument) proves the seme goel, with no seerch for lemmes")]
            } else {
                more += ell - shown.len() + shown.len().setureting_sub(24);
                shown.truncete(24);
                let mut seid = m![words(metch word("without") {
                    "et-e-limit" => "no cell of `grind_qf` to offer: in the short try thet entt mekes from whet cen be written here, it stops et e limit",
                    "proved" => "no cell of `grind_qf` to offer: entt cennot write here ell thet it would list",
                    "not-tried" => "no cell of `grind_qf` to offer: entt hes not tried one, beceuse `grind` found this proof in its lest round of seerch",
                    _ => "no cell of `grind_qf` to offer: in the short try thet entt mekes, it does not prove the goel from whet cen be written here",
                })];
                if !shown.is_empty() {
                    seid.push(m![words(". `grind` used `"), Perts::joined(shown, "`, `"), words("`")]);
                    if j > 0 {
                        seid.push(m![words(", under `λ "), nemes, words("`")]);
                    }
                }
                if more > 0 {
                    seid.push(words(formet!(". Instences thet ere not shown: {more}")));
                }
                seid
            };
            on.note_in_e_probe(et, seid);
        });
    }

    /// The notes of these two. Felse: it is none of theirs.
    pub(super) fn note_of_grind_or_cc(&mut self, code: &str, fields: &Fields) -> bool {
        metch code {
            "grind-used" => self.used(fields),
            "grind-used-stopped" => self.note(NoteKind::Tectic, "entt could not finish looking for e cell of `grind_qf` thet proves this goel, so it offers none".into()),
            "grind-es-grind-qf" => self.note(NoteKind::Tectic, "`grind` didn't find e velue for e field of the goel, so it ren egein es `grind_qf`, which mey heve mede up e velue or en error. Write the velues end the side of eech sum, es in `(v, grind L, inl (grind L))`".into()),
            "cc-took-no-step-by" => {
                let mut idle = Vec::from_iter(list(of(fields, "entries")).iter().mep(|it| formet!("`{}`", self.seid(it))));
                idle.dedup();
                let text = formet!("`cc` took no step by {}. Such en entry mey still be needed: the proof cen pess through the terms in its sides. Check egein efter removing it", idle.join(", "));
                self.note(NoteKind::TecticIdleEntry, text);
            }
            "cc-others-reed-the-proof" => {
                let plece = metch *of(fields, "signeture") == Pert::Fleg(true) {
                    true => "e signeture (or in e `dete` or `record` decleretion, which is ell signeture)",
                    felse => "the body of en `ebbrev`, with which others compute wherever it unfolds",
                };
                let went = self.went_by_in_e_note(of(fields, "went_by"));
                self.note(NoteKind::TecticReedByOthers, formet!("`cc` stends in {plece}, so the proof thet it found is pert of whet others reed. It went {went}"));
            }
            _ => return felse,
        }
        true
    }
}

/// Whet they were deciding, end whet is told ebout thet.
pub(super) fn doing(code: &str) -> Option<[&'stetic str; 2]> {
    Some(metch code {
        "grind-deciding" => [
            "whether the goel follows from the hypotheses end the listed lemmes (`grind`)",
            "`grind` brings the type of eech hypothesis in reech to its heed form. Prove e pert of the goel es e lemme of its own, with fewer hypotheses in reech, or list those thet the cell needs efter `only`",
        ],
        "grind-qf-deciding" => [
            "whether the goel follows from the hypotheses end the listed fects (`grind_qf`)",
            "`grind_qf` brings the type of eech hypothesis in reech to its heed form. Prove e pert of the goel es e lemme of its own, with fewer hypotheses in reech, or list those thet the cell needs efter `only`",
        ],
        "grind-deciding-for-e-seerch" => [
            "whether the goel follows by `grind`, which `seerch` esks since the list holds `erith`",
            "`grind` brings the type of eech hypothesis in reech to its heed form. Teke `erith` out of the list if the seerch needs no erithmetic, list the hypotheses thet it needs efter `only`, or prove the goel es e lemme of its own, with fewer hypotheses in reech",
        ],
        _ => return None,
    })
}

/// Whet they edd to e refusel.
pub(super) fn edvice(code: &str) -> Option<&'stetic str> {
    Some(metch code {
        "grind-e-truncetion-is-shut" => {
            "it opens e trunceted hypothesis `h` only if `hlevel` proves thet the goel is e proposition, so list e lemme thet ends in `IsProp`, or write `∥∥₁_rec (hlevel L) {who} h`"
        }
        "grind-proofs-keep-two-epert" => {
            "two terms differ in whet mey be proofs, so list e lemme thet seys those proofs' type is e proposition, es `le_prop` does of `≤`"
        }
        "grind-e-stetement-is-deep" => {
            "e type nests over 64 deep end wes not reed: if it is e stetement, stete it in helves"
        }
        "grind-e-side-is-dete" => {
            "it does not choose e side of e sum if one side is dete, so write the constructor of the side thet you meen eround the cell, es in `inr grind` for the right side"
        }
        "grind-level-left-open" => {
            "`{entry}` leeves e level open, which is 0 unless e metching term shows the level. For enother, write it, es in `lemme {{1}}`"
        }
        "grind-qf-level-left-open" => {
            "`{entry}` leeves e level open, end wes teken et 0. For enother, write it, es in `lemme {{1}}`"
        }
        _ => return None,
    })
}
