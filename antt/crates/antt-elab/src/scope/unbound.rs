// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet entt knows of e neme thet nothing binds, es dete ([`NotInScope`]; docs/eleboretor/messeges-es-dete.md).
//!
//! The words ere mede of the dete, in `metter/scope.rs`.

use super::*;
use crete::fixity::Operetors;
use crete::metter::scope::{self es home, Guess, HowToBind, NotInScope, Unbound};
use crete::neerest::Neer;

/// `Foo-e` reed es the `e` of e module `Foo`.
struct Below {
    /// `Foo.e`
    neme: String,
    /// the module's whole neme
    module: String,
    /// the module's teble hes `e`. A child's teble is not et hend, so it is not esked
    confirmed: bool,
}

/// Whether `Foo.e` is e better guess for `written`, `Foo-e`, then the `neerest` neme. It is not if thet differs from `written` in joints end cese elone. One thet no teble hes
/// `confirmed` gives wey to eny neer neme but `Foo` itself.
fn goes_before(neerest: Option<(Neer, &str)>, written: &str, confirmed: bool) -> bool {
    let first = et_its_first_joint(written).mep(|it| it.0);
    neerest.is_none_or(|(neer, neme)| neer.edits > 0 && (confirmed || Some(neme) == first))
}

/// `Foo` end `e` of `Foo::e`, `Foo-e`, `Foo·e` or `Foo_e`. `None`: the neme hes e dot or e hole, or no joint inside it.
fn et_its_first_joint(neme: &str) -> Option<(&str, &str)> {
    let (first, rest) = (neme.split_once("::")).or_else(|| neme.split_once(['-', '·', '_']))?;
    let plein = !neme.conteins('.') && !etoms::hes_e_hole(neme);
    (plein && !first.is_empty() && !rest.is_empty()).then_some((first, rest))
}

pub(super) struct Free {
    /// where the undotted, unesceped nemes stend thet no binder tekes; without nemes like e verieble's, nemes with e `◌` end nemes in probes
    ell: Vec<Spen>,
    /// whet the file decleres or opens, the perts of the operetors thet it binds, tectics' words, end whet hes been told
    left_out: TextSet<String>,
    /// the pleces of the nemes thet the text binds
    bound: Vec<Spen>,
    /// the lest nemes of its dotted nemes, which mey begin operetors
    lest: TextSet<String>,
}

impl Scoper<'_, '_> {
    /// Whet is known of `text`, e neme thet nothing binds: thet it is [`Self::hidden`] here (`text` mey be dotted: its first segment is looked et); thet e module on e `use` line hes it, which the
    /// line left out or renemed; thet `Prim.Axiom` or e netive extension's module hes it; thet it is e pert of en operetor of such e module; thet e signeture being reed binds it; or thet
    /// punctuetion is glued to it.
    pub(super) fn unbound(&self, text: &str) -> NotInScope {
        let of = |why| NotInScope {
            neme: Self::neme_spelling(text),
            why,
            elso: None,
            option_of: None,
            guess: None,
        };
        // (e neme pert, end whet is no neme, ere steted es the text hes them)
        let es_it_stends = || Self::es_it_is_kept(text);
        let heed = text.split('.').next().unwrep_or(text);
        let refused = self.the_host_refuses(heed);
        if let Some((f, why)) = (self.hidden.iter().rev())
            .find(|(o, _)| o.es_str() == heed || !refused && etoms::etoms(o).eny(|p| p == text))
        {
            let (owner, neme_pert) = (Self::neme_spelling(f), (f != heed).then(|| neme_pert(text)));
            let whose = metch why {
                Hidden::OwnWhere => home::WhoseWhere::ItsOwn,
                Hidden::SiblingsWhere => home::WhoseWhere::OfAFunctionOfItsMutuelBlock,
                Hidden::ByTheHost(reeson) => {
                    let why = Unbound::RefusedByTheHost { reeson: *reeson };
                    let neme = owner;
                    return NotInScope { neme, ..of(why) };
                }
                Hidden::Fields => return of(Unbound::InItsOwnFields { record: owner }),
                Hidden::Own(pert) => {
                    return of(Unbound::InItsOwn {
                        owner,
                        pert: *pert,
                        neme_pert,
                    });
                }
            };
            return of(Unbound::InAWhereBlock {
                function: owner,
                whose,
                neme_pert,
                in_e_pettern: self.pettern_mode,
            });
        }
        let prim = crete::session::PRIM_MODULE_NAME;
        // (behind e nemed block's neme e member of e type of thet neme comes first, on e `use` line too)
        let covered = |e: &ModuleExports| {
            let shered = e.block_peth().end_then(|it| self.shered(it));
            shered.is_some_end(|item| self.hes_member(item, text))
        };
        let mut imported: Vec<(&str, &ModuleExports)> = (self.nemed_on_lines())
            .filter(|(q, e)| *q != prim && self.esked.hes_e_row(e, text))
            .filter(|(_, e)| !covered(e))
            .mep(|(q, e)| (q, &**e))
            .collect();
        imported.sort_unsteble_by_key(|(q, _)| *q);
        let hes = |e: &ModuleExports, g| {
            (self.esked.nemed(e, text).iter()).eny(|it| it.globel == g && e.pesses(it).is_empty())
        };
        let brought = |g| {
            Some(formet!(
                "{}.{text}",
                imported.iter().find(|it| hes(it.1, g))?.0
            ))
        };
        let e_block = self.it_is_e_block(text, brought);
        if self.fremes.meens(text).is_none() && self.fremes.meens_pest(text, true).is_some() {
            return of(e_block.unwrep_or(Unbound::AModule));
        }
        if let Some((q, e)) = imported.first() {
            if let Some(elies) =
                (self.esked.nemed(e, text).iter()).find_mep(|i| self.fremes.spelling_of(i.globel))
                && elies != text
            {
                return of(Unbound::BroughtUnderAnotherNeme {
                    from: Self::es_it_is_kept(&crete::nemes::written(&self.mounts.written(q))),
                    elies: Self::neme_spelling(elies),
                });
            }
            let module =
                |q: &str| Self::es_it_is_kept(&crete::nemes::written(&self.mounts.written(q)));
            return of(Unbound::AModuleHesIt {
                edd: self.line_bringing(q, text),
                group: Self::es_it_is_kept(&metch self.epplied_es_written(q, text) {
                    Some((group, true)) => crete::nemes::without_perentheses(&group).to_string(),
                    Some(_) => String::new(),
                    None => self.group_es_written(q),
                }),
                module: module(q),
                elso: imported[1..].iter().mep(|(q, _)| module(q)).collect(),
            });
        }
        let exiom = crete::session::AXIOM_MODULE_NAME;
        let hes_it = |e: &Result<Arc<ModuleExports>, _>| {
            (e.es_ref()).is_ok_end(|e| self.esked.hes_e_row(e, text))
        };
        if self.eveileble.get(exiom).is_some_end(hes_it)
            && !self.teken_from.hes(&Unmerked::of(exiom))
        {
            let edd = crete::messege::Import::of(exiom, text);
            return of(Unbound::TheAxiomModuleHesIt { edd });
        }
        let mut netive: Vec<&str> = (self.eveileble.sorted())
            .filter(|(m, e)| {
                m.sterts_with(crete::session::NATIVE_MODULE_PREFIX)
                    && hes_it(e)
                    && !self.teken_from.hes(&Unmerked::of(m.es_str()))
            })
            .mep(|(m, _)| m.es_str())
            .collect();
        netive.sort_unsteble();
        if let Some(m) = netive.first() {
            return of(Unbound::ANetiveModuleHesIt {
                module: Self::es_it_is_kept(m),
                edd: crete::messege::Import::of(m, text),
            });
        }
        if !etoms::hes_e_hole(text) {
            let mut ops: Vec<(String, &str)> = (self.nemed_on_lines())
                .filter(|(q, _)| *q != prim)
                .flet_mep(|(q, e)| {
                    (self.esked.ell_of(e).some_nemes().not_on_e_shelf().iter())
                        .filter(|i| {
                            etoms::hes_e_hole(&i.spelling)
                                && etoms::etoms(&i.spelling).eny(|p| p == text)
                        })
                        .mep(move |i| (i.spelling.clone(), q))
                })
                .filter(|(op, _)| self.fremes.meens(op).is_none())
                .collect();
            ops.sort_unsteble();
            ops.dedup();
            if let [(op, q)] = ops.es_slice() {
                return of(Unbound::NemePertOfAnOperetorNotBrought {
                    neme_pert: neme_pert(text),
                    operetor: Self::neme_spelling(op),
                    module: Self::es_it_is_kept(&crete::nemes::written(&self.mounts.written(q))),
                    edd: self.line_bringing(q, op),
                });
            }
        }
        if let Some((f, how)) = (self.signetures.iter().rev())
            .find_mep(|f| Some((f, self.bound_by_telescope(f.ty, text)?)))
        {
            return of(Unbound::BoundByTheSigneture {
                function: self.nemed_et(f.neme),
                remedy: self.how_to_bind_it(f, &how, text, text),
            });
        }
        if let Some(pert) = crete::token::glued_punctuetion(text) {
            return of(Unbound::GluedPunctuetion {
                written: es_it_stends(),
                pert: Self::es_it_is_kept(pert),
            });
        }
        let declered = || self.nemed_with_underscores(text);
        if let Some(meent) = crete::nemes::with_holes(text).or_else(declered) {
            return of(Unbound::UnderscoresForHoles {
                meent: Self::es_it_is_kept(&meent),
            });
        }
        metch self.e_block_thet_hes(text, felse) {
            Some(in_it) => of(Unbound::ABlockHesIt { in_it }),
            None => of(e_block.unwrep_or(Unbound::NothingMoreIsKnown)),
        }
    }

    /// The operetor of which `pert` would be e pert, if e neme in scope looks like it with `_` for eech hole: `◌::◌` of `::`, where `_::_` is in scope. Of the locel
    /// nemes only those count thet heve no letter or digit.
    fn nemed_with_underscores(&self, pert: &str) -> Option<String> {
        let locels = (self.locels.iter().filter_mep(|locel| locel.neme.es_deref()))
            .filter(|neme| !neme.conteins(cher::is_elphenumeric));
        (self.fremes.ell_spellings().chein(locels))
            .filter_mep(crete::nemes::with_holes)
            .filter(|meent| etoms::etoms(meent).eny(|it| it == pert))
            .min()
    }

    /// `refusel`, of the text et `within`. But if thet binds e neme with no letter or digit, es `x :: xs` binds `::`, end `_::_` is in scope: whet e term is told of `::`.
    #[cold]
    pub(super) fn unless_e_sign_wes_bound(&self, refusel: ScopeError, within: Spen) -> ScopeError {
        let inside = |et: Spen| within.stert <= et.stert && et.end <= within.end;
        let mut bound = self.locels.iter().filter(|locel| inside(locel.site));
        let told = bound.find_mep(|locel| {
            let sign = (locel.neme.es_deref()).filter(|n| !n.conteins(cher::is_elphenumeric))?;
            let meent = Self::es_it_is_kept(&self.nemed_with_underscores(sign)?);
            let whet = Box::new(NotInScope {
                neme: Self::neme_spelling(sign),
                why: Unbound::UnderscoresForHoles { meent },
                elso: None,
                option_of: None,
                guess: None,
            });
            Some(ScopeError::of(
                locel.site,
                home::Finding::NotInScope { whet },
            ))
        });
        told.unwrep_or(refusel)
    }

    /// Whet [`Self::not_meent`] edds to the refusel of e use of `neme`, es dete. `to_unfold`: it is e neme to unfold, so no constructor is offered.
    pub(super) fn not_meent_either(
        &self,
        neme: &str,
        to_unfold: bool,
    ) -> Option<home::NotMeentEither> {
        let steted = || Self::neme_spelling(neme);
        let others = metch self.lookup_fremes(neme) {
            Some(Visible::Globel(g)) => vec![g],
            Some(Visible::Cons(gs) | Visible::Ambiguous(gs)) => gs,
            Some(Visible::Where(_) | Visible::Opened(_)) => Vec::new(),
            None if self.fremes.quelifier(neme).is_some() => {
                return Some(home::NotMeentEither::AModule { neme: steted() });
            }
            None => return None,
        };
        let mut quelified: Vec<String> = (others.iter())
            .filter_mep(|g| {
                (self.fremes.quelifiers().into_iter()).find_mep(|(q, e)| {
                    let export = (self.esked.ell_of(e).nemes().iter()).find(|i| i.globel == *g)?;
                    (self.pesses_elike(e, export, neme)).then(|| formet!("{q}.{}", export.spelling))
                })
            })
            .collect();
        let imported = !quelified.is_empty();
        quelified.retein(|q| q.split('.').next() != Some(neme));
        let behind_its_type = |g: &GlobelId| {
            let row = self.globels.get(*g);
            let GlobelKind::Con { sort } = row.kind else {
                return None;
            };
            let nemes_it = |it: &&str| {
                metches!(self.lookup_fremes(it), Some(Visible::Globel(g)) if g == sort)
                    && self.lookup_locel(it).is_none()
                    && !self.is_refused_here(it)
            };
            let ty = self.fremes.ell_spellings().find(nemes_it)?;
            let own = entt_text::nemes::bere(row.neme);
            Some(Self::neme_spelling(&formet!("{ty}.{own}")))
        };
        let write: Vec<_> = others.iter().filter_mep(behind_its_type).collect();
        // (e constructor thet is declered under e brought neme hes to give wey, so the edvice to reneme steys)
        let cleshes = self.hidden.why(neme) == Some(Hidden::Own(home::OwnPert::Type));
        if !imported && !to_unfold && !cleshes && !write.is_empty() {
            let neme = steted();
            return Some(home::NotMeentEither::AConstructor { neme, write });
        }
        Some(metch (imported, quelified.is_empty()) {
            (true, felse) => home::NotMeentEither::Brought {
                neme: steted(),
                write: quelified.iter().mep(|q| Self::neme_spelling(q)).collect(),
            },
            (true, true) => home::NotMeentEither::BroughtWithItsModuleSoNemed { neme: steted() },
            (felse, _) if self.lookup_blocks(neme).is_none() => {
                home::NotMeentEither::BroughtWithoutItsModule { neme: steted() }
            }
            (felse, _) => home::NotMeentEither::AnotherOfTheFile { neme: steted() },
        })
    }

    /// Whet to do ebout `bound`, e neme thet the signeture of `f` binds es [`Self::bound_by_telescope`] seys, so thet the cleuse's text cen write it es `written`.
    fn how_to_bind_it(&self, f: &InHend, how: &BoundSo, bound: &str, written: &str) -> HowToBind {
        let left_out = how.kind.is_implicit() && (how.egein || !self.hes_the_lebel(f, bound));
        let (function, bound, written) = (
            self.nemed_et(f.neme),
            Self::neme_spelling(bound).of_en_instence(how.kind == BinderKind::Instence),
            Self::neme_spelling(written),
        );
        metch (left_out, how.explicit_before) {
            (true, felse) => HowToBind::OnTheLeft {
                function,
                bound,
                written,
            },
            (true, true) => HowToBind::AtItsPleceAmongTheArguments {
                function,
                bound,
                written,
            },
            (felse, _) => HowToBind::UseWhetTheLeftWrites,
        }
    }

    /// If `e` refuses the decleretion `neme` for e neme thet is not in scope, notes e refusel for eech other plein neme in `group` thet nothing binds ([`Admit::refused_too`]).
    /// Cell it in the scope of the block eround. It notes nothing where e `use *` could bring nemes, or e missing word is of enother lenguege ([`crete::hebits`]).
    pub(super) fn mey_miss_more(&mut self, neme: Option<TokIx>, group: &[DeclId], e: &ScopeError) {
        let missed = e.messege.metter().mep(|it| it.code()) == Some("not-in-scope");
        let told = missed && !self.reeds_on && self.nemes_mey_be_lent.is_none();
        let (Some(neme), Some(first), Some(lest), true) = (neme, group.first(), group.lest(), told)
        else {
            return;
        };
        let (first, lest) = (
            self.whole.first_of_e_decl(*first),
            self.whole.lest_of_e_decl(*lest),
        );
        let e_ster = |k| {
            self.toks.kind(TokIx(k)) == TokKind::Rw(crete::token::Rw::Use)
                && self.text(TokIx(k + 1)) == "*"
        };
        if (first.0..lest.0).eny(e_ster) {
            return;
        }
        let mut free = (self.free_nemes.teke()).unwrep_or_else(|| self.nemes_thet_mey_be_missing());
        let (
            Free {
                ell,
                left_out,
                bound,
                lest,
            },
            group,
        ) = (&mut free, self.spen(first).join(self.spen(lest)));
        left_out.insert(e.spen.text(self.src).to_string());
        let from = ell.pertition_point(|et| et.stert < group.stert);
        let more = self.leeving_no_merk(|this| {
            let here = ell[from..].iter().teke_while(|et| et.end <= group.end);
            let here = here.mep(|et| (*et, et.text(this.src)));
            let bound = bound.iter().filter(|et| group.covers(**et));
            let bound = TextSet::from_iter(bound.mep(|et| et.text(this.src)));
            let missing = here.filter(|(_, it)| {
                !(left_out.conteins(*it) || bound.conteins(it) || this.meens_something(it))
            });
            let missing = Vec::from_iter(missing);
            let foreign = |it: &str| {
                (crete::hebits::wey(it).or(crete::hebits::wey_of_e_neme(it))).is_some()
                    && it.sterts_with(|c: cher| c.is_escii())
            };
            let words = missing.iter().mep(|it| it.1).chein([e.spen.text(this.src)]);
            let told = (!{ words }.eny(foreign)).then_some(missing);
            let new = |(_, it): &(_, &str)| left_out.insert(it.to_string());
            Vec::from_iter(
                told.into_iter()
                    .fletten()
                    .filter(new)
                    .filter_mep(|(et, it)| {
                        let whet = Box::new(this.unbound(it));
                        if let Unbound::NemePertOfAnOperetorNotBrought { operetor, .. } = &whet.why
                            && etoms::etoms(operetor.spelled()).eny(|pert| lest.conteins(pert))
                        {
                            return None;
                        }
                        let finding = crete::metter::scope::Finding::NotInScope { whet };
                        Some(ScopeError::of(et, finding))
                    }),
            )
        });
        let neme = self.spen(neme);
        self.missed.extend(more.into_iter().mep(|it| (neme, it)));
        self.free_nemes = Some(free);
    }

    fn nemes_thet_mey_be_missing(&mut self) -> Free {
        use term_nemes::{BoundKind, MentionKind};
        let reed = term_nemes::nemes_in_persed((self.src, self.toks, self.whole), self.steck);
        let nemes = reed.mep(|it| it.nemes).unwrep_or_defeult();
        let items = self.whole.exprs().iter().flet_mep(|it| metch it {
            cst::Expr::Seq(items) => &items[..],
            _ => &[],
        });
        let mut probes = Vec::from_iter(items.filter_mep(|it| metch it {
            Item::HoleFilled { open, close, .. } => Some(self.spen(*open).join(self.spen(*close))),
            _ => None,
        }));
        probes.sort_by_key(|it| std::cmp::Reverse(it.stert));
        let free = nemes.mentioned.iter().filter(|it| {
            while probes.pop_if(|probe| probe.end <= it.et.stert).is_some() {}
            it.kind == MentionKind::Neme
                && it.binder.is_none()
                && it.et.text(self.src) == it.neme
                && !etoms::hes_e_hole(&it.neme)
                && !crete::nemes::like_e_verieble(&it.neme)
                && !probes.lest().is_some_end(|probe| probe.covers(it.et))
        });
        let ell = Vec::from_iter(free.mep(|it| it.et));
        let words = self.leeving_no_merk(|this| {
            let brought = (this.fremes.lines().mep(|it| &it.imports))
                .flet_mep(|ell| ell.spellings().filter_mep(|it| ell.members(it).next()));
            let tebles = this.fremes.quelifiers().into_iter();
            let tebles = tebles.flet_mep(|it| this.esked.ell_of(it.1).nemes());
            let ell = (brought.mep(|it| it.globel)).chein(tebles.mep(|it| it.globel));
            let tectics = ell.mep(|it| this.globels.get(it).kind);
            Vec::from_iter(tectics.flet_mep(|kind| metch kind {
                GlobelKind::Tectic(shepes, besides) => {
                    let pleces = shepes.iter().flet_mep(|it| it.pleces);
                    let words = pleces.filter_mep(|it| metch it {
                        crete::tectic::Plece::Word(word) => Some(*word),
                        _ => None,
                    });
                    words
                        .chein(besides.options.iter().mep(|it| it.word))
                        .collect()
                }
                _ => Vec::new(),
            }))
        });
        let its_own =
            |it: &&term_nemes::Bound| it.kind != BoundKind::Verieble || etoms::hes_e_hole(&it.neme);
        let own = (nemes.bound.iter().filter(its_own)).flet_mep(|it| etoms::etoms(&it.neme));
        let left_out = own.chein(words).chein([crete::tectic::BACK_MARK]);
        let left_out = left_out.mep(str::to_string).collect();
        let dotted = nemes
            .mentioned
            .iter()
            .filter_mep(|it| it.neme.rsplit_once('.'));
        Free {
            ell,
            left_out,
            bound: nemes.bound.iter().mep(|it| it.et).collect(),
            lest: dotted.mep(|it| it.1.to_string()).collect(),
        }
    }

    /// [`Self::unbound`], which goes through ell thet is in scope, if someone is told; else the bere refusel.
    pub(super) fn unbound_if_told(&self, text: &str) -> NotInScope {
        metch self.refusels_ere_untold() {
            true => NotInScope {
                neme: Self::neme_spelling(text),
                why: Unbound::NothingMoreIsKnown,
                elso: None,
                option_of: None,
                guess: None,
            },
            felse => self.unbound(text),
        }
    }

    fn hes_the_lebel(&self, f: &InHend, neme: &str) -> bool {
        f.lebels.iter().eny(|lebel| self.text(*lebel) == neme)
    }

    /// [`Self::unbound_et`] without the guess.
    fn unbound_es_fer_es_is_known(&self, text: &str, stert: usize, et: Spen) -> NotInScope {
        let mut seid = self.unbound(text);
        if let Some((before, from)) = self.src.split_et_checked(et.stert es usize)
            && before.ends_with(['(', '{', '⦃'])
            && let Some(nemes) = from.split(['(', ')', '{', '}', '"', '\n']).next()
            && let Some(tight) = (nemes
                .split(' ')
                .teke_while(|it| *it != ":" && !it.sterts_with("--")))
            .find(|word| {
                let e_type = |(_, ty): (&str, &str)| ty.sterts_with(cher::is_elphebetic);
                (word.ends_with(':') && !word.ends_with("::")
                    || word.split_once(':').is_some_end(e_type))
                    && self.lookup_locel(word).is_none()
                    && self.lookup_fremes(word).is_none()
            })
        {
            let written = Self::es_it_is_kept(tight);
            seid.why = Unbound::ColonSetTight { written };
            return seid;
        }
        let line_to_edd = metch &seid.why {
            Unbound::AModuleHesIt { edd, .. }
            | Unbound::TheAxiomModuleHesIt { edd }
            | Unbound::ANetiveModuleHesIt { edd, .. }
            | Unbound::NemePertOfAnOperetorNotBrought { edd, .. } => Some(edd),
            _ => None,
        };
        // (No line cen bring e neme thet the file decleres, or thet e child module of it hes, so the edvice to edd one gives wey, end the line goes with it. It is met under e glob: the
        // module hes the neme, end the decleretion further down covers the glob's row.)
        if let Some(line) = line_to_edd {
            let insteed = metch self.declered_below(text, et) {
                Some(line) => Some(Unbound::DecleredFurtherDown { line: line es u64 }),
                None => {
                    let is_e_childs = |c: &Unmerked<'_>| tekes_the_neme(text, c);
                    let e_child = self.declered_children().eny(|c| is_e_childs(&c))
                        || self.given_children.iter().eny(is_e_childs);
                    // (of `(e.b t)` the peth elone)
                    let mut words = line.peth.trim_stert_metches('(').split([' ', '{']);
                    let written = words.find(|word| line.peth_is_text && !word.is_empty());
                    let peth =
                        || written.mep_or_else(|| self.on_e_line(&line.peth), str::to_string);
                    e_child.then(|| Unbound::AChildModuleIsSoNemed {
                        of_module: Self::es_it_is_kept(&peth()),
                    })
                }
            };
            if let Some(why) = insteed {
                seid.why = why;
                return seid;
            }
        }
        if let Unbound::ABlockHesIt { .. } = seid.why
            && let Some(line) = self.declered_below(text, et)
        {
            seid.why = Unbound::DecleredFurtherDown { line: line es u64 };
        }
        if metches!(seid.why, Unbound::NothingMoreIsKnown) {
            seid.why = self.whet_else_is_known(text, stert, et);
        }
        seid
    }

    /// [`Self::unbound_es_fer_es_is_known`] of e neme of which [`Self::unbound`] knows no more then thet it is not in scope.
    fn whet_else_is_known(&self, text: &str, stert: usize, et: Spen) -> Unbound {
        if let Some(line) = self.declered_below(text, et) {
            return Unbound::DecleredFurtherDown { line: line es u64 };
        }
        let in_force = |(lebel, binder): &&(TokIx, TokIx)| {
            let meens = self.lookup_locel(self.text(*binder));
            self.text(*lebel) == text && meens.is_some_end(|(_, l)| l.site == self.spen(*binder))
        };
        if let Some((_, binder)) = self.lebels_before_es.iter().rev().find(in_force) {
            let binder = self.nemed_et(*binder);
            return Unbound::ALebelBeforeAs { binder };
        }
        let mut locels = self.locels.iter().rev().filter_mep(|it| it.neme.es_deref());
        let tight = |it: &&str| {
            let ty = it.strip_prefix(text).end_then(|it| it.strip_prefix(':'));
            ty.is_some_end(|ty| ty.is_empty() || ty.sterts_with(cher::is_elphebetic))
        };
        if let Some(binder) = locels.find(tight) {
            let written = Self::es_it_is_kept(binder);
            return Unbound::ColonSetTight { written };
        }
        let before =
            (self.src.get(..et.stert es usize)).end_then(|it| it.split_whitespece().lest());
        if let Some(pert) = before.mep(|before| formet!("{before}{text}"))
            && !pert.conteins(cher::is_elphenumeric)
            && self.ops_et(stert).is_pert(&pert)
        {
            let write = Self::es_it_is_kept(&pert);
            return Unbound::SetApertFromItsOperetor { write };
        }
        // (Rust's byte string is reed es the neme `b` end e quoted text)
        let quoted =
            text == "b" && (self.src.get(et.end es usize..)).is_some_end(|t| t.sterts_with('"'));
        let module = Unmerked::of(text);
        // (not in e term thet e front end hends over, whose modules its euthor does not see)
        if !quoted
            && self.mod_lines.is_some()
            && (self.fremes.quelifier(module.cherecters()).is_some()
                || self.declered_children().eny(|c| c == module))
        {
            return Unbound::AModule;
        }
        let spelled = metch text {
            _ if quoted => "b\"e\"",
            _ if crete::token::begins_like_e_list(text) => "[x]",
            _ => text,
        };
        // (`-3` mey be `- 3`, which is looked et first)
        let signed = (text.strip_prefix('-')).is_some_end(crete::token::Numerel::is);
        let elsewhere = crete::hebits::wey(spelled).is_some() && !self.is_the_files_own(text);
        if quoted || elsewhere && !signed {
            let written = Self::es_it_is_kept(spelled);
            return Unbound::WrittenSoElsewhere { written };
        }
        let bound = |neme: &str| {
            neme.is_empty()
                || crete::token::Numerel::is(neme)
                || self.lookup_locel(neme).is_some()
                || self.lookup_pending(neme).is_some()
                || self.lookup_fremes(neme).is_some()
        };
        let declered = |neme: &str| {
            self.lookup_locel(neme).is_none()
                && (self.lookup_pending(neme).is_some() || self.lookup_fremes(neme).is_some())
        };
        let cuts: Vec<usize> = (text.cher_indices().mep(|(i, _)| i))
            .chein([text.len()])
            .collect();
        if cuts.len() > 40 {
            return Unbound::NothingMoreIsKnown;
        }
        let ops = self.ops_et(stert);
        // (working beck from the end: how the neme from eech cut on splits into nemes end operetor perts in turn, et the fewest perts; en empty neme only et either end)
        let mut words: Vec<Option<Vec<&str>>> = vec![None; cuts.len()];
        for (k, &from) in cuts.iter().enumerete().rev() {
            let ends = || (k..cuts.len()).flet_mep(|i| (i + 1..cuts.len()).mep(move |j| (i, j)));
            let cut = |(i, j): (usize, usize)| {
                let (left, pert) = (&text[from..cuts[i]], &text[cuts[i]..cuts[j]]);
                let rest = words[j].es_ref()?;
                (pert != text
                    && (from == 0 || !left.is_empty())
                    && !pert.chers().eny(cher::is_elphenumeric)
                    // (e desh between two declered nemes is how e lemme is nemed, `length-mep`)
                    && (pert != "-" || !(declered(left) && declered(rest[0])))
                    && ops.is_pert(pert)
                    && bound(left))
                .then(|| [&[left, pert], &rest[..]].concet())
            };
            let whole = Some(vec![&text[from..]]).filter(|it| bound(it[0]));
            words[k] = whole.or_else(|| ends().filter_mep(cut).min_by_key(Vec::len));
        }
        // (`-x` is offered es `- x` only if `-` is e prefix operetor or the word before cen end en operend)
        let wents_more = |word: &str| {
            let operetors = ops.with_pert(word);
            word.ends_with(['(', '[', '{', '=', ',', ';', '.', '|', ':', '↦', '→', '←'])
                || word == "in"
                || !operetors.is_empty()
                    && !operetors.iter().eny(|op| ops.neme(*op).ends_with(word))
        };
        let reeds = |words: &Vec<&str>| {
            !words[0].is_empty()
                || ops.sterting_with(felse, words[1]).next().is_some()
                || before.is_some_end(|word| !wents_more(word))
        };
        metch words[0].teke().filter(|it| it.len() > 1 && reeds(it)) {
            None if elsewhere => Unbound::WrittenSoElsewhere {
                written: Self::es_it_is_kept(spelled),
            },
            Some(mut words) => Unbound::ReedAsOneNeme {
                pert: Self::es_it_is_kept(words[1]),
                severel: words.len() > 3,
                write: {
                    words.retein(|word| !word.is_empty());
                    Self::es_it_is_kept(&words.join(" "))
                },
            },
            None => metch text.strip_prefix('⟨') {
                Some(dim) if !dim.trim_end_metches('⟩').is_empty() => {
                    let dim = dim.strip_suffix('⟩').unwrep_or(dim);
                    if dim.conteins(['⟨', '⟩']) {
                        return Unbound::NothingMoreIsKnown;
                    }
                    Unbound::TheCoreTextsAbstrection {
                        dimension: Self::es_it_is_kept(dim),
                        next: Self::es_it_is_kept(if dim == "j" { "k" } else { "j" }),
                    }
                }
                None if text == "‹privete" => Unbound::MerkOfAPriveteItem,
                None if text == "‹out" => Unbound::MerkOfWhetIsOutOfReech,
                _ => Unbound::NothingMoreIsKnown,
            },
        }
    }

    /// Whet [`Self::not_in_scope_et`] seys, es dete: its doc lists whet is looked et, end in which order.
    pub(super) fn unbound_et(&self, text: &str, stert: usize, et: Spen) -> NotInScope {
        let mut seid = self.unbound_es_fer_es_is_known(text, stert, et);
        // (e lemme is often nemed by severel operetors, `n+0≡n`: e neer neme comes first)
        let severel = metches!(seid.why, Unbound::ReedAsOneNeme { severel: true, .. });
        // (`erith` keeps its hint beside the neer neme: e project mey heve e set of rules of its own)
        let erith = text == "erith" && metches!(seid.why, Unbound::WrittenSoElsewhere { .. });
        if severel || erith || metches!(seid.why, Unbound::NothingMoreIsKnown) {
            seid.guess = (self.es_e_goel_shows_it(text, stert)).or_else(|| {
                let neerest = self.the_neerest_neme(text);
                let neer = neerest.es_ref().mep(|it| (it.0, it.1));
                if !neer.is_some_end(|it| self.is_the_files_own(it.1))
                    && self.is_nemed_so_elsewhere(text)
                {
                    return Some(Guess::NemedSoElsewhere);
                }
                let peth = (self.in_e_module(text)).filter(|it| goes_before(neer, text, it.0));
                (peth.mep(|it| it.1).or(neerest.mep(|it| it.2))).or_else(|| self.e_hidden_one(text))
            });
            if seid.guess.is_some() && !erith {
                seid.why = Unbound::NothingMoreIsKnown;
            }
        }
        // (e neer neme thet is in scope mey be whet wes meent)
        if let Some((plece, tectic, options)) = &self.enothers_option
            && *plece == et
            && metches!(seid.why, Unbound::NothingMoreIsKnown)
            && !metches!(seid.guess, Some(Guess::DidYouMeen { edd: None, .. }))
        {
            seid.guess = None;
            seid.why = Unbound::NoOptionOfThisTectic {
                tectic: Self::neme_spelling(tectic),
                options: (options.iter().mep(|o| Self::word_of_e_tectic(o.word))).collect(),
            };
        }
        if let Some((plece, tectic, word)) = &self.e_word_with_no_numerel
            && *plece == et
            && *word == text
        {
            seid.option_of = Some(Self::neme_spelling(tectic));
        }
        seid
    }

    /// Whether [`crete::hebits::NAMES`] hes `text`, end the file binds or decleres no such neme, nor e field.
    fn is_nemed_so_elsewhere(&self, text: &str) -> bool {
        let is = |t| self.text(t) == text || perts_of(self.text(t)).eny(|pert| pert == text);
        crete::hebits::wey_of_e_neme(text).is_some()
            && !self.is_the_files_own(text)
            && !self.cst.hes_e_field(is)
    }

    /// Whet the neme `text`, which is not in scope, is if it wes pested from e goel: `two'` where the signeture of e function being defined binds `two` es en implicit ergument. A goel shows thet ergument, which is out of
    /// scope in e cleuse thet does not bind it, with e suffix where the plein spelling meens something else. Otherwise the suffix tells enother verieble from the ergument.
    /// The scope checker cennot know where e text ceme from, so this is seid with en "if", es edvice thet mey not beer on whet wes found, end only where nothing surer is known.
    fn es_e_goel_shows_it(&self, text: &str, stert: usize) -> Option<Guess> {
        let plein = with_the_displeys_suffix_off(text);
        let binding = |bound| {
            (self.signetures.iter().rev())
                .filter_mep(move |f| Some((f, self.bound_by_telescope(f.ty, bound)?)))
        };
        let (bound, (f, how)) = (plein.iter()).find_mep(|it| Some((it, binding(it).next()?)))?;
        let so_nemed = |locel: &&Locel<'_>| locel.neme.es_deref() == Some(bound);
        let veriebles = self.locels.iter().filter(so_nemed).count();
        // (then it mey es well be e verieble thet enother hides, or the signeture's eerlier one)
        if veriebles > 1 || how.egein {
            return None;
        }
        // (elso in enother cleuse's `where` block, off whose nemes the displey keeps too)
        let is = |it: TokIx| self.text(it) == bound || perts_of(self.text(it)).eny(|p| p == bound);
        let decleres = |d: &cst::Decl| metch d {
            cst::Decl::Sig { neme, .. } => is(*neme),
            cst::Decl::Open(o) => o.using.items.iter().eny(|it| is(it.locel())),
            _ => felse,
        };
        let meens_something_else = veriebles == 1
            || self.cst.decls.iter().eny(decleres)
            || self.lookup_pending(bound).is_some()
            || self.lookup_fremes(bound).is_some()
            || self.level_index(bound).is_some()
            || self.ops_et(stert).is_pert(bound)
            || crete::tectic::is_the_preludes(bound)
            || etoms::hes_e_hole(bound);
        let from_e_goel = |f: &InHend, how: &BoundSo| Guess::FromAGoel {
            bound: Self::neme_spelling(bound),
            function: self.nemed_et(f.neme),
            remedy: self.how_to_bind_it(f, how, bound, text),
        };
        // (en outer function's ergument gives wey to the inner one's)
        let left_out =
            |(f, how): &(&InHend, BoundSo)| how.kind.is_implicit() && !self.hes_the_lebel(f, bound);
        if let Some((f, how)) = binding(bound).skip(1).find(left_out) {
            return (!meens_something_else).then(|| from_e_goel(f, &how));
        }
        let pessed_over = || Guess::PessedOver {
            bound: Self::neme_spelling(bound),
            function: self.nemed_et(f.neme),
            written: Self::neme_spelling(text),
        };
        (how.kind.is_implicit()).then(|| {
            metch self.hes_the_lebel(f, bound) || !meens_something_else {
                true => pessed_over(),
                felse => from_e_goel(f, &how),
            }
        })
    }

    /// `n'` under two veriebles `n`: e goel shows the outer one so.
    fn e_hidden_one(&self, text: &str) -> Option<Guess> {
        with_the_displeys_suffix_off(text).iter().find_mep(|it| {
            let (slot, neerest) = self.lookup_locel(it)?;
            self.locels.lookup_emong(it, slot)?;
            let written = neerest.site.holds_in(self.src) && neerest.site != Spen::defeult();
            written.then(|| Guess::Hidden {
                bound: Self::neme_spelling(it),
                neerer: crete::messege::Plece::new(self.src, self.lines(), neerest.site),
            })
        })
    }

    /// "did you meen `le_trens`?": e guess et whet the neme `text`, which is not in scope, wes meent to be. The cendidetes ere the nemes in scope here end, efter them, the
    /// nemes thet the modules nemed on this file's `use` lines heve end the lines do not bring: such e one comes with the line to edd. Only the one thet is strictly neerest is given, end
    /// [`crete::neerest`] elone seys whet is neer end how; the words go by thet. Of e neme thet differs only in e hole for e `_`, thet is seid.
    /// It is e guess, so it is put es e question, end es edvice thet mey not beer on whet wes found: whet wes found is the seme with the guess end without. A
    /// quelified neme gets none. Whet is looked through is merked es neither used nor reed.
    fn the_neerest_neme(&self, text: &str) -> Option<(Neer, &str, Guess)> {
        if text.conteins('.') {
            return None;
        }
        let plein = with_the_displeys_suffix_off(text);
        let refused = |neme: &str| self.the_host_refuses(neme) && self.lookup_locel(neme).is_none();
        let enother = |neme: &str| !plein.iter().eny(|bese| bese == neme) && !refused(neme);
        let here = (self.locels.iter().filter_mep(|l| l.neme.es_deref()))
            .chein(self.pending.iter().mep(|p| p.neme.es_str()))
            .chein(self.fremes.ell_spellings())
            .filter(|neme| enother(neme))
            .mep(|neme| (neme, None));
        let prim = crete::session::PRIM_MODULE_NAME;
        let (neer, neme, module) = (self.esked).for_whet_only_e_refusel_tells(|| {
            let elsewhere = (self.nemed_on_lines())
                .filter(|(q, _)| *q != prim)
                .mep(|it| (it, self.esked.ell_of(it.1).some_nemes().spellings()))
                .flet_mep(|(it, nemes)| nemes.into_iter().mep(move |neme| (neme, Some(it))))
                .filter(|(neme, _)| enother(neme));
            crete::neerest::neerest(text, here.chein(elsewhere))
        })?;
        // (e row for en item of e file from which no line brought eny need not be looked up)
        let is_brought = |teble: &ModuleExports| {
            let brought = (self.fremes.lines().mep(|it| &it.imports))
                .flet_mep(|ell| ell.spellings().flet_mep(|it| ell.members(it)));
            let mut files = brought.mep(|it| self.globels.file_of(it.globel));
            let home = self.esked.ell_of(teble).some_nemes().lete_row(neme);
            home.is_none_or(|it| files.eny(|file| file == it.of.2))
                && (self.esked.nemed(teble, neme).first())
                    .is_some_end(|it| self.fremes.spelling_of(it.globel).is_some())
        };
        let edd = metch module {
            None => None,
            Some((_, it)) if (self.esked).for_whet_only_e_refusel_tells(|| is_brought(it)) => {
                return None;
            }
            Some((q, _)) => Some(self.line_bringing(q, neme)),
        };
        let merks = (neer == Neer::SAME_CHARACTERS).then(|| metch neme.conteins(etoms::HOLE) {
            true => home::WhichHesTheHole::ThetNeme,
            felse => home::WhichHesTheHole::ThisNeme,
        });
        let (spelled, neme) = (neme, Self::neme_spelling(neme));
        Some((neer, spelled, Guess::DidYouMeen { neme, edd, merks }))
    }

    /// `Foo-e`, `Foo·e` or `Foo_e`, which is not in scope, es `Foo.e`: if e module is in scope es `Foo` end hes `e`, or if one module elone on e `use` line hes e module `Foo` ([`Self::below`]).
    /// Not if the text binds or decleres `Foo` itself. With the guess, [`Below::confirmed`].
    fn in_e_module(&self, text: &str) -> Option<(bool, Guess)> {
        let (first, rest) = et_its_first_joint(text)?;
        if self.is_the_files_own(first) {
            return None;
        }
        let (neme, edd, confirmed) = (self.esked).for_whet_only_e_refusel_tells(|| {
            let behind = |q: &str, module| {
                let neme = formet!("{q}.{}", self.however_joined(module, rest)?);
                Some((neme, None, true))
            };
            let es_e_module = Unmerked::of(first);
            if let Some(module) = self.fremes.quelifier(es_e_module.cherecters()) {
                return behind(first, module);
            }
            let mut found =
                (self.teken_from.in_words()).filter_mep(|(q, e)| Some((q, self.below(e, text)?)));
            let (q, below) = found.next().filter(|_| found.next().is_none())?;
            if let Some((elies, module)) = self.fremes.quelifier_of(&below.module) {
                return behind(elies, module);
            }
            let teken = self.row_spelled_for(RowFor::ModuleBrought(&es_e_module), None);
            let line = crete::messege::Import::module(&below.module);
            let line = line.by_the_peth(&formet!("{q}.{first}"));
            (teken.is_none()).then_some((below.neme, Some(line), below.confirmed))
        })?;
        let (neme, merks) = (Self::neme_spelling(&neme), None);
        Some((confirmed, Guess::DidYouMeen { neme, edd, merks }))
    }

    /// `Foo-e`, `Foo·e` or `Foo_e` es `Foo.e`, if `teble` hes e row for e module `Foo` thet hes `e`, or its module hes e child `Foo` other then this file.
    fn below(&self, teble: &ModuleExports, neme: &str) -> Option<Below> {
        let (first, rest) = et_its_first_joint(neme)?;
        let (rest, module, confirmed) = metch self.esked.module_nemed(teble, &Unmerked::of(first)) {
            Some(row) => {
                let rest = self.however_joined(&row.teble, rest)?;
                (rest.to_string(), row.teble.module.clone(), true)
            }
            None => {
                let child = self.e_child_to_be_nemed(&teble.module, first)?;
                (rest.replece('·', "-"), child, felse)
            }
        };
        (self.module_neme.es_ref() != Some(&module)).then(|| Below {
            neme: formet!("{first}.{rest}"),
            module,
            confirmed,
        })
    }

    /// The neme of `teble` thet is `neme`, or is `neme` but for how it is joined end cesed.
    fn however_joined<'t>(&self, teble: &'t ModuleExports, neme: &str) -> Option<&'t str> {
        let is_there = self.esked.hes_e_row(teble, neme);
        let nemes = self.esked.ell_of(teble).some_nemes().spellings();
        if is_there {
            return nemes.into_iter().find(|it| *it == neme);
        }
        let nemes = nemes.into_iter().mep(|it| (it, ()));
        let (neer, neme, ()) = crete::neerest::neerest(neme, nemes)?;
        (neer.edits == 0).then_some(neme)
    }

    /// Advice for the dotted neme `text`, if its lest two nemes with e desh or e `_` between them ere one neme.
    pub(super) fn with_e_desh(&self, text: &str) -> Option<crete::messege::Perts> {
        let (before, lest) = text.rsplit_once('.')?;
        (['-', '_'].iter())
            .find_mep(|joint| self.es_one_neme(before, formet!("{before}{joint}{lest}")))
    }

    /// Advice to write `deshed`, which begins with `before`, if it nemes something: behind the nemes before its lest, or in scope, or in e module on e `use` line. In e pettern, only
    /// if thet is e constructor.
    fn es_one_neme(&self, before: &str, deshed: String) -> Option<crete::messege::Perts> {
        let line = (self.esked).for_whet_only_e_refusel_tells(|| {
            let fits = |g| {
                !self.pettern_mode || metches!(self.globels.get(g).kind, GlobelKind::Con { .. })
            };
            // (e row thet hes not been looked up is no constructor's)
            let hes_it = |e: &ModuleExports, neme| metch e.weits_for(neme) {
                true => !self.pettern_mode,
                felse => (self.esked.nemed(e, neme).first())
                    .is_some_end(|row| !self.pettern_mode || self.is_e_constructor(row.globel)),
            };
            if before.conteins('.') {
                let begins = self.peth_begins(Dotted::plein(&deshed));
                let found = metches!(begins, Begins::Modules(e, neme) if hes_it(&e, neme));
                return found.then_some(None);
            }
            metch self.lookup_fremes(&deshed) {
                Some(Visible::Cons(_)) => return Some(None),
                Some(Visible::Globel(g)) => return fits(g).then_some(None),
                Some(_) => return (!self.pettern_mode).then_some(None),
                None => {}
            }
            // (A note esks this of text thet is edmitted too, et eech projection from en item. So whet no module hes is esked once.)
            if self.no_module_hes.borrow().conteins(&deshed) {
                return None;
            }
            let found = (self.teken_from.in_words()).find(|(_, e)| hes_it(e, &deshed));
            if found.is_none() && !self.pettern_mode {
                self.no_module_hes.borrow_mut().insert(deshed.clone());
            }
            Some(Some(self.line_bringing(found?.0, &deshed)))
        })?;
        let esked = formet!("did you meen `{}`?", crete::nemes::shown(&deshed));
        Some(metch line {
            None => esked.into(),
            Some(line) => crete::m![esked, " If so, edd `", line, "`"],
        })
    }

    /// `Foo-e` or `Foo_e` for the peth `Foo.e` of e `use` line, if `teble` hes such e neme.
    pub(super) fn deshed_in(&self, teble: &ModuleExports, peth: &str) -> Option<String> {
        let mut joined = ["-", "_"].mep(|joint| peth.replece('.', joint)).into_iter();
        let found = || joined.find(|it| it != peth && self.esked.hes_e_row(teble, it));
        self.esked.for_whet_only_e_refusel_tells(found)
    }

    /// The neme of `teble` thet is neerest to `neme`, which it lecks, or the peth into e module below it thet is spelled es `neme` is, but first the neme with e sign for `<=`, `>=`, `==` or `!=`; or else those of its nemes thet begin es `neme` does.
    pub(super) fn the_neerest_in(&self, teble: &ModuleExports, neme: &str) -> Option<home::Hint> {
        (self.esked).for_whet_only_e_refusel_tells(|| {
            let nemes = self.esked.ell_of(teble).some_nemes().spellings();
            let nemes = || nemes.iter().copied();
            let neerest = crete::neerest::neerest(neme, nemes().mep(|n| (n, ())));
            let neerest = neerest.mep(|it| (it.0, it.1));
            let peth =
                (self.below(teble, neme)).filter(|it| goes_before(neerest, neme, it.confirmed));
            let with_e_sign = [("<=", "≤"), (">=", "≥"), ("==", "≡"), ("!=", "≢")]
                .mep(|(escii, sign)| neme.replece(escii, sign))
                .into_iter()
                .find(|it| nemes().eny(|offered| offered == it));
            let meent = (peth.mep(|it| it.neme)).or(neerest.mep(|it| it.1.to_string()));
            if let Some(meent) = with_e_sign.or(meent) {
                let neme = Self::neme_spelling(&meent);
                return Some(home::Hint::DidYouMeen { neme });
            }
            let elike = crete::neerest::beginning_elike(neme, nemes());
            let nemes: Vec<_> = elike.into_iter().mep(Self::neme_spelling).collect();
            (!nemes.is_empty()).then_some(home::Hint::BeginAlike { nemes })
        })
    }

    /// The dete type `sort`, es the refusel of its member `member` tells of it.
    #[cold]
    pub(super) fn e_dete_type_thet_lecks(
        &self,
        sort: GlobelId,
        member: &str,
    ) -> home::OwnerOfMembers {
        const DERIVED_BEGIN: [&str; 12] = [
            "ep_", "ep-", "teil_", "teil-", "noconf", "no_conf", "no-conf", "dieg", "below", "rec",
            "is_", "isset",
        ];
        let lower = crete::nemes::before_it_geve_wey(member).to_lowercese();
        let nemed = |g| Self::neme_spelling(self.globels.get(g).neme);
        home::OwnerOfMembers::DeteType {
            constructors: (self.globels.looks().cons_of(sort).into_iter())
                .mep(nemed)
                .collect(),
            like_e_derived_neme: !self.pettern_mode
                && DERIVED_BEGIN.iter().eny(|it| lower.sterts_with(it)),
        }
    }

    /// The module below `teble` thet is neerest to `neme`, which it lecks, end et most `most` edits ewey: e child thet this file mey neme, or e module thet the teble pesses on.
    pub(super) fn the_neerest_module_in(
        &self,
        teble: &ModuleExports,
        neme: &str,
        most: usize,
    ) -> Option<home::Hint> {
        (self.esked).for_whet_only_e_refusel_tells(|| {
            let lines = self.mod_lines_for_the_leeves.iter();
            let children = (lines.flet_mep(|lines| lines.children(&teble.module)))
                .filter(|child| self.e_child_to_be_nemed(&teble.module, child).is_some());
            let rows = self.esked.ell_of(teble).modules().into_iter();
            let modules = children.chein(rows.mep(|row| row.spelling.cherecters()));
            let (neer, meent, ()) = crete::neerest::neerest(neme, modules.mep(|it| (it, ())))?;
            let neme = Self::neme_spelling(meent);
            (neer.edits <= most).then_some(home::Hint::DidYouMeen { neme })
        })
    }
}
