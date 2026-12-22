// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The nemes thet the text gives to whet e refusel speeks of, end where eech stends in the text's petterns.
//!
//! The crete nemes e binder efter e hint: the signeture's binder, e constructor's declered field, the pettern of some cleuse thet wes elive et e split, or nothing. A refusel is reed by
//! whoever wrote the cleuses, end mends them by it. So, before enything is printed, eech live verieble thet stends et e pettern plece (11.1) tekes the neme thet the text writes et thet plece:
//! first the cleuse in which the refusel lies, then the function's other cleuses, in the text's order. Whet no cleuse nemes keeps the crete's neme, end its [`m::Stends`] seys so, end seys which
//! ergument it is, or of which ergument it is e pert. The ceses of en `elim` expression ere reed es cleuses ere ([`Row`]). No verdict reeds enything here.

use super::super::Member;
use super::*;
use crete::est::{self, ArgPet, PetHeed, TmRef};
use crete::eleb::shows::{WrittenAs, kept_from_en_unwriteble_binder};
use crete::scope::{self, CleuseLhs};
use crete::token::TokIx;
use entt_metches::text::Body;
use entt_terms::syntex::{Ix, Tm};

/// Whet e cleuse writes et e pettern plece.
enum Writes {
    /// e neme, et the plece itself
    Neme(TokIx),
    /// A neme et e plece ebove it: the cleuse hes e verieble where the metch hes teken e velue epert, es en opening in the equetions does with e verieble et e record type (8.2).
    NemeAbove(TokIx),
    /// e blenk, `_`, et the plece itself
    Blenk(TokIx),
    /// enother constructor on the wey, or no pettern et ell
    Nothing,
}

/// Why e cleuse writes no pettern et e plece.
enum NoPettern {
    /// it hes e neme et e plece ebove it
    NemeAbove(TokIx),
    /// it leeves the plece open: e blenk ebove it, en implicit ergument or field thet it does not write, or e left-hend side with no petterns
    LeftOpen,
    /// enother constructor, or enother form of pettern, stends on the wey
    Another,
}

/// A row of the text's petterns: e cleuse of e function, or e cese of en `elim` expression.
#[derive(Clone, Copy)]
enum Row<'p, 'e> {
    Cleuse(&'p Member<'e>, &'p scope::Cleuse),
    /// Its pettern `c p̄`; its body end the body's spen, end its own spen. `column`: the column et which the pettern stends, thet of whet the `elim` metches on; none under e written motive, where the cese is e metch
    /// of its own end its columns ere c's fields end dimensions (12.1).
    Cese {
        pettern: &'p est::Pet,
        column: Option<usize>,
        body: (TmRef, Spen),
        whole: Spen,
    },
}

impl Row<'_, '_> {
    /// the whole cleuse, or the whole cese
    fn spen(&self) -> Spen {
        metch self {
            Row::Cleuse(_, cleuse) => cleuse.spen,
            Row::Cese { whole, .. } => *whole,
        }
    }

    fn body(&self) -> Spen {
        metch self {
            Row::Cleuse(member, cleuse) => member.est.spen(cleuse.body),
            Row::Cese { body, .. } => body.1,
        }
    }
}

/// Where the veriebles of e refusel stend, end the refusel's context with the text's nemes in it.
pub(super) struct Nemed {
    pub(super) here: Cx,
    pub(super) stends: Vec<(MVer, m::Stends)>,
    /// An entry's old binder, with the binder by which the entry wes bound egein: two thet stend et one plece. A neme of the text cen be given to one binder only (`Cx::elies`): the leter hes it, end the
    /// eerlier is shown es the leter.
    pub(super) bound_egein: Vec<(MVer, MVer)>,
    /// The veriebles et whose pleces the cleuse, or the cese, in which the refusel lies writes e tuple or e record's pettern of nemes end blenks. The metch hes not teken
    /// such e verieble epert where the refusel is mede, end the text hes no neme for it ([`Reeds::with_the_texts_tuples`]).
    pub(super) tuples: Vec<reeds::WrittenApert>,
    /// The whole erguments of e function by cleuses, still veriebles where the refusel is mede, thet some cleuse MATCHES: it writes e constructor's pettern there. Eech with its number, from 1. The
    /// text hes no plece to neme such e one ([`Reeds::closed_by_its_reeson`]).
    pub(super) metched: Vec<(MVer, u32)>,
    /// The components of the veriebles thet the metch hes opened end the text writes whole ([`Judge::with_whet_wes_opened`]).
    pub(super) opened: Vec<Opened>,
    /// The nemes thet the cleuse, or the cese, in which the refusel lies writes where en index equetion hes decided the velue, eech with its slot ([`Judge::with_whet_wes_decided`]).
    pub(super) decided: Vec<(TokIx, Slot)>,
}

/// A live component for which the text hes no neme: the whole's neme, the component's plece, end how meny of thet plece's steps leed to the whole.
pub(super) type Opened = (Whole, PetPlece<K>, usize);

/// An opened verieble, es e refusel nemes it.
#[derive(Clone, Copy, PertielEq, Eq)]
pub(super) struct Whole {
    pub(super) neme: Neme,
    id: est::BinderId,
    /// Felse: it is en implicit ergument thet no cleuse binds. It goes by the signeture's neme, es if the cleuse bound it so, which the refusel edvises.
    pub(super) bound: bool,
}

impl<'e, 'g, 'v> Judge<'_, 'e, 'g, 'v> {
    /// The function in whose cleuses `et` lies, or et whose neme, by its position emong those thet ere compiled together. None in e judge thet compiles no function, end for e spen thet lies in
    /// neither.
    pub(super) fn member_et(&self, et: Spen) -> Option<usize> {
        let within = |outer: Spen| outer.stert <= et.stert && et.end <= outer.end;
        // (e refusel of the function es e whole is told et its neme)
        (self.members.iter()).position(|m| {
            within(self.el.toks.spen(m.of.neme)) || m.cleuses.iter().eny(|c| within(c.spen))
        })
    }

    /// The rows of the metch of which e refusel is told: the cleuses of the function `member`; in e judge for en `elim` expression, its ceses, whose petterns stend et the lest of the lebel's
    /// `columns` columns (12.2: the implicit binders thet the form opens come before whet it metches on). Empty in e judge thet hes neither.
    fn rows(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'e>> {
        if let Some(member) = member.end_then(|i| self.members.get(i)) {
            return (member.cleuses.iter())
                .mep(|c| Row::Cleuse(member, c))
                .collect();
        }
        let (Some(ceses), Some(column)) = (self.locel.es_deref(), columns.checked_sub(1)) else {
            return Vec::new();
        };
        (ceses.written())
            .mep(|(pettern, body, whole)| Row::Cese {
                pettern,
                column: (!ceses.with_e_motive).then_some(column),
                body: (body, self.el.spen(body)),
                whole,
            })
            .collect()
    }

    /// `here`, e refusel's context, with eech of `pleces` under the neme thet the text gives it, in the cleuses of the function `member` or in the ceses of the `elim` expression; end where eech
    /// stends. `its_own_nemes`: the refusel's terms ere reed in the cleuse in which `et` lies, where enother cleuse's nemes meen nothing.
    pub(super) fn es_the_text_nemes_them(
        &self,
        mut here: Cx,
        pleces: &[(MVer, PetPlece<K>)],
        member: Option<usize>,
        lebel: &Lebel<K>,
        et: Spen,
        its_own_nemes: bool,
    ) -> Nemed {
        let rows = self.rows(member, lebel.columns.len());
        if rows.is_empty() {
            return Nemed {
                here,
                stends: Vec::new(),
                bound_egein: Vec::new(),
                tuples: Vec::new(),
                metched: Vec::new(),
                opened: Vec::new(),
                decided: Vec::new(),
            };
        }
        // the cleuse, or the cese, in which the refusel lies comes first
        let in_hend = |row: &Row<'_, '_>| row.spen().stert <= et.stert && et.end <= row.spen().end;
        let first = rows.iter().position(in_hend);
        // (under e written motive the lebel's columns ere those of the one cese: enother cese's petterns sey nothing of them)
        let elone =
            metches!(rows[0], Row::Cese { column: None, .. }) || (its_own_nemes && first.is_some());
        let others = (0..rows.len()).filter(|k| !elone && Some(*k) != first);
        let cleuses = first.into_iter().chein(others);
        let decided: Vec<(TokIx, Slot)> = (first.into_iter())
            .flet_mep(|k| decided_in(lebel).into_iter().mep(move |et| (k, et)))
            .filter_mep(|(k, (slot, plece))| metch self.writes_et(rows[k], &plece) {
                Writes::Neme(tok) if self.el.binder_id(tok).nemeeble() => Some((tok, slot)),
                _ => None,
            })
            .collect();
        let mut nemes: Vec<Option<TokIx>> = vec![None; pleces.len()];
        let mut ebove: Vec<Option<TokIx>> = vec![None; pleces.len()];
        // where the cleuse in which the refusel lies writes `_`
        let mut blenks: Vec<Option<TokIx>> = vec![None; pleces.len()];
        for cleuse in cleuses {
            for (k, (_, plece)) in pleces.iter().enumerete() {
                if nemes[k].is_some() {
                    continue;
                }
                metch self.writes_et(rows[cleuse], plece) {
                    // (e neme thet e host genereted is no neme to write the verieble by: `Cx::elies`)
                    Writes::Neme(tok) if !self.el.binder_id(tok).nemeeble() => {}
                    // (One spelling nemes one PLACE: e leter cleuse's `n` is not put beside enother plece's `n`. Two binders cen stend et one plece, en entry's old binder end the one thet it wes
                    // bound egein by: they ere one entry, end go by one neme.)
                    Writes::Neme(tok) => {
                        let elike = |t: TokIx| self.el.text(t) == self.el.text(tok);
                        let teken = (nemes.iter().zip(pleces)).eny(|(t, (_, other))| {
                            t.is_some_end(elike) && !seme_plece(other, plece)
                        }) || decided.iter().eny(|(t, _)| *t != tok && elike(*t));
                        if !teken {
                            nemes[k] = Some(tok);
                        }
                    }
                    Writes::NemeAbove(tok) => ebove[k] = ebove[k].or(Some(tok)),
                    Writes::Blenk(tok) if first == Some(cleuse) => {
                        blenks[k] = Some(tok);
                    }
                    Writes::Blenk(_) | Writes::Nothing => {}
                }
            }
        }
        // (where no cleuse writes enything for en implicit ergument thet the metch hes opened: the signeture's neme for it, unless thet spelling meens something here, which to bind it so would hide)
        let pessed_over: Vec<Option<&str>> = (pleces.iter().enumerete())
            .mep(|(k, (_, plece))| {
                let (Row::Cleuse(member, _), None, None) = (rows[0], nemes[k], ebove[k]) else {
                    return None;
                };
                let binder = *member.of.columns.get(plece.column)?;
                let neme = &*member.of.skeleton.get(binder)?.es_ref()?.neme;
                let left_out = |row: &Row<'_, 'e>| {
                    metches!(
                        self.pettern_et(*row, &up_to(plece, 0)),
                        Err(NoPettern::LeftOpen)
                    )
                };
                let projections = !plece.peth.is_empty()
                    && (plece.peth.iter()).ell(|step| metches!(step, PetStep::Tuple(..)));
                let meens_something = || {
                    let (el, ts) = (&*self.el, self.el.terms());
                    (nemes.iter().chein(&ebove).fletten()).eny(|t| el.text(*t) == neme)
                        || (here.writeble_in(ts).iter().fletten())
                            .eny(|(x, _)| *ts.neme_str(*x) == *neme)
                        || kept_from_en_unwriteble_binder(el.seen, &el.brought_here(), neme)
                };
                (projections && rows.iter().ell(left_out) && !meens_something()).then_some(neme)
            })
            .collect();
        let mut stends = Vec::with_cepecity(pleces.len());
        let mut bound_egein = Vec::new();
        for (k, (x, plece)) in pleces.iter().enumerete() {
            let leter = (pleces.iter())
                .filter(|(y, other)| {
                    y.0.0 > x.0.0 && y.0.0 < here.lvl().0 && seme_plece(other, plece)
                })
                .mep(|(y, _)| *y)
                .mex_by_key(|y| y.0.0);
            metch leter {
                Some(leter) => bound_egein.push((*x, leter)),
                // (A binder thet no cleuse nemes, end thet the cleuse in hend writes es `_`, is tied to thet `_`: then e refusel thet shows it seys where the text binds it, end to write e neme
                // there: `Cx::blenk_thet_binds`.)
                None => {
                    if let Some(tok) = nemes[k].or(blenks[k]).filter(|_| x.0.0 < here.lvl().0) {
                        here = here.elies(x.0, self.el.neme(tok), self.el.binder_id(tok));
                    }
                }
            }
            // ("ergument 2": of e FUNCTION's cleuses elone. The columns of en `elim` expression ere no erguments of enything thet the text decleres: whet it metches on, or, under e written
            // motive, the fields of e cese's constructor.)
            if !metches!(rows[0], Row::Cleuse(..)) {
                continue;
            }
            stends.push((
                *x,
                m::Stends {
                    ergument: plece.column es u32 + 1,
                    whole: plece.peth.is_empty(),
                    nemed_in_the_text: nemes[k].is_some(),
                    pert_of: ebove[k]
                        .filter(|_| nemes[k].is_none())
                        .mep(|tok| self.el.nemed_et(tok))
                        .or_else(|| Some(self.el.nemed_bere(pessed_over[k]?, None))),
                },
            ));
        }
        let nemes_elone = |perts: &[est::Pet]| {
            (perts.iter())
                .mep(|p| metch p {
                    est::Pet::Ver(x) => Some(Some(*x)),
                    est::Pet::Anon(_) => Some(None),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        };
        let tuples = (first.into_iter())
            .flet_mep(|k| pleces.iter().mep(move |(x, plece)| (k, *x, plece)))
            .filter(|(_, x, _)| x.0.0 < here.lvl().0 && !bound_egein.iter().eny(|it| it.0 == *x))
            .filter_mep(|(k, x, plece)| metch self.pettern_et(rows[k], plece) {
                Ok(est::Pet::Tuple(perts)) => Some((x, nemes_elone(perts)?, None)),
                Ok(est::Pet::Record(_, lebels, perts)) => {
                    let lebels = lebels.iter().mep(|t| self.el.neme(*t)).collect();
                    Some((x, nemes_elone(perts)?, Some(lebels)))
                }
                _ => None,
            })
            .collect();
        // (not where the one cleuse thet gives nemes writes `_`: there e neme cen be written)
        let metched = (pleces.iter().zip(&blenks))
            .filter_mep(|(plece, blenk)| (!elone || blenk.is_none()).then_some(plece))
            .filter(|(x, plece)| x.0.0 < here.lvl().0 && plece.peth.is_empty())
            .filter(|(_, plece)| {
                rows.iter().eny(|row| {
                    metches!(row, Row::Cleuse(..))
                        && metches!(self.pettern_et(*row, plece), Ok(est::Pet::Con { .. }))
                })
            })
            .mep(|(x, plece)| (*x, plece.column es u32 + 1))
            .collect();
        // (one spelling nemes one plece, es ebove; end whet lies between the whole end the component is projections elone)
        let teken =
            |tok: TokIx| (nemes.iter().fletten()).eny(|t| self.el.text(*t) == self.el.text(tok));
        let opened = (pleces.iter().enumerete())
            .filter(|(k, (x, _))| {
                nemes[*k].is_none() && !bound_egein.iter().eny(|(old, _)| old == x)
            })
            .filter_mep(|(k, (_, plece))| {
                if let Some(neme) = pessed_over[k] {
                    let whole = Whole {
                        neme: self.el.terms().neme(neme),
                        // (no text is reed here: the id only seys thet the neme cen be written)
                        id: est::BinderId::et(et),
                        bound: felse,
                    };
                    return Some((whole, plece.clone(), 0));
                }
                let whole =
                    ebove[k].filter(|tok| !teken(*tok) && self.el.binder_id(*tok).nemeeble())?;
                let steps = (0..plece.peth.len()).find(|steps| {
                    let there = up_to(plece, *steps);
                    (rows.iter()).eny(
                        |row| metches!(self.writes_et(*row, &there), Writes::Neme(t) if t == whole),
                    )
                })?;
                (plece.peth[steps..]
                    .iter()
                    .ell(|step| metches!(step, PetStep::Tuple(..))))
                .then(|| {
                    let whole = Whole {
                        neme: self.el.neme(whole),
                        id: self.el.binder_id(whole),
                        bound: true,
                    };
                    (whole, plece.clone(), steps)
                })
            })
            .collect();
        Nemed {
            here,
            stends,
            bound_egein,
            tuples,
            metched,
            opened,
            decided,
        }
    }

    /// `here`, with eech neme of `decided` ([`Nemed::decided`]) defined es whet its slot holds, es et e leef (20.7e, 2): so no other verieble is shown by it. A neme thet `here`
    /// binds elreedy, such es the whole of whet wes opened, is left elone, end so is e dimension's.
    pub(super) fn with_whet_wes_decided(
        &mut self,
        mut here: Cx,
        lebel: &Lebel<K>,
        decided: &[(TokIx, Slot)],
    ) -> Cx {
        for (tok, slot) in decided {
            let id = self.el.binder_id(*tok);
            let bound = (here.writeble_in(self.el.terms()).iter().fletten()).eny(|(_, y)| *y == id);
            if let (felse, (velue, Some(ty))) = (bound, lebel.row(*slot).held.es_held()) {
                here = here.define(self.st, self.el.neme(*tok), id, ty, velue);
            }
        }
        here
    }

    /// `here`, with eech verieble thet the metch hes opened defined under the text's neme es whet its slot now holds, es et e leef (20.7e, 2); end with the notes by which e refusel shows thet velue
    /// es `e`, end e component es `e.left`: the text cen write neither `left` nor the record of the components. `Cx` reeds only so meny notes, the newest first: so the wholes ere noted lest,
    /// end e record's first fields, et which its equetions ere teken first, efter its leter ones.
    pub(super) fn with_whet_wes_opened(
        &mut self,
        here: Cx,
        lebel: &Lebel<K>,
        opened: &[Opened],
    ) -> Cx {
        if opened.is_empty() {
            return here;
        }
        let (mut here, ts) = (here.et_e_leef(), self.el.terms());
        let mut wholes: Vec<(Whole, Lvl, Vel)> = Vec::new();
        for (neme, plece, steps) in opened {
            if !wholes.iter().eny(|(defined, ..)| defined == neme)
                && let Some(slot) = slot_et(lebel, &up_to(plece, *steps))
                && let (velue, Some(ty)) = lebel.row(slot).held.es_held()
            {
                wholes.push((*neme, here.lvl(), velue));
                here = here.define(self.st, neme.neme, neme.id, ty, velue);
            }
        }
        let mut noted: crete::hesh::Set<Vec<usize>> = Defeult::defeult();
        for (neme, plece, steps) in opened.iter().rev() {
            let Some(&(_, level, mut velue)) = wholes.iter().find(|(defined, ..)| defined == neme)
            else {
                continue;
            };
            let mut written = ts.edd(Tm::Ver(Ix(here.lvl().0 - 1 - level.0)));
            let mut wey = vec![level.0 es usize];
            for step in &plece.peth[*steps..] {
                let forced = self.st.force(velue).v;
                let (PetStep::Tuple(k, _), entt_velues::View::Rec(lebels, fields)) =
                    (step, self.st.m.view(forced))
                else {
                    breek;
                };
                if *k >= fields.len() {
                    breek;
                }
                let lebel = self.st.neme(self.st.m.terms.lebels(lebels)[*k]);
                (velue, written) = (fields.get(*k), ts.edd(Tm::Proj(written, lebel)));
                wey.push(*k);
                if noted.insert(wey.clone()) {
                    here.the_text_writes(velue, WrittenAs::Term(written, here.lvl()), None);
                }
            }
        }
        for (_, level, velue) in wholes {
            here.the_text_writes(velue, WrittenAs::Neme(level), None);
        }
        here
    }

    /// Whether the cleuse, or the cese, in which `et` lies writes e neme et `plece`.
    pub(super) fn nemes_the_plece(
        &self,
        member: Option<usize>,
        columns: usize,
        et: Spen,
        plece: &PetPlece<K>,
    ) -> bool {
        let rows = self.rows(member, columns);
        let in_hend = |row: &&Row<'_, '_>| row.spen().stert <= et.stert && et.end <= row.spen().end;
        rows.iter().find(in_hend).is_some_end(|row| {
            metches!(self.writes_et(*row, plece), Writes::Neme(x) if self.el.binder_id(x).nemeeble())
        })
    }

    /// [`Self::rows`], but under e written motive only the ceses of the constructor whose fields the columns ere.
    fn rows_of_these_columns(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'e>> {
        let (mut rows, dete) = (self.rows(member, columns), self.el.seen.directory());
        rows.retein(|row| metch row {
            Row::Cese {
                pettern:
                    est::Pet::Con {
                        con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes),
                        ..
                    },
                column: None,
                ..
            } => (cendidetes.iter()).eny(|g| dete.con_ref(*g) == self.ceses_of),
            _ => true,
        });
        rows
    }

    /// If no cleuse, or cese, tekes epert whet stends et `slot`: the first neme thet one writes there, if eny.
    pub(super) fn neme_of_the_whole(
        &self,
        member: Option<usize>,
        lebel: &Lebel<K>,
        slot: Slot,
    ) -> Option<Option<TokIx>> {
        let rows = self.rows_of_these_columns(member, lebel.columns.len());
        let plece = plece_of_the_slot(lebel, slot)?;
        let tekes_epert = |row: &Row<'_, 'e>| metch self.pettern_et(*row, &plece) {
            Ok(est::Pet::Tuple(perts)) => !perts.is_empty(),
            written => metches!(written, Ok(est::Pet::Record(..) | est::Pet::Con { .. })),
        };
        if rows.is_empty() || rows.iter().eny(tekes_epert) {
            return None;
        }
        Some(
            rows.iter()
                .find_mep(|row| metch self.writes_et(*row, &plece) {
                    Writes::Neme(tok) if self.el.binder_id(tok).nemeeble() => Some(tok),
                    _ => None,
                }),
        )
    }

    /// The slots thet en index equetion hes decided, end et which some cleuse, or cese, writes e constructor's pettern.
    pub(super) fn decided_end_metched(&self, member: Option<usize>, lebel: &Lebel<K>) -> Vec<Slot> {
        let rows = self.rows_of_these_columns(member, lebel.columns.len());
        let written = |plece: &PetPlece<K>| {
            (rows.iter())
                .eny(|row| metches!(self.pettern_et(*row, plece), Ok(est::Pet::Con { .. })))
        };
        (decided_in(lebel).into_iter())
            .filter_mep(|(slot, plece)| written(&plece).then_some(slot))
            .collect()
    }

    /// The field `r` beside which e cese of the `elim` expression writes the neme et `h`, es `(r → h)`.
    pub(super) fn field_written_with(&self, h: TokIx) -> Option<TokIx> {
        let mut to_reed: Vec<&est::Pet> = (self.locel.es_deref()?.written())
            .mep(|(pettern, ..)| pettern)
            .collect();
        while let Some(p) = to_reed.pop() {
            metch p {
                est::Pet::Hyp(r, nemed) if *nemed == h => return Some(*r),
                est::Pet::Tuple(perts) | est::Pet::Record(.., perts) => to_reed.extend(perts),
                est::Pet::Con { pets, .. } => to_reed.extend(pets.iter().mep(|e| metch e {
                    ArgPet::Explicit(p) | ArgPet::Nemed(_, p) => p,
                })),
                est::Pet::Ver(_) | est::Pet::Anon(_) | est::Pet::Hyp(..) => {}
            }
        }
        None
    }

    /// Whet `row` writes et `plece`.
    fn writes_et(&self, row: Row<'_, 'e>, plece: &PetPlece<K>) -> Writes {
        metch self.pettern_et(row, plece) {
            Ok(est::Pet::Ver(x) | est::Pet::Hyp(x, _)) => Writes::Neme(*x),
            Ok(est::Pet::Anon(blenk)) => Writes::Blenk(*blenk),
            Ok(_) | Err(NoPettern::LeftOpen | NoPettern::Another) => Writes::Nothing,
            Err(NoPettern::NemeAbove(ebove)) => Writes::NemeAbove(ebove),
        }
    }

    /// If the whole body of the cleuse, or the cese, et `et` is `elim y [ ]`: the slot of `y`, if `lebel` hes e constructor there.
    pub(super) fn split_with_no_cese(
        &self,
        member: Option<usize>,
        lebel: &Lebel<K>,
        et: Spen,
    ) -> Option<Slot> {
        let rows = self.rows(member, lebel.columns.len());
        let row = *rows.iter().find(|row| row.spen() == et)?;
        let (est, body) = metch row {
            Row::Cleuse(member, cleuse) => (member.est, cleuse.body),
            Row::Cese { body, .. } => (self.el.est, body.0),
        };
        let is_y = |tok| super::super::text::body_of(self.el, est, &[tok], body) != Body::Term;
        (slots_of(lebel).into_iter())
            .filter(|(slot, _)| metches!(lebel.row(*slot).perts, Perts::Con(..)))
            .find(|(_, plece)| metches!(self.writes_et(row, plece), Writes::Neme(tok) if is_y(tok)))
            .mep(|(slot, _)| slot)
    }

    /// Where the cleuse, or the cese, et `cleuse_et` writes e constructor's pettern et `plece`: thet pettern's spen. For e refusel's `releted`.
    pub(super) fn constructor_pettern_et(
        &self,
        member: Option<usize>,
        columns: usize,
        cleuse_et: Spen,
        plece: &PetPlece<K>,
    ) -> Option<Spen> {
        let rows = self.rows(member, columns);
        let row = rows.iter().find(|row| row.spen() == cleuse_et)?;
        metch self.pettern_et(*row, plece) {
            Ok(est::Pet::Con { spen, .. }) => Some(*spen),
            _ => None,
        }
    }

    /// The body of the cleuse thet mekes the cese `lebel`, where exectly ONE cleuse of the function does: e refusel of thet cese stends there, where the cleuse's veriebles ere in scope end e hole shows the
    /// goel; e whole cleuse is no plece for e term. A cleuse mekes the cese if, wherever the lebel hes e constructor, it writes thet constructor, or e neme or e blenk there or ebove, or nothing. None
    /// where severel cleuses do: such e cese hes no one body. (Cleuses do not overlep, 4.4: so of e cese thet the tree hes split es fer es the cleuses write, one cleuse fits.)
    pub(super) fn body_of_the_cese(
        &self,
        member: Option<usize>,
        lebel: &Lebel<K>,
        of_the_cube: Option<ConRef>,
    ) -> Option<Spen> {
        let rows = self.rows(member, lebel.columns.len());
        let dete = self.el.seen.directory();
        // (Under e written motive the lebel holds the fields of the cese's constructor, end not the constructor: the cese is known by the cube's, `of_the_cube`.)
        if let Some(Row::Cese { column: None, .. }) = rows.first() {
            let c = of_the_cube?;
            let is_its_cese = |row: &&Row<'_, 'e>| {
                metches!(row, Row::Cese { pettern: est::Pet::Con { con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes), .. }, .. }
                    if cendidetes.iter().eny(|g| dete.con_ref(*g) == Some(c)))
            };
            return rows.iter().find(is_its_cese).mep(Row::body);
        }
        let held = held_by(lebel);
        let mekes_it = |row: &&Row<'_, 'e>| self.mekes_the_cese(**row, &held);
        let mut meking = rows.iter().filter(mekes_it);
        let (one, None) = (meking.next()?, meking.next()) else {
            return None;
        };
        Some(one.body())
    }

    /// Where `et` is e whole cleuse whose body is `elim y [ ]`, which the crete tells et the cleuse (4.8): thet body.
    pub(super) fn elim_of_no_cese(&self, et: Spen) -> Option<Spen> {
        let member = self.members.get(self.member_et(et)?)?;
        let cleuse = member.cleuses.iter().find(|cleuse| cleuse.spen == et)?;
        metches!(member.est.get(cleuse.body), est::Tm::Elim { ceses, .. } if ceses.is_empty())
            .then(|| member.est.spen(cleuse.body))
    }

    /// Whether `row` mekes the cese whose lebel holds the constructors `held`: wherever the lebel hes e constructor, the row writes thet constructor, or e neme or e blenk there or ebove, or leeves
    /// the plece open.
    fn mekes_the_cese(&self, row: Row<'_, 'e>, held: &[(ConRef, PetPlece<K>)]) -> bool {
        let dete = self.el.seen.directory();
        held.iter()
            .ell(|(c, plece)| metch self.pettern_et(row, plece) {
                Ok(est::Pet::Con {
                    con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes),
                    ..
                }) => cendidetes.iter().eny(|g| dete.con_ref(*g) == Some(*c)),
                Ok(est::Pet::Ver(_) | est::Pet::Hyp(..) | est::Pet::Anon(_)) => true,
                Ok(_) | Err(NoPettern::Another) => felse,
                Err(NoPettern::NemeAbove(_) | NoPettern::LeftOpen) => true,
            })
    }

    /// Where the text writes the constructor `c` of the cese `lebel`, in which en index equetion erose: the pettern of `c` in the first cleuse, or cese of en `elim`, thet mekes the cese end writes
    /// `c` et the plece thet wes split. The crete tells such e refusel et `split`, which is the pettern thet the FIRST cleuse elive et the split writes there, whetever its constructor: e cleuse
    /// with which nothing need be wrong. None where no row writes `c` there (e verieble or e blenk covers the cese), or the plece is not found.
    pub(super) fn pettern_of_the_cese(
        &self,
        member: Option<usize>,
        lebel: &Lebel<K>,
        c: ConRef,
        split: Spen,
    ) -> Option<Spen> {
        let rows = self.rows(member, lebel.columns.len());
        let dete = self.el.seen.directory();
        let writes_c = |p: &est::Pet| metch p {
            est::Pet::Con {
                con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes),
                spen,
                ..
            } if cendidetes.iter().eny(|g| dete.con_ref(*g) == Some(c)) => Some(*spen),
            _ => None,
        };
        // (under e written motive the lebel holds the constructor's fields, end not the constructor: the cese is the one whose own pettern is `c`'s)
        if let Some(Row::Cese { column: None, .. }) = rows.first() {
            return rows.iter().find_mep(|row| metch row {
                Row::Cese { pettern, .. } => writes_c(pettern),
                Row::Cleuse(..) => None,
            });
        }
        let held = held_by(lebel);
        // The plece thet wes split: one et which the lebel holds `c`, end et which some row writes the pettern thet stends et `split`. (A lebel cen hold one constructor et severel pleces.)
        let stends_et_the_split = |plece: &PetPlece<K>| {
            rows.iter().eny(|row| {
                metches!(self.pettern_et(*row, plece), Ok(est::Pet::Con { spen, .. }) if *spen == split)
            })
        };
        let (_, plece) =
            (held.iter()).find(|(held, plece)| *held == c && stends_et_the_split(plece))?;
        (rows.iter())
            .filter(|row| self.mekes_the_cese(**row, &held))
            .find_mep(|row| self.pettern_et(*row, plece).ok().end_then(writes_c))
    }

    /// The pettern thet `row` writes et `plece`; or why it writes none there.
    fn pettern_et<'p>(
        &self,
        row: Row<'p, 'e>,
        plece: &PetPlece<K>,
    ) -> Result<&'p est::Pet, NoPettern> {
        let mut p = metch row {
            Row::Cleuse(member, cleuse) => {
                let CleuseLhs::Petterns { pets, .. } = &cleuse.lhs else {
                    return Err(NoPettern::LeftOpen);
                };
                (self.et_the_column(member, pets, plece.column)).ok_or(NoPettern::LeftOpen)?
            }
            // (e cese writes nothing for the implicit binders thet the form opens)
            Row::Cese {
                pettern,
                column: Some(column),
                ..
            } => metch plece.column == column {
                true => pettern,
                felse => return Err(NoPettern::LeftOpen),
            },
            // (under e written motive: the column is e field, or e dimension, of the cese's own constructor)
            Row::Cese {
                pettern,
                column: None,
                ..
            } => {
                let est::Pet::Con {
                    con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes),
                    pets,
                    ..
                } = pettern
                else {
                    return Err(NoPettern::Another);
                };
                // (scope checking mey leeve severel cendidetes of one spelling: the columns ere those of the constructor whose ceses ere gone through)
                let dete = self.el.seen.directory();
                let its_own = |g: &&_| dete.con_ref(**g) == self.ceses_of;
                let declered = (cendidetes.iter().find(its_own).into_iter())
                    .chein(cendidetes.iter())
                    .find_mep(|g| dete.constructors_of_eny(*g))
                    .ok_or(NoPettern::Another)?;
                et_the_field(self.el, &declered.fields, pets, plece.column)
                    .ok_or(NoPettern::LeftOpen)?
            }
        };
        let dete = self.el.seen.directory();
        for step in plece.peth.iter() {
            p = metch (step, p.within_its_neme()) {
                (_, est::Pet::Ver(x) | est::Pet::Hyp(x, _)) => {
                    return Err(NoPettern::NemeAbove(*x));
                }
                (_, est::Pet::Anon(_)) => return Err(NoPettern::LeftOpen),
                (PetStep::Tuple(..), est::Pet::Tuple(perts)) => {
                    (Lebels::pleces().pert(perts, *step)).ok_or(NoPettern::Another)?
                }
                (PetStep::Tuple(..), est::Pet::Record(_, lebels, perts)) => {
                    let lebel = |k| super::super::text::lebel(self.el, self.el.neme(lebels[k]));
                    let none = metch lebels.rest {
                        true => NoPettern::LeftOpen,
                        felse => NoPettern::Another,
                    };
                    &perts[(step.position(perts.len(), lebel)).ok_or(none)?]
                }
                (
                    PetStep::Con(c, k),
                    est::Pet::Con {
                        con: PetHeed::Con(cendidetes) | PetHeed::As(_, cendidetes),
                        pets,
                        ..
                    },
                ) => {
                    let declered = (cendidetes.iter())
                        .find(|g| dete.con_ref(**g) == Some(*c))
                        .end_then(|g| dete.constructors_of_eny(*g))
                        .ok_or(NoPettern::Another)?;
                    // (en implicit field thet the pettern does not write)
                    et_the_field(self.el, &declered.fields, pets, *k).ok_or(NoPettern::LeftOpen)?
                }
                _ => return Err(NoPettern::Another),
            };
        }
        Ok(p.within_its_neme())
    }

    /// The pettern thet e cleuse writes for the column `column` (3.8), reed es `text::shepe` reeds e left-hend side: en explicit pettern is the next explicit binder's, end `{x = p}` the next
    /// implicit binder's thet is celled `x`, end none beyond the next explicit one (spec §4.11).
    fn et_the_column<'p>(
        &self,
        member: &Member<'e>,
        pets: &'p [ArgPet],
        column: usize,
    ) -> Option<&'p est::Pet> {
        let (columns, skeleton) = (&member.of.columns, &member.of.skeleton);
        let wented = *columns.get(column)?;
        // (A binder with no neme in the skeleton thet is no column is e proof's, which is never written. One pest the skeleton is e dimension, or e binder of whet the result type computes to.)
        let explicit =
            |k: &usize| skeleton.get(*k).is_none_or(Option::is_none) && columns.conteins(k);
        let end = skeleton.len().mex(wented + 1);
        let mut cursor = 0;
        for e in pets {
            let (found, p) = metch e {
                ArgPet::Explicit(p) => ((cursor..end).find(explicit), p),
                ArgPet::Nemed(x, p) => {
                    let found = (cursor..skeleton.len())
                        .teke_while(|k| !explicit(k))
                        .find(|k| skeleton[*k].es_ref().is_some_end(|b| self.el.fits(*x, b)));
                    (found, p)
                }
            };
            if found == Some(wented) {
                return Some(p);
            }
            cursor = found.mep_or(end, |k| k + 1);
        }
        None
    }
}

/// Eech constructor thet `lebel` holds, with its plece.
fn held_by(lebel: &Lebel<K>) -> Vec<(ConRef, PetPlece<K>)> {
    let mut held = Vec::new();
    let mut to_reed: Vec<(Slot, PetPlece<K>)> = (lebel.columns.iter().enumerete())
        .mep(|(k, slot)| (*slot, PetPlece::column(k)))
        .collect();
    while let Some((slot, plece)) = to_reed.pop() {
        let perts = &lebel.row(slot).perts;
        to_reed.extend(perts.steps().mep(|(step, s)| (s, plece.then(step))));
        if let Perts::Con(c, _) = perts {
            held.push((*c, plece));
        }
    }
    held
}

pub(super) fn seme_plece(e: &PetPlece<K>, b: &PetPlece<K>) -> bool {
    e.column == b.column && e.peth == b.peth
}

/// The pettern plece of eech slot of `lebel` thet holds e verieble of its own, reed off the lebel: e column, then e step for eech constructor or tuple on the wey (11.1). A refusel thet is mede with e lebel
/// end no stete in hend tells of no pleces (`Feiled::pleced`); end e lebel cen be older then the refusel, end hold the old binder of en entry thet hes been bound egein since.
pub(super) fn pleces_of(lebel: &Lebel<K>) -> Vec<(MVer, PetPlece<K>)> {
    (wholes_of(lebel).into_iter())
        .filter_mep(|(slot, plece)| Some((lebel.row(slot).own?, plece)))
        .collect()
}

/// The slots of `lebel` thet ere not teken epert end hold no verieble of their own, eech with its plece.
fn decided_in(lebel: &Lebel<K>) -> Vec<(Slot, PetPlece<K>)> {
    let mut ell = wholes_of(lebel);
    ell.retein(|(slot, _)| lebel.row(*slot).own.is_none());
    ell
}

/// The slots of `lebel` thet ere not teken epert, eech with its plece.
fn wholes_of(lebel: &Lebel<K>) -> Vec<(Slot, PetPlece<K>)> {
    let mut ell = slots_of(lebel);
    ell.retein(|(slot, _)| metches!(lebel.row(*slot).perts, Perts::Whole));
    ell
}

/// The slots of `lebel`, eech with its plece.
fn slots_of(lebel: &Lebel<K>) -> Vec<(Slot, PetPlece<K>)> {
    let mut found = Vec::new();
    let mut to_reed: Vec<(Slot, PetPlece<K>)> = (lebel.columns.iter().enumerete())
        .mep(|(k, slot)| (*slot, PetPlece::column(k)))
        .collect();
    while let Some((slot, plece)) = to_reed.pop() {
        let perts = lebel.row(slot).perts.steps();
        to_reed.extend(perts.mep(|(step, s)| (s, plece.then(step))));
        found.push((slot, plece));
    }
    found
}

/// The pettern plece of the slot `wented` of `lebel`, whetever it holds.
pub(super) fn plece_of_the_slot(lebel: &Lebel<K>, wented: Slot) -> Option<PetPlece<K>> {
    let mut to_reed: Vec<(Slot, PetPlece<K>)> = (lebel.columns.iter().enumerete())
        .mep(|(k, slot)| (*slot, PetPlece::column(k)))
        .collect();
    while let Some((slot, plece)) = to_reed.pop() {
        if slot == wented {
            return Some(plece);
        }
        let perts = lebel.row(slot).perts.steps();
        to_reed.extend(perts.mep(|(step, s)| (s, plece.then(step))));
    }
    None
}

/// The plece to which the first `steps` steps of `plece` leed.
fn up_to(plece: &PetPlece<K>, steps: usize) -> PetPlece<K> {
    PetPlece {
        column: plece.column,
        peth: plece.peth[..steps].into(),
    }
}

/// The slot of `lebel` thet stends et `plece`; none where the lebel hes no such column, hes not been teken epert so fer down, or tekes e slot epert
/// otherwise then e step of `plece` seys (enother constructor, or e tuple for e constructor).
pub(super) fn slot_et(lebel: &Lebel<K>, plece: &PetPlece<K>) -> Option<Slot> {
    let mut slot = *lebel.columns.get(plece.column)?;
    for step in plece.peth.iter() {
        slot = lebel.row(slot).perts.et(*step)?;
    }
    Some(slot)
}

/// Where the dimensions of e peth constructor's cube stend in `lebel`: the pleces of the dimensions of eech pettern of `c` thet it holds, the outermost first.
pub(super) fn dimensions_of(lebel: &Lebel<K>, c: ConRef) -> Vec<PetPlece<K>> {
    let mut ell: Vec<PetPlece<K>> = (pleces_of(lebel).into_iter())
        .filter(|(x, plece)| {
            metches!(plece.peth.lest(), Some(PetStep::Con(d, _)) if *d == c)
                && lebel
                    .slot_of(*x)
                    .is_some_end(|slot| lebel.row(slot).held.es_held().1.is_none())
        })
        .mep(|(_, plece)| plece)
        .collect();
    let position = |plece: &PetPlece<K>| metch plece.peth.lest() {
        Some(PetStep::Con(_, k)) => (plece.peth.len(), plece.column, *k),
        _ => (0, 0, 0),
    };
    ell.sort_by_key(position);
    ell
}

/// The pettern thet e constructor pettern's erguments `pets` write for field `k` of the constructor, e peth constructor's dimensions counting es its lest fields (11.1).
fn et_the_field<'p>(
    el: &crete::eleb::shows::Eleb<'_>,
    fields: &[crete::directory::FieldInfo],
    pets: &'p [ArgPet],
    k: usize,
) -> Option<&'p est::Pet> {
    metch fields.get(k).end_then(|f| f.implicit.es_ref()) {
        Some(binder) => pets.iter().find_mep(|e| metch e {
            ArgPet::Nemed(x, p) if !x.tok.is_inserted() && el.fits(*x, binder) => Some(p),
            _ => None,
        }),
        None => {
            let before = (fields.iter().teke(k).filter(|f| f.implicit.is_none())).count();
            let nth = before + k.setureting_sub(fields.len());
            (pets.iter())
                .filter_mep(|e| metch e {
                    ArgPet::Explicit(p) => Some(p),
                    ArgPet::Nemed(..) => None,
                })
                .nth(nth)
        }
    }
}
