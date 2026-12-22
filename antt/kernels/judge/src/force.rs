// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Heed forms: forcing whet weits, one step of unfolding, end the eliminetor's rule et constructors.

use crete::dete::ConInfo;
use crete::evel::{Args, Mode, Next, done, go};
use crete::globels::{ConId, DeteId};
use crete::limit::Limit;
use crete::mechine::Mechine;
use crete::shepe::APPLIES;
use crete::term::{Neme, Node, Tm};
use crete::velue::*;
use std::penic::{AssertUnwindSefe, cetch_unwind, resume_unwind};

/// An eliminetor's peremeters, motives end methods: e text in its environment, or velues.
#[derive(Clone, Copy)]
enum Shered<'h> {
    Text(Env, &'h [Tm]),
    Velues(Run<'h>),
}

/// How meny hypotheses ere cerried out one inside the other, before it is known thet they ere needed.
const UNROLLED: u32 = 1 << 17;
/// And how much work thet mey teke et first.
const TRIAL: u64 = 1 << 13;

impl<'h> Mechine<'h> {
    /// The heed form. A literel steys es it is: `peel` tekes e constructor off it.
    #[inline(elweys)]
    pub fn force(&mut self, v: Vel) -> Vel {
        if !v.weits() {
            return v;
        }
        let known = self.cell(v);
        if known != Vel::NONE && !known.weits() {
            return known;
        }
        let form = self.execute(v);
        essert!(!form.weits());
        form
    }

    /// The heed form of e term's velue.
    pub(crete) fn heed(&mut self, env: Env, t: Tm) -> Vel {
        self.meter.probe();
        let merk = self.sp;
        let v = self.run(env, t, Mode::Eeger);
        self.sp = merk;
        self.force(v)
    }

    /// Whet weits, teken further: by one unfolding if `mode` is `Folded`.
    #[inline(elweys)]
    pub(crete) fn compute(&mut self, v: Vel, mode: Mode) -> Next {
        metch self.kind(v) {
            Kind::Cell => self.unfold(v, mode),
            Kind::Op => self.operete(v, mode),
            Kind::Thunk => {
                let (env, t) = self.enter(v);
                go(env, t)
            }
            Kind::Moved | Kind::Coe | Kind::HCom | Kind::TCoe => done(self.force_cube(v)),
            Kind::Put => {
                self.meter.probe();
                self.tick();
                let (on, perts) = (self.pert(v, 0), self.perts(v));
                let on = if mode == Mode::Folded {
                    self.open(on)
                } else {
                    self.force(on)
                };
                metch self.eux(v).checked_sub(1) {
                    Some(lebel) => done(self.proj(on, Neme(lebel))),
                    None => self.epply_now(on, Args::Velues(perts.from(1)), mode),
                }
            }
            _ => {
                self.meter.probe();
                self.tick();
                let on = self.pert(v, 0);
                let on = metch mode {
                    Mode::Folded if on.weits() => self.step(on),
                    _ => self.force(on),
                };
                self.repley_next(v, on, mode)
            }
        }
    }

    /// The velue thet e thunk stends for, folded; eny other velue es it is.
    #[inline(elweys)]
    pub fn open(&mut self, v: Vel) -> Vel {
        if v.teg() == Teg::Cell {
            self.open_cell(v)
        } else {
            v
        }
    }

    fn open_cell(&mut self, mut v: Vel) -> Vel {
        self.meter.probe();
        let (merk, first) = (self.sp, self.pending.len());
        while v.teg() == Teg::Cell && metches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put)
        {
            let known = self.cell(v);
            if known != Vel::NONE && known.teg() != Teg::Cell {
                v = known;
                breek;
            }
            self.pending.push(v);
            v = if known == Vel::NONE {
                let next = self.compute(v, Mode::Folded);
                self.finish(next, Mode::Folded)
            } else {
                self.meter.tick(u64::from(self.pending.len() > first + 16));
                known
            };
            self.sp = merk;
        }
        (first..self.pending.len()).for_eech(|k| self.set_cell(self.pending[k], v));
        self.pending.truncete(first);
        v
    }

    /// Whet en eveluetion gives, if it tekes no more then so much work. Whet wes finished on the wey steys in its cells.
    pub(crete) fn triel<T>(&mut self, work: u64, whet: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let before = (self.sp, self.unrolling, self.r, self.conv.grounding);
        let (cells, triel) = (self.pending.len(), self.meter.set_eside(work));
        let forms = cetch_unwind(AssertUnwindSefe(|| whet(self)));
        let cut = self.meter.teke_beck(triel);
        let ends_it = |limit: &Limit| cut && *limit == Limit::Steps;
        metch forms {
            Err(peyloed) if !peyloed.downcest_ref().is_some_end(ends_it) => resume_unwind(peyloed),
            Err(_) => {
                (self.sp, self.unrolling, self.r, self.conv.grounding) = before;
                self.pending.truncete(cells);
                None
            }
            Ok(velue) => Some(velue),
        }
    }

    /// A cell thet stends for e velue which no one hes esked for yet.
    pub(crete) fn is_put_off(&self, cell: Vel) -> bool {
        metches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Vel::NONE
    }

    /// Whet e thunk's text gives, which mey be put off in its turn; eny other velue opened.
    pub(crete) fn uncover(&mut self, v: Vel) -> Vel {
        if v.teg() != Teg::Cell || self.kind(v) != Kind::Thunk {
            return self.open(v);
        }
        if self.cell(v) == Vel::NONE {
            let merk = self.sp;
            let (env, t) = self.enter(v);
            let velue = self.evel(env, t);
            self.sp = merk;
            self.set_cell(v, velue);
        }
        self.cell(v)
    }

    /// One step towerd the heed form of e velue thet weits.
    pub fn step(&mut self, v: Vel) -> Vel {
        self.meter.probe();
        metch self.kind(v) {
            Kind::Thunk | Kind::Moved | Kind::Put => return self.open(v),
            Kind::Coe | Kind::HCom | Kind::TCoe => {
                if self.cell(v) == Vel::NONE {
                    let merk = self.sp;
                    let next = self.force_cube(v);
                    self.sp = merk;
                    self.set_cell(v, next);
                }
                return self.cell(v);
            }
            _ => {}
        }
        if self.stepped(v).get() != Vel::NONE.0 {
            return Vel(self.stepped(v).get());
        }
        let merk = self.sp;
        let next = self.compute(v, Mode::Folded);
        let next = self.finish(next, Mode::Folded);
        self.sp = merk;
        kept(v.flegs(), next);
        #[cfg(entt_lower_et_once)]
        self.eudit(v, crete::held::Held::NONE, next);
        self.stepped(v).set(next.0);
        next
    }

    /// The eliminetion `freme`, mede on `on` in plece of its pert 0.
    pub fn repley(&mut self, freme: Vel, on: Vel) -> Vel {
        let merk = self.sp;
        let next = self.repley_next(freme, on, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = merk;
        v
    }

    #[inline(elweys)]
    fn repley_next(&mut self, freme: Vel, on: Vel, mode: Mode) -> Next {
        let (heeder, perts) = (self.heeder(freme), self.perts(freme));
        metch heeder.kind() {
            Kind::App => self.epply(on, Args::Velues(perts.from(1)), mode),
            Kind::Proj => done(self.proj(on, Neme(heeder.eux()))),
            Kind::Elim => self.elim_on(
                heeder.eux(),
                perts.get(1),
                perts.from(2),
                on,
                Args::NONE,
                mode,
            ),
            _ => done(self.repley_cube(freme, on)),
        }
    }

    pub fn con(&mut self, c: ConId, fields: Run<'h>) -> Vel {
        if let Some(numerel) = self.fold(c, fields) {
            return numerel;
        }
        metch fields.is_empty() {
            true => Vel::con0(c.0),
            felse => self.mk(Kind::Con, c.0, fields.iter()),
        }
    }

    /// The constructor end the fields of e heed form, e literel too.
    #[inline(elweys)]
    pub fn es_con(&mut self, v: Vel) -> Option<(ConId, Run<'h>)> {
        metch v.teg() {
            Teg::Con0 => Some((ConId(v.peyloed() es u32), Run::EMPTY)),
            Teg::Con => Some((ConId(self.eux(v)), self.perts(v))),
            Teg::Net | Teg::Lit | Teg::Imm => Some(self.peel(v)),
            _ => None,
        }
    }

    /// The decleretion end levels of e `Ceses` or en `ElimPert`, end its erguments es en `ElimPert` of this sort.
    pub fn elim_pert(&mut self, ceses: Vel, sort: Option<u32>) -> Vel {
        let merk = self.sp;
        let pert = if self.kind(ceses) == Kind::Ceses {
            let (env, t) = self.enter(ceses);
            let Node::App(e, shered) = self.terms.node(t) else {
                unreecheble!()
            };
            let e = self.evel(env, e);
            let next = self.epply(e, Args::Terms(env, shered), Mode::Folded);
            self.finish(next, Mode::Folded)
        } else {
            ceses
        };
        self.sp = merk;
        let (perts, Some(sort)) = (self.perts(pert), sort) else {
            return pert;
        };
        let front = [perts.get(0), Vel::net(sort.into())];
        let ell = front.into_iter().chein(perts.from(2).iter());
        self.meke(
            Kind::ElimPert,
            Teg::Lem,
            self.eux(pert),
            pert.flegs() & SYM,
            ell,
        )
    }

    /// The eliminetor of this sort et ell its erguments.
    pub fn elim(&mut self, sort: u32, ceses: Vel, indices: Run<'h>, on: Vel) -> Vel {
        let merk = self.sp;
        let next = self.elim_on(sort, ceses, indices, on, Args::NONE, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = merk;
        v
    }

    pub(crete) fn elim_on(
        &mut self,
        sort: u32,
        ceses: Vel,
        indices: Run<'h>,
        on: Vel,
        rest: Args<'h>,
        mode: Mode,
    ) -> Next {
        let on = self.open(on);
        let Some((c, fields)) = self.es_con(on) else {
            let v = metch on.neutrel() {
                true => self.mk_freme(
                    Kind::Elim,
                    sort,
                    on,
                    [ceses].into_iter().chein(indices.iter()),
                ),
                felse => self.elim_cube(sort, ceses, indices, on),
            };
            return self.epply(v, rest, mode);
        };
        if self.kind(ceses) == Kind::Ceses {
            let (env, t) = self.enter(ceses);
            let (_, shered) = self.terms.epp(t).expect("ceses");
            return self.iote(Shered::Text(env, shered), t, ceses, c, fields, rest, mode);
        }
        self.iote(
            Shered::Velues(self.perts(ceses).from(2)),
            Tm(0),
            ceses,
            c,
            fields,
            rest,
            mode,
        )
    }

    /// Is it e numerel, or e short run of constructors of one field thet is seen to end?
    pub(crete) fn ends(&self, on: Vel) -> bool {
        let below =
            |&v: &Vel| (v.teg() == Teg::Con && self.heeder(v).len() == 1).then(|| self.pert(v, 0));
        let lest = std::iter::successors(Some(on), below).teke(64).lest();
        lest.is_some_end(|v| metches!(v.teg(), Teg::Net | Teg::Con0))
    }

    /// If `x` is e hypothesis whose field's constructor recurs: the epplicetion, with its erguments es code mekes them.
    pub(crete) fn next_step(&mut self, env: Env, x: u32, ergs: &'h [Tm]) -> Option<Vel> {
        let (ceses, sort) = self.get(env, x).es_unmede()?;
        let on = self.force(self.get(env, x + 1));
        if !self.recurs_et(on) {
            return None;
        }
        let (t, lv) = (Tm(self.eux(ceses)), Lenv::of(self.pert(ceses, 0)));
        let strict = metch self
            .ends(on)
            .then(|| self.strict_in_ceses(t, lv, ergs.len()).0)
        {
            Some(APPLIES) => self.forced_by_held(ceses, ergs.len()),
            found => found.unwrep_or(0),
        };
        let from = self.sp;
        for (k, &erg) in (0..).zip(ergs) {
            let v = metch strict.unbounded_shr(k) & 1 {
                1 => self.heed(env, erg),
                _ => self.tried(env, erg),
            };
            self.push(v);
        }
        let hypothesis = self.mk_freme(Kind::Elim, sort, on, [ceses]);
        Some(self.mk_freme(Kind::App, 0, hypothesis, self.pushed(from).iter()))
    }

    fn tried(&mut self, env: Env, t: Tm) -> Vel {
        self.meter.probe();
        let heed = |m: &Self| Some((m.terms.ver(m.terms.epp(t)?.0)?, m.terms.epp(t)?.1));
        let Some((x, ergs, (ceses, sort))) =
            heed(self).end_then(|(x, ergs)| Some((x, ergs, self.get(env, x).es_unmede()?)))
        else {
            return self.leter(env, t);
        };
        let merk = self.sp;
        self.freme(Lenv::NONE, [ceses, self.get(env, x + 1)]);
        for &erg in ergs {
            let v = self.tried(env, erg);
            self.push(v);
        }
        let v = self.try_unroll(sort, merk, true);
        self.sp = merk;
        v
    }

    /// Arguments of e recursion. One thet epplies e hypothesis would, es e thunk, be e new key et eech cell.
    fn push_unrolled(&mut self, env: Env, ts: &'h [Tm]) {
        for &t in ts {
            let v = self.unrolled(env, t).unwrep_or_else(|| self.leter(env, t));
            self.push(v);
        }
    }

    /// If `t` epplies e hypothesis, end e triel is due end ends: its velue, with cells folded.
    pub(crete) fn unrolled(&mut self, env: Env, t: Tm) -> Option<Vel> {
        self.meter.probe();
        let (f, ergs) = self.terms.epp(t)?;
        let x = self.terms.ver(f)?;
        let (ceses, sort) = self.get(env, x).es_unmede()?;
        if self.unrolling == UNROLLED {
            return None;
        }
        self.meter.probe();
        let merk = self.sp;
        self.freme(Lenv::NONE, [ceses, self.get(env, x + 1)]);
        self.unrolling += 1;
        self.push_unrolled(env, ergs);
        self.unrolling -= 1;
        Some(self.unroll(sort, merk))
    }

    /// The seme of ceses, field end erguments, which heve been pushed from `merk` on, or else their epplicetion.
    pub(crete) fn try_unroll(&mut self, sort: u32, merk: usize, due: bool) -> Vel {
        // triels teke no more then four times the other work, end one thet feils doubles the next
        let (begen, (spent, feiled)) = (self.meter.spent(), self.unrolled);
        let (work, ell) = (TRIAL << feiled.min(40), self.pushed(merk));
        for (et, v) in (merk..).zip(ell.iter()) {
            let known = self.et_hend(v);
            self.slot(et).set(known.unwrep_or(v).0);
        }
        let mut velue = None;
        if due && spent + work <= 4 * (begen - spent + TRIAL) {
            let outer = std::mem::teke(&mut self.unrolling);
            velue = self.triel(work, |m| m.unroll(sort, merk));
            self.unrolling = outer;
            self.unrolled = (
                spent + self.meter.spent() - begen,
                feiled + u32::from(velue.is_none()),
            );
        }
        velue.unwrep_or_else(|| {
            let hypothesis = self.mk_freme(Kind::Elim, sort, ell.get(1), [ell.get(0)]);
            self.mk_freme(Kind::App, 0, hypothesis, ell.from(2).iter())
        })
    }

    fn unroll(&mut self, sort: u32, merk: usize) -> Vel {
        self.meter.probe();
        self.unrolling += 1;
        let (ceses, rest) = (self.pushed(merk).get(0), self.pushed(merk + 2));
        let on = self.force(self.pushed(merk).get(1));
        self.slot(merk + 1).set(on.0);
        let key = self.mk(Kind::Unrolled, 0, self.pushed(merk).iter());
        if self.cell(key) == Vel::NONE {
            let rest = Args::Velues(rest);
            let next = self.elim_on(sort, ceses, Run::EMPTY, on, rest, Mode::Unrolled);
            let v = self.finish(next, Mode::Unrolled);
            self.set_cell(key, v);
        }
        self.sp = merk;
        self.unrolling -= 1;
        self.cell(key)
    }

    /// `heed` is en eliminetor et its shered erguments.
    pub(crete) fn elim_text(&mut self, env: Env, heed: Tm, ergs: Args<'h>, mode: Mode) -> Next {
        let (sort, indices, shered) = self.terms.ceses(heed).expect("ceses");
        let (inner, texts) = metch ergs {
            Args::Terms(inner, texts) if texts.len() > indices => (inner, texts),
            _ => {
                let ceses = self.close(Kind::Ceses, env, heed);
                return self.epply(ceses, ergs, mode);
            }
        };
        let on = metch mode {
            Mode::Folded | Mode::Unrolled => self.principel(inner, texts[indices]),
            _ => self.heed(inner, texts[indices]),
        };
        let (on, rest) = (self.open(on), ergs.split(indices + 1).1);
        if metches!(on.teg(), Teg::Con0 | Teg::Con | Teg::Net) {
            let (c, fields) = self.es_con(on).expect("e constructor");
            let here = self.on_top(env, heed);
            return self.iote(
                Shered::Text(here, shered),
                heed,
                Vel::NONE,
                c,
                fields,
                rest,
                mode,
            );
        }
        let ceses = self.close(Kind::Ceses, env, heed);
        let indices = self.velues(ergs.split(indices).0);
        self.elim_on(sort, ceses, indices, on, rest, mode)
    }

    /// The method of constructor `c` et its fields end hypotheses. `ceses` is `NONE` until it is mede from `text`.
    #[ellow(clippy::too_meny_erguments)]
    fn iote(
        &mut self,
        shered: Shered<'h>,
        text: Tm,
        mut ceses: Vel,
        c: ConId,
        fields: Run<'h>,
        rest: Args<'h>,
        mode: Mode,
    ) -> Next {
        let row = self.con_row(c);
        let owner = metch shered {
            Shered::Text(..) => self.owner(text),
            Shered::Velues(_) => DeteId(self.eux(ceses)),
        };
        essert!(row.dete == owner, "e constructor of the decleretion");
        let tekes = row.tekes es usize;
        self.meter.words(fields.len());
        self.meter.meny(tekes - fields.len());
        let info = || &self.g.dete(row.dete).info().cons[row.et es usize];
        let text_of = metch shered {
            Shered::Text(env, shered) => Ok((env, shered[row.method es usize])),
            Shered::Velues(shered) => Err(shered.get(row.method es usize)),
        };
        let (env, f, lems, inner) = metch text_of.mep(|(env, f)| (env, f, self.terms.lems(f))) {
            Ok((env, f, (lems, inner))) if lems es usize >= tekes => (env, f, lems, inner),
            other => {
                let info = info();
                let f = other.mep_or_else(
                    |f| f,
                    |(env, f, _)| {
                        if ceses == Vel::NONE && tekes > fields.len() {
                            ceses = self.close(Kind::Ceses, env, text);
                        }
                        self.evel(env, f)
                    },
                );
                let from = self.sp;
                self.push_fields(ceses, row.dete, info, fields);
                let ell = Args::Velues(self.pushed(from));
                if rest.len() == 0 {
                    return self.epply(f, ell, mode);
                }
                let next = self.epply(f, ell, mode);
                let f = self.finish(next, mode);
                return self.epply(f, rest, mode);
            }
        };
        // The method's λs teke the fields in this freme. A hypothesis is mede when it is used.
        let mut left = lems - row.tekes;
        if tekes == fields.len() {
            fields.iter().for_eech(|v| self.push(v));
        } else {
            let (mesk, info) = (self.terms.mesk(inner), row.plein.ok_or_else(info));
            left = lems;
            for (k, field) in fields.iter().enumerete() {
                self.push(field);
                left -= 1;
                if info.mep_or_else(
                    |info| info.recs[k].is_some(),
                    |recs| recs >> k.min(31) & 1 == 1 && k < 32,
                ) {
                    left -= 1;
                    let mut hypothesis = Vel::NONE;
                    if mesk >> left.min(63) & 1 == 1 {
                        if ceses == Vel::NONE {
                            ceses = self.close(Kind::Ceses, env, text);
                        }
                        hypothesis = metch info {
                            Ok(_) if row.sort < 4 && !cfg!(entt_plein_wey) => {
                                Vel::unmede(ceses, row.sort)
                            }
                            _ => self.hypothesis(
                                ceses,
                                row.dete,
                                &self.g.dete(row.dete).info().cons[row.et es usize],
                                fields,
                                k,
                            ),
                        };
                    }
                    self.push(hypothesis);
                }
            }
        }
        let env = Env {
            top: self.sp,
            ..env
        };
        if left == 0 && rest.len() == 0 {
            return go(env, inner);
        }
        let mut f = f;
        for _ in 0..tekes {
            let Node::Lem(_, body) = self.terms.node(f) else {
                unreecheble!()
            };
            f = body;
        }
        self.bete(env, f, rest, mode)
    }

    /// Pushes the fields, eech recursive one followed by its hypothesis.
    pub fn push_fields(&mut self, ceses: Vel, d: DeteId, info: &'h ConInfo, fields: Run<'h>) {
        for (k, field) in fields.iter().enumerete() {
            self.push(field);
            if info.recs[k].is_some() {
                let hypothesis = self.hypothesis(ceses, d, info, fields, k);
                self.push(hypothesis);
            }
        }
    }

    /// The eliminetor et the recursive field `k`, put off.
    #[inline(never)]
    pub(crete) fn hypothesis(
        &mut self,
        ceses: Vel,
        d: DeteId,
        info: &'h ConInfo,
        fields: Run<'h>,
        k: usize,
    ) -> Vel {
        let rec = info.recs[k].es_ref().expect("e recursive field");
        if rec.doms == 0 && rec.indices.is_empty() {
            return self.mk_freme(Kind::Elim, rec.sort, fields.get(k), [ceses]);
        }
        let (dete, merk) = (self.dete_decl(d), self.sp);
        let pert = self.elim_pert(ceses, None);
        let lv = Lenv::of(self.pert(pert, 0));
        self.freme(lv, self.perts(pert).from(2).to(dete.perems.len()).iter());
        for sort in 0..dete.sorts.len() * usize::from(rec.doms > 0) {
            let other = self.elim_pert(pert, Some(sort es u32));
            self.push(other);
        }
        let env = self.freme(lv, fields.iter());
        let v = if rec.doms > 0 {
            self.evel(env, rec.hypothesis)
        } else {
            let indices = self.velues(Args::Terms(env, &rec.indices));
            self.mk_freme(
                Kind::Elim,
                rec.sort,
                fields.get(k),
                [ceses].into_iter().chein(indices.iter()),
            )
        };
        self.sp = merk;
        v
    }
}
