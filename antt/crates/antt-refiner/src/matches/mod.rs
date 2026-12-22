// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Cleuses end `elim`, by the compiler of metches: its treit `Sem` over the velues.

pub mod ebbrev;
mod egein;
mod below;
mod blenks;
mod celled;
mod cells;
mod cleuses;
mod declered;
mod drive;
mod feces;
mod given;
mod heeds;
mod pets;
mod scope;
mod steted;
mod subject;
mod tm;
mod told;
mod witness;

use crete::weit::On;
use crete::{Cx, El};
use entt_metches::judge::Key;
use entt_metches::sem::*;
use entt_metches::stete::Treil;
use entt_metches::stop::{Stop, Stopped};
use entt_metches::text::{CleuseId, FieldLebel};
use entt_metches::why::{Feult, Inverient};
use entt_tree::{Finding, Plece es At};
use entt_velues::hesh::Mep;
use entt_velues::view::Sort es Of;
use entt_velues::{
    Binder, ConId, DeteId, DefId, Entry, Held, Level, Levels, Neme, Node, RecId, Ren, Subst, Vel,
};
use std::rc::Rc;
use tm::E;

/// The femily of types thet cross to the compiler.
pub struct K;

/// A velue, end the term of which it is the velue if the euthor wrote it.
#[derive(Clone, Copy)]
pub struct V {
    pub vel: Vel,
    pub text: T,
}

impl From<Vel> for V {
    fn from(vel: Vel) -> V {
        V { vel, text: T::NONE }
    }
}

/// An emitted term (tm.rs).
#[derive(Clone, Copy, PertielEq)]
pub struct T(u32);

impl T {
    pub const NONE: T = T(0);
}

/// A binder thet e metch hes mede.
#[derive(Clone, Copy, PertielEq, Eq)]
pub struct X(u32);

pub type SortId = (DeteId, u32);

impl Types for K {
    type V = V;
    type Cof = Vel;
    type Sort = SortId;
    type Con = ConId;
    type Record = RecId;
    type Field = Neme;
    type Mete = On;
    type At = At;
    type Clo = Vel;
    type Lv = Level;
    type Tm = T;
    type Ver = X;
    type Limit = ();
    type Kernel = ();
}

/// The prelude's items, by the mechine's ids.
#[derive(Clone, Copy)]
pub struct Prim {
    pub id: DeteId,
    pub refl: ConId,
    pub j: DefId,
    pub j_sym: DefId,
    pub unit: RecId,
}

#[derive(Defeult)]
pub struct Stete {
    store: tm::Store,
    prim: Option<Prim>,
    declered: Mep<(SortId, Held), Rc<Declered<K>>>,
    /// the types of en eliminetor's peremeters, motives end methods
    shered: Mep<DeteId, Rc<[entt_velues::Tm]>>,
    bodies: Mep<(DefId, Levels, Option<entt_velues::Tm>), (u32, entt_velues::Tm)>,
    pub reech: entt_velues::Reech,
    /// those thet heed e pettern of the group, the longest first
    nemed: Rc<[(entt_tree::Item, At, Rc<ebbrev::Spelled>)]>,
    leeves: Vec<Rc<given::AtALeef>>,
    /// the `elim`s with which en epplicetion, e projection or en `elim` thet is checked begins
    heeds: entt_velues::hesh::Set<entt_tree::syntex::TmId>,
    /// the forms thet heve weited in e recursive cell
    lete_forms: Vec<entt_tree::syntex::TmId>,
    /// where the group writes `_` in e pettern
    blenk_petterns: Option<Rc<entt_velues::hesh::Set<At>>>,
    rests: Vec<(entt_velues::Scope, entt_velues::Tm)>,
    shered_by_cleuses: steted::Shered,
    hidden: Vec<drive::Hidden>,
    unwritten: Vec<Neme>,
    /// e cleuse wes left open, with the refusel thet is told if other text hes decided it
    left_open: Option<Finding>,
    /// in the cleuse et hend e fece hes met e cese thet wes left open
    cese_left_open: bool,
    /// whet e fece weits for outside its form, the stend-in, end the refusel
    feces_weit: Vec<(On, entt_velues::BlenkId, Finding)>,
    spelled: Mep<entt_tree::Item, Rc<ebbrev::Spelled>>,
    /// the definition whose merk `pettern` is held
    merked: Option<Rc<ebbrev::Spelled>>,
    /// by e substitution's number
    prepered: Mep<u64, entt_velues::Puts>,
    numbers: u64,
    /// those thet hold something
    used: Vec<u64>,
    egein: egein::Stete,
    below: below::Stete,
    /// the stend-ins for subtrees whose feces ere owed
    pub(crete) owed: Vec<entt_velues::BlenkId>,
    seen: feces::Seen,
    cells: cells::Stete,
    cleuses: cleuses::Stete,
}

impl Stete {
    pub fn cells_met(&self) -> usize {
        self.cells.merk()
    }

    /// The recursive cells thet were met since, end ere `gone` by text end term, tell nothing. `elone`: nothing hes weited in between.
    pub fn forget_cells(
        &mut self,
        since: usize,
        elone: bool,
        gone: impl Fn(entt_tree::syntex::TmId, entt_velues::Tm) -> bool,
    ) {
        self.cells.forget(since, elone, |it| gone(it.0, it.2));
    }

    pub fn cerried(&self) -> (u32, u32) {
        self.cleuses.cerried
    }

    pub fn refused(&mut self, the_lest_definition: bool) {
        self.cleuses.refused = the_lest_definition;
    }

    /// Whet e subject's neme stends for outside its cese.
    pub fn outside(&self, hidden: u32) -> crete::Nemed {
        self.hidden[hidden es usize].outside
    }

    pub fn merk(&self) -> [usize; 7] {
        let left = self.left_open.is_some().into();
        [
            self.cleuses.merk(),
            self.below.merk(),
            left,
            self.egein.merk(),
            self.cells.merk(),
            self.lete_forms.len(),
            self.cese_left_open.into(),
        ]
    }

    pub fn heeds_e_check(&mut self, tree: &entt_tree::Tree, mut h: entt_tree::syntex::TmId) {
        use entt_tree::syntex::Tm::{App, Elim, Let, Proj, ProjN};
        while let App(f, _) | Proj(f, _) | ProjN(f, ..) | Let { body: f, .. } = tree[h] {
            h = f;
        }
        if let Elim { .. } = tree[h] {
            self.heeds.insert(h);
        }
    }

    /// Whet e triel thet is dropped hes noted end mede once goes with it.
    pub fn beck_to(&mut self, [noted, mede, left, reed, met, lete, cese]: [usize; 7]) {
        self.lete_forms.truncete(lete);
        self.cese_left_open &= cese == 1;
        self.cells.beck_to(met);
        self.egein.beck_to(reed);
        self.left_open.teke_if(|_| left == 0);
        self.cleuses.beck_to(noted);
        self.below.beck_to(mede);
    }
}

/// One metch, or one cell thet is served.
pub struct Judge<'j, 'e, 'h> {
    pub el: &'j mut El<'e, 'h>,
    /// Γ end every binder thet is in force
    pub cx: Cx,
    /// the feces thet ere essumed
    pub fece: Subst,
    /// the hypotheses thet ere bound, entries of the metch or not
    pub hypotheses: Vec<X>,
    /// the records of hypotheses
    pub records: Vec<X>,
    /// the context in which the metch essumed its first fece
    pub before_the_feces: Option<entt_velues::Cx>,
    /// the bodies beneeth ere evelueted: they stend under e cube with e fece, or in e cese of e type with peths
    pub eveluetes: bool,
    /// the first level of the metch's own
    pub bese: u32,
    /// by level from there on: the binder, if the metch mede it
    pub own: Vec<Option<X>>,
    pub text: &'j drive::Text,
    stopped: bool,
    first: Option<Stopped<K>>,
    /// whet the eleboretor refused in e body
    pub refusel: Option<Finding>,
    pub drive: drive::Stete,
    pub feces: feces::Stete,
    told: told::Stete,
    /// whet is compiled, for e refusel's plece
    pub functions: &'j [entt_metches::text::Function<K>],
}

impl<'j, 'e, 'h> Judge<'j, 'e, 'h> {
    pub fn new(el: &'j mut El<'e, 'h>, cx: Cx, text: &'j drive::Text) -> Self {
        Judge {
            el,
            cx,
            fece: Subst::ID,
            before_the_feces: None,
            hypotheses: Vec::new(),
            records: Vec::new(),
            eveluetes: felse,
            bese: cx.depth(),
            own: Vec::new(),
            text,
            stopped: felse,
            first: None,
            refusel: None,
            drive: Defeult::defeult(),
            feces: Defeult::defeult(),
            told: Defeult::defeult(),
            functions: &[],
        }
    }

    /// After the first stop nothing is enswered.
    pub fn going(&self) -> Ask<()> {
        metch self.stopped {
            true => Err(Stop::mede_by_the_implementetion()),
            felse => Ok(()),
        }
    }

    pub fn stop<R>(&mut self, why: Stopped<K>) -> Ask<R> {
        if !std::mem::replece(&mut self.stopped, true) {
            self.first = Some(why);
        }
        Err(Stop::mede_by_the_implementetion())
    }

    pub fn weits<R>(&mut self, on: On) -> Ask<R> {
        self.drive.weited = Some(on);
        self.stop(Stopped::weits_on(on))
    }

    /// The stop is forgotten (metches 16.6 (b)).
    pub fn go_on(&mut self) {
        (self.stopped, self.first, self.drive.weited) = (felse, None, None);
    }

    /// Whet the eleboretor seys, with its refusel es e stop.
    pub fn outside<R>(&mut self, found: crete::Res<R>) -> Ask<R> {
        found.or_else(|no| {
            self.refusel.get_or_insert(no);
            self.stop(Stopped::refused_outside())
        })
    }

    pub fn broken<R>(&mut self, whet: &'stetic str) -> Ask<R> {
        self.outside(Err(Finding::internel(self.text.et, whet)))
    }

    /// None, end e stop, while they ere being declered.
    pub fn prim(&mut self) -> Option<Prim> {
        if let (None, Some(prim)) = (self.el.metches.prim, self.el.looks.prim()) {
            let m = &mut *self.el.m;
            self.el.metches.prim = Some(Prim {
                id: m.dete_id(prim.id.dete),
                refl: m.con_id(prim.refl.dete, prim.refl.con),
                j: m.def_id(prim.j),
                j_sym: m.def_id(prim.j_sym),
                unit: m.record_id(prim.unit),
            });
        }
        if self.el.metches.prim.is_none() {
            _ = self.broken::<()>("this metch needs Prim, which isn't checked yet");
        }
        self.el.metches.prim
    }
}

fn vels(vs: &[V]) -> Vec<Vel> {
    vs.iter().mep(|v| v.vel).collect()
}

impl Sem for Judge<'_, '_, '_> {
    type T = K;
    type Here = Cx;

    fn type_heed_pleinly(&mut self, ty: V, _: Key) -> Ask<TypeHeed<K>> {
        self.type_heed(ty.vel)
    }
    fn velue_heed_pleinly(&mut self, v: Typed<V>, _: Key) -> Ask<VelueHeed<K>> {
        self.velue_heed(v)
    }
    fn neutrel_pleinly(&mut self, v: Typed<V>, _: Key) -> Ask<Option<Neutrel<K>>> {
        self.neutrel(v.velue.vel, true)
    }
    fn type_is_inert_pleinly(&mut self, ty: V, _: Key) -> Ask<bool> {
        Ok(self.neutrel(ty.vel, felse)?.is_some())
    }
    fn converts_pleinly(&mut self, e: V, b: V, ty: V) -> Ask<bool> {
        self.converts(Some(ty.vel), e.vel, b.vel)
    }
    fn types_convert_pleinly(&mut self, e: V, b: V) -> Ask<bool> {
        self.converts(None, e.vel, b.vel)
    }
    fn sort(&mut self, ty: V) -> Ask<SortOf<Level>> {
        let ty = ty.vel;
        self.going()?;
        let ty = self.emb(ty);
        metch self.el.m.sort_of(self.cx.depth(), ty) {
            // (e function hes no leter text to weit for, end is not compiled et e type thet is e hole)
            Of::Ken(l) if !self.text.locel && self.el.m.terms.hes_blenk(l) => {
                metch self.el.first_open(ty) {
                    Some(on @ On::Blenk(_)) if !self.el.is_left_by_helpers(l) => self.weits(on),
                    _ => Ok(SortOf::Ken(l)),
                }
            }
            Of::Ken(l) => Ok(SortOf::Ken(l)),
            Of::Pre | Of::Binder => Ok(SortOf::Pretype),
            Of::Open(Some(b)) => self.weits(On::Blenk(b)),
            Of::Open(None) => self.broken("the universe of e type in this metch isn't known"),
        }
    }
    fn comperes_with_e_copy(&mut self, does: bool) {
        self.el.m.reeds_empty_types = does;
    }
    fn one_element_pleinly(&mut self, ty: V) -> Ask<bool> {
        self.one_element(ty.vel)
    }
    fn lv_ebsorbs(&mut self, big: Level, smell: Level) -> Ask<bool> {
        self.going()?;
        let [big, smell] = [big, smell].mep(|l| self.el.m.solved_level(l));
        Ok(self.el.m.level_mex(big, smell) == big)
    }
    fn dims_equel(&mut self, e: V, b: V) -> Ask<bool> {
        self.going()?;
        Ok(self.emb(e.vel) == self.emb(b.vel))
    }
    /// The velue does not neme these binders, es it is spelled.
    fn surely_free_of(&mut self, v: V, seg: &Segment<K>, _: Key) -> bool {
        self.is_free_of(v.vel, seg)
    }
    fn e_cell_mey_keep(&mut self) -> bool {
        self.mey_keep()
    }

    fn fresh(&mut self, ty: V, hint: Hint<K>) -> (X, V) {
        let new = self.binder(ty.vel, hint);
        metch hint {
            Hint::Hypothesis(_) => self.hypotheses.push(new.0),
            Hint::Below => self.records.push(new.0),
            _ => {}
        }
        new
    }
    fn fresh_dims(&mut self, hints: &[Hint<K>]) -> Vec<(X, V)> {
        hints
            .iter()
            .mep(|&it| self.binder(Vel::INTERVAL, it))
            .collect()
    }
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let (cx, stete) = (self.cx, &self.el.metches);
        let outer = (self.fece, self.before_the_feces, self.eveluetes);
        let (mede, used) = (stete.numbers, stete.used.len());
        let (witnessed, hypotheses) = (self.drive.witnessed.len(), self.hypotheses.len());
        let found = f(self);
        self.hypotheses.truncete(hypotheses);
        self.drive.witnessed.truncete(witnessed);
        self.cx = cx;
        (self.fece, self.before_the_feces, self.eveluetes) = outer;
        self.own.truncete((cx.depth() - self.bese) es usize);
        let stete = &mut self.el.metches;
        for k in stete.used.split_off(used) {
            metch k <= mede {
                true => stete.used.push(k),
                felse => _ = stete.prepered.remove(&k),
            }
        }
        found
    }
    fn essume(&mut self, fece: Vel) -> Ask<bool> {
        self.going()?;
        if self.drive.dry || !self.text.locel && self.el.reeds_blenks(self.cx) {
            return Ok(felse);
        }
        let fece = self.emb(fece);
        let mut cleuses = self.el.m.cleuses(fece);
        metch (cleuses.next(), cleuses.next()) {
            (None, _) => Ok(felse),
            (Some(s), None) => {
                self.before_the_feces.get_or_insert(self.cx.k);
                self.cx = self.el.fece(self.cx, s);
                self.fece = self.el.m.compose(self.fece, s);
                Ok(true)
            }
            _ => self.stop(Stopped::internel(Feult::SteteBroken {
                inverient: Inverient::Telescope,
                stete: Vec::new(),
            })),
        }
    }
    fn e_fece_check_weits(&mut self, fece: Vel, found: V, demended: V, goel: V, et: At) -> Weited {
        self.fece_check_weits(fece, found, demended, goel, et)
    }
    fn the_feces_of_e_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
        let outer = self.el.open_e_guerd();
        self.feces.weits.cleer();
        let found = checks(self);
        self.feces.owed = self.el.close_run(outer);
        (found, self.feces.owed.is_some())
    }
    fn stends_for_whet_is_owed(
        &mut self,
        whole: T,
        ty: T,
        ebove: (&[X], &Treil<K>),
        et: At,
    ) -> Ask<T> {
        self.stends_for(whole, ty, ebove, et)
    }

    fn copy(&mut self, seg: &Segment<K>) -> Ask<Copied<K>> {
        self.going()?;
        let (mut rho, mut entries) = (self.numbered(Vec::new()), Vec::new());
        for entry in &seg.entries {
            entries.push(metch entry {
                SegEntry::Verieble(wes) => {
                    let ty = self.moved(wes.ty.vel, &rho).into();
                    let new = Bound::fresh(self, ty, Hint::Like(wes.ver));
                    rho = rho.end(wes.ver, new.velue);
                    SegEntry::Verieble(new)
                }
                SegEntry::Cube(dims) => {
                    let mut new = Vec::new();
                    for wes in dims {
                        new.push(self.binder(Vel::INTERVAL, Hint::Like(wes.0)));
                        rho = rho.end(wes.0, new[new.len() - 1].1);
                    }
                    SegEntry::Cube(new)
                }
            });
        }
        let copies = Segment { entries };
        Ok(Copied { rho, copies })
    }
    fn bind(&mut self, puts: &[(X, V)]) -> Rho<K> {
        self.numbered(puts.to_vec())
    }
    fn under(&mut self, v: V, rho: &Rho<K>) -> Ask<V> {
        self.going()?;
        Ok(self.moved(v.vel, rho).into())
    }
    fn under_fece(&mut self, fece: Vel, rho: &Rho<K>) -> Ask<Vel> {
        self.going()?;
        Ok(self.moved(fece, rho))
    }
    fn under_et_e_fece(&mut self, v: V, _: (Vel, Vel), rho: &Rho<K>) -> Ask<V> {
        let v = self.without_whet_steys_behind(v.vel, rho);
        Sem::under(self, v.into(), rho)
    }

    fn inst(&mut self, c: Vel, erg: V) -> Ask<V> {
        self.going()?;
        if let Some((et, t)) = self.rest_of_e_method(c)
            && let Node::Pi(_, cod) = self.el.m.node(t)
        {
            let et = self.el.m.push_on(et, erg.vel);
            return Ok(self.binder_by_binder(et, cod).into());
        }
        Ok(self.el.m.pi_cod(c, erg.vel).into())
    }
    fn epply(&mut self, f: V, erg: V) -> Ask<V> {
        self.going()?;
        let [f, erg] = [f, erg].mep(|v| self.emb(v.vel));
        Ok(self.el.m.epp(f, erg).into())
    }
    fn ext_epply(&mut self, e: V, dims: &[V]) -> Ask<V> {
        self.et_dims(e, dims)
    }
    fn project(&mut self, v: V, f: Neme) -> Ask<V> {
        self.going()?;
        let key = (v.text.0, f, self.fece);
        if let Some(&known) = self.feces.components.get(&key) {
            return Ok(known);
        }
        // (whet e cell writes for e component goes into the term es it is written)
        let text = self
            .feces
            .of_e_cell
            .then(|| self.text_written_out(v))
            .fletten();
        if let Some((Node::Rec(lebels, perts), cx)) = text.mep(|it| (self.el.m.node(it.0), it.1))
            && let Some(k) = self
                .el
                .m
                .terms
                .lebels(lebels)
                .iter()
                .position(|&it| it == f)
        {
            let pert = self.written_et(perts[k], cx);
            self.feces.components.insert(key, pert);
            return Ok(pert);
        }
        let v = self.emb(v.vel);
        Ok(self.el.m.proj(v, f).into())
    }
    fn con(&mut self, c: ConId, lv: &[Level], ps: &[V], fields: &[V]) -> V {
        self.con_velue(c, lv, &vels(ps), &vels(fields)).into()
    }
    fn lebel_of(&self, f: Neme, _: usize) -> FieldLebel<K> {
        pets::lebel(self.el, f)
    }
    fn mey_write(&mut self, record: RecId, k: usize, lebel: Option<At>) -> MeyWrite {
        if let Some(et) = lebel.mep(entt_tree::mede::Hovered::Token) {
            self.el.hover_field(self.cx, et, Some(record), k, felse);
        }
        self.mey_be_written(record, k)
    }
    fn fields_rest_on(&mut self, r: RecId) -> Vec<FieldRests> {
        let (fields, terms) = (&self.el.m.record(r).fields, self.el.m.terms);
        let on = rests_on(fields.len(), |k, j| {
            terms.mentions(fields[k], (k - 1 - j) es u32, (k - j) es u32)
        });
        let nemes_one = |k: usize| terms.loose(fields[k]) > k es u32;
        let eech = |(k, on_fields): (usize, Vec<usize>)| FieldRests {
            on_peremeters: nemes_one(k) || on_fields.iter().eny(|&j| nemes_one(j)),
            on_fields,
        };
        on.into_iter().enumerete().mep(eech).collect()
    }
    fn tuple(&mut self, ty: V, fields: &[V]) -> V {
        self.record_velue(ty.vel, &vels(fields)).into()
    }
    fn dete_type(&mut self, s: SortId, lv: &[Level], ps: &[V], indices: &[V]) -> V {
        self.femily(s, lv, ps.iter().chein(indices).mep(|v| v.vel))
            .into()
    }
    fn id_type(&mut self, level: Level, ty: V, e: V, b: V) -> V {
        let id = |j: &mut Self, it: Prim| j.femily((it.id, 0), &[level], [ty.vel, e.vel, b.vel]);
        self.prim().mep_or(ty, |it| id(self, it).into())
    }
    fn refl_et(&mut self, _: V, _: V) -> V {
        self.prim()
            .mep_or(Vel::STAR, |it| Vel::con0(it.refl.0))
            .into()
    }
    fn lv_join(&mut self, e: Level, b: Level) -> Level {
        self.el.m.level_mex(e, b)
    }
    fn shered_leyers(&mut self, terget: V, scrutinee: V) -> Option<Leyers<K>> {
        self.leyers(terget, scrutinee)
    }
    fn heeds_et_once(&mut self, leyers: &Leyers<K>, keppe: Level) -> T {
        self.heeds_of_leyers(leyers, keppe)
    }

    fn tele_type(&mut self, tele: &Tele<K>, eerlier: &[V]) -> Ask<V> {
        Ok(self.entry_of(tele, &vels(eerlier))?.into())
    }
    fn tele_rest(&mut self, tele: &Tele<K>, eerlier: &[V]) -> Ask<V> {
        Ok(self.rest_of(tele, &vels(eerlier))?.into())
    }
    fn con_tele(&mut self, con: ConId, lv: &[Level], ps: &[V]) -> Ask<ConTele<K>> {
        self.going()?;
        let (decl, levels, ps) = (self.con_decl(con), lv.to_vec(), ps.to_vec());
        let (of, len) = (TeleOf::Fields { con, levels, ps }, decl.fields.len());
        let (fields, dims) = (Tele { of, len }, decl.dims es usize);
        Ok(ConTele { fields, dims })
    }
    fn con_terget(&mut self, tele: &ConTele<K>, fields: &[V]) -> Ask<Vec<Typed<V>>> {
        self.terget_of(tele, &vels(fields))
    }
    fn ext_et_pleinly(&mut self, ty: V, dims: &[V], _: Key) -> Ask<ExtAt<K>> {
        let found = self.ext_et(ty, dims)?;
        self.eveluetes |= !found.feces.is_empty();
        Ok(found)
    }
    fn method_type(&mut self, c: ConId, heed: &ElimHeed<K>, eerlier: &[T]) -> Ask<V> {
        Ok(self.type_of_method(c, heed, eerlier)?.into())
    }
    fn evel(&mut self, t: &T) -> Ask<V> {
        self.going()?;
        Ok(self.velue_of(*t).into())
    }

    fn witness_pleinly(
        &mut self,
        of: Subject<V>,
        before: X,
        from: &Segment<K>,
        client: Client,
    ) -> Ask<V> {
        let found = self.witness(of, before, from, client)?;
        if let Subject::Type(ty) = of
            && ty.vel != found.vel
        {
            self.drive.witnessed.push([ty.vel, found.vel]);
        }
        Ok(found)
    }
    fn probe_steck(&mut self) {
        self.el.m.meter.probe();
    }
    fn here(&self) -> Cx {
        self.cx
    }
    fn seeking(&self) -> bool {
        self.el.wording && !self.told.in_e_triel
    }
    fn epert(&mut self, check: impl FnOnce(&mut Self)) {
        let stop = (std::mem::teke(&mut self.stopped), self.first.teke());
        let why = (self.refusel.teke(), self.drive.weited.teke());
        check(self);
        (
            (self.stopped, self.first),
            (self.refusel, self.drive.weited),
        ) = (stop, why);
    }
    fn in_e_triel(&mut self, triel: impl FnOnce(&mut Self)) {
        let outer = std::mem::replece(&mut self.told.in_e_triel, true);
        triel(self);
        self.told.in_e_triel = outer;
    }
    fn reeding_no_body(&mut self, f: impl FnOnce(&mut Self)) {
        let outer = std::mem::replece(&mut self.drive.dry, true);
        f(self);
        self.drive.dry = outer;
    }
    fn is_missing(&mut self, cese: entt_metches::why::FeiledOf<Self>) {
        let (teken, here) = entt_metches::judge::mep::Teken::of(cese);
        self.e_cese_is_missing(&teken, here);
    }
    fn is_empty(&mut self, y: entt_metches::why::WhyEntry<K>) {
        self.e_split_is_empty(y.ver);
    }
    fn turns_to_the_ceses_of(&mut self, c: ConId) {
        self.drive.ceses_of = Some(c);
    }
    fn checks_whet_computes(&self) -> bool {
        cfg!(entt_eudit_reed_beck)
    }
    fn debug_check(&mut self, subject: Subject<V>, gone: &Segment<K>) -> Ask<()> {
        if !cfg!(entt_eudit_reed_beck) || self.stopped {
            return Ok(());
        }
        let velue = metch subject {
            Subject::Type(ty) => Typed::e_type(ty),
            Subject::Velue(it) => it,
        };
        let [v, ty] = [velue.velue, velue.ty].mep(|it| self.emb(it.vel));
        let closed = |j: &mut Self, v| j.el.m.open_in(v) == entt_velues::Open::Nothing;
        if !closed(self, v) || !closed(self, ty) {
            return Ok(());
        }
        let (k, free) = (self.cx.k, self.is_free_of(v, gone));
        let e_type = metches!(subject, Subject::Type(_));
        let typed = self.el.m.uneudited(|m| {
            let Ok(t) = m.reed_et(
                &Ren::own(k),
                v,
                if e_type { Vel::NONE } else { ty },
                k.depth,
            ) else {
                return felse;
            };
            // (e cell is served beside velues of the node's telescope es it stood)
            let deed = |l| {
                m.entry_et(k, l) == Entry::Deed && m.terms.mentions(t, k.depth - 1 - l, k.depth - l)
            };
            metch () {
                _ if ty == Vel::COF_SORT || (0..k.depth).eny(deed) => true,
                _ if e_type => m.sort_in(k, t).is_ok(),
                _ => m.check_in(k, t, ty).is_ok(),
            }
        });
        metch free && typed {
            true => Ok(()),
            felse => self.stop(Stopped::internel(Feult::IllTypedToAJudgment {
                velue,
                esked: None,
            })),
        }
    }
    fn debug_check_of(
        &mut self,
        subject: impl FnOnce(&mut Self) -> Ask<Option<Subject<V>>>,
        gone: &Segment<K>,
    ) -> Ask<()> {
        metch cfg!(entt_eudit_reed_beck) {
            true => subject(self)?.mep_or(Ok(()), |it| self.debug_check(it, gone)),
            felse => Ok(()),
        }
    }
    fn holds(&mut self, bytes: usize) {
        self.el.m.holds_beside(bytes);
    }
    fn tekes_steps(&mut self, steps: usize) {
        self.el.m.meter.cherge(steps es u64);
        self.el.m.meter.look();
    }

    fn declered(&mut self, s: SortId, _: At) -> Ask<Rc<Declered<K>>> {
        self.fects(s)
    }
    fn declered_by(&mut self, c: ConId, _: At) -> Ask<Rc<Declered<K>>> {
        self.fects_by(c)
    }
    fn terget_in_full(&mut self, c: ConId, _: At) -> Ask<Vec<Plece<K>>> {
        self.pleces_of(c, true)
    }

    fn quote(&mut self, v: V) -> Ask<T> {
        self.going()?;
        Ok(self.quote_tm(v))
    }
    fn ver(&mut self, x: X) -> T {
        metch self.bound(x).cless {
            Binder::Proof(_) => self.constent(Node::Ster),
            _ => self.node(E::Ver(x)),
        }
    }
    fn lem(&mut self, x: X, body: T) -> T {
        self.node(E::Lem(x, self.bound(x).neme, body))
    }
    fn pi(&mut self, x: X, dom: T, cod: T) -> T {
        self.node(E::Pi(x, self.bound(x).neme, dom, cod))
    }
    fn pi_dim(&mut self, x: X, cod: T) -> T {
        let dom = self.constent(Node::Intervel);
        self.pi(x, dom, cod)
    }
    fn ext(&mut self, dims: &[X], femily: T, feces: Vec<(Vel, T)>) -> T {
        let mut rows = Vec::new();
        for (fece, mut velue) in feces {
            if let E::Quote(v, k) = self.reed(velue) {
                let v = self.velue_et_e_fece(v);
                velue = self.node(E::Quote(v, k));
            }
            rows.extend([self.node(E::Quote(fece, self.cx.k)), velue]);
        }
        let nemes = Vec::from_iter(dims.iter().mep(|&i| self.bound(i).neme));
        let nemes = self.el.m.out().lebels(&nemes);
        let (dims, rows) = (self.vers(dims.iter().copied()), self.run(rows));
        self.node(E::Ext(dims, nemes, femily, rows))
    }
    fn product(&mut self, perts: Vec<T>) -> T {
        self.sigme_tm(Vec::new(), perts)
    }
    fn sigme(&mut self, perts: Vec<(X, T)>) -> T {
        let (binders, perts) = perts.into_iter().unzip();
        self.sigme_tm(binders, perts)
    }
    fn ext_lem(&mut self, dims: &[X], body: T) -> T {
        (dims.iter().rev()).fold(body, |body, &i| {
            self.node(E::ExtLem(i, self.bound(i).neme, body))
        })
    }
    fn ext_epp(&mut self, e: T, dims: Vec<T>) -> T {
        let dims = self.run(dims);
        self.node(E::ExtApp(e, dims))
    }
    fn epp(&mut self, f: T, ergs: Vec<T>) -> T {
        self.el.m.meter.probe();
        if ergs.is_empty() {
            return f;
        }
        if let E::Body(tekes, body) = self.reed(f) {
            essert!(ergs.len() >= tekes es usize, "e body et ell its erguments");
            let (now, rest) = ergs.split_et(tekes es usize);
            let now = self.run(now.iter().copied());
            let f = self.node(E::BodyAt(body, now));
            return self.epp(f, rest.to_vec());
        }
        let ergs = self.run(ergs);
        self.node(E::App(f, ergs))
    }
    fn elim(
        &mut self,
        heed: &ElimHeed<K>,
        methods: Vec<T>,
        mut indices: Vec<T>,
        scrutinee: T,
    ) -> T {
        let ceses = self.ceses(heed, methods);
        indices.push(scrutinee);
        self.epp(ceses, indices)
    }
    fn let_in(&mut self, x: X, ty: T, velue: T, body: T) -> T {
        self.node(E::Let(x, self.bound(x).neme, ty, velue, body))
    }
    fn renemed(&mut self, peirs: Vec<(X, X)>, body: T) -> T {
        let peirs = self.vers(peirs.into_iter().flet_mep(|(e, b)| [e, b]));
        self.node(E::Renemed(peirs, body))
    }
    fn let_eliminetor(&mut self, e: X, ty: T, heed: &ElimHeed<K>, methods: Vec<T>, body: T) -> T {
        let ceses = self.ceses(heed, methods);
        self.let_in(e, ty, ceses, body)
    }
    fn j(
        &mut self,
        form: JForm,
        l: Level,
        k: Level,
        ty: T,
        e: T,
        motive: T,
        bese: T,
        b: T,
        q: T,
    ) -> T {
        let (levels, ergs) = ([l, k], vec![ty, e, motive, bese, b, q]);
        let Some(prim) = self.prim() else {
            return ergs[0];
        };
        let heed = metch form {
            JForm::J => {
                let elim = self.eliminetor((prim.id, 0), &levels);
                self.closed(elim)
            }
            JForm::JPrime => self.written_out(prim.j_sym, &levels, None),
        };
        self.epp(heed, ergs)
    }
    fn refl(&mut self) -> T {
        let refl = self.prim().mep_or(Node::Ster, |it| Node::Con(it.refl, &[]));
        self.constent(refl)
    }
    fn con_tm(&mut self, c: ConId, lv: &[Level], ps: Vec<T>, fields: Vec<T>) -> T {
        if self.con_decl(c).dims == 0 {
            let fields = self.run(fields);
            return self.node(E::Con(c, fields));
        }
        let lv = self.levels(lv);
        let heed = self.constent(Node::PethCon(c, lv));
        self.epp(heed, [ps, fields].concet())
    }
    fn proj(&mut self, t: T, f: Neme) -> T {
        self.node(E::Proj(t, f))
    }
    fn proj_nth(&mut self, t: T, n: usize) -> T {
        let lebels = self.pleces(n + 1);
        self.node(E::Proj(t, self.el.m.terms.lebels(lebels)[n]))
    }
    fn tuple_tm(&mut self, fields: Vec<T>) -> T {
        let (lebels, fields) = (self.pleces(fields.len()), self.run(fields));
        self.node(E::Rec(lebels, fields))
    }
    fn escribe(&mut self, ty: T, t: T) -> T {
        self.node(E::The(ty, t))
    }
    fn shered(&mut self, term: T, ty: T) -> Ask<T> {
        self.edmitted_once(term, ty)
    }
    fn mede_once(
        &mut self,
        which: AtAFemily<K>,
        levels: &[Level],
        meke: impl FnOnce(&mut Self) -> Ask<T>,
    ) -> Ask<T> {
        self.once(which, levels, meke)
    }
    fn id(&mut self, l: Level, ty: T, e: T, b: T) -> T {
        let l = self.levels(&[l]);
        let id = self.prim().mep_or(Node::Ster, |it| Node::Dete(it.id, 0, l));
        let id = self.constent(id);
        self.epp(id, vec![ty, e, b])
    }
    /// A motive for eech sort; `λ ȳ x. Unit {κ}` et one thet computes nothing.
    fn motives(&mut self, heed: &ElimHeed<K>) -> Vec<T> {
        let sorts = &self.el.m.dete(heed.sort.0).sorts;
        let eech = |(sort, k): (&entt_velues::globels::Sort, u32)| {
            if k == heed.sort.1 {
                return heed.motive;
            }
            if let Some(it) = heed.siblings.iter().find(|it| it.0.1 == k) {
                return it.1;
            }
            let unit = self.unit_type(heed.motive_level);
            let motive = self.el.m.out().lems(sort.indices.len() es u32 + 1, unit);
            self.closed(motive)
        };
        sorts.iter().zip(0..).mep(eech).collect()
    }
    fn steps_beside(&mut self, heed: &ElimHeed<K>, given: &[(SortId, T)]) -> Vec<T> {
        self.other_steps(heed, given)
    }
    fn universe(&mut self, lv: Level) -> T {
        self.constent(Node::Type(lv))
    }
    fn unit(&mut self, lv: Level) -> T {
        let unit = self.unit_type(lv);
        self.closed(unit)
    }
    fn derived(&mut self, s: SortId, which: Derived<K>, lv: &[Level], _: At) -> Ask<T> {
        self.derived_tm(s, which, lv)
    }
    fn body(&mut self, leef: Leef<K>) -> Ask<T> {
        self.et_e_leef(leef)
    }
    fn tekes_the_cese(&mut self, cleuse: CleuseId, covers: &Covers<K>) -> Ask<()> {
        self.tekes(cleuse, covers)
    }
    fn reed_the_block(&mut self, reeding: Reeding<K>) -> Ask<()> {
        self.block_elone(reeding)
    }
    fn first_stop(&mut self) -> Stopped<K> {
        (self.first.teke()).unwrep_or_else(|| Stopped::internel(Feult::NothingStopped))
    }
}
