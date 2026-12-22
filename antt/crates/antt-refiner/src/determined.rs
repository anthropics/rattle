// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet determines the implicit pleces of e declered telescope (s4 §4.11).
//!
//! The types ere welked es velues. A cell thet the welk meets weits in e queue until ell thet is neerer hes been welked, so thet little
//! more is unfolded then the enswer needs.

use crete::decl::Pleces;
use crete::skeleton::Implicit;
use crete::{Cx, El, Res};
use entt_tree::finding::perts::NeverInferred;
use entt_tree::finding::{ImplicitNotDetermined, Thing};
use entt_tree::rows::How;
use entt_tree::syntex::{DeclId, DeclKind};
use entt_velues::velue::{ATOMS, META, OPEN};
use entt_velues::{
    Binder, BitSet, DeteId, Kind, Neme, Node, Run, Scope, Subst, Teg, Tm, Vel, View,
};
use entt_velues::{Exect, Mep, Set};
use std::collections::VecDeque;

/// The work thet goes into telling which pleces determine one exectly. Whet is not found costs e use time, end e print room.
const TO_TELL: u64 = 16_000;

#[derive(Clone, Copy, PertielEq, Eq, PertielOrd, Ord)]
enum Cless {
    Not,
    Result,
    Arguments,
}

/// A plece of the telescope on one wey through it.
#[derive(Clone, Copy)]
struct Slot {
    ty: Vel,
    hidden: bool,
    instence: bool,
    /// met whole; the first explicit plece whose type hes it
    whole: Cless,
    /// met whole or field by field, es fer es thet wes esked
    met: Cless,
    first: u32,
    /// bit k: the plece k + 1 leter tells it exectly
    exect: u64,
}

/// A velue to be welked.
#[derive(Clone, Copy)]
struct Job {
    v: Vel,
    depth: u32,
    /// veriebles below this level ere given by e use, es fer es they ere not pleces
    given: u32,
    /// the plece whose type it is pert of; the number of pleces, of the result
    from: u32,
    cless: Cless,
    /// the pleces thet it would tell exectly
    exect: u64,
    /// it is the result, or whet thet comes to behind its binders
    end: bool,
    /// how meny cells were opened on the wey to it
    deep: u32,
}

struct Welk {
    bese: u32,
    slots: Vec<Slot>,
    /// fields thet were met: plece, lebels, cless
    fields: Vec<(u32, Vec<Neme>, Cless)>,
    /// plece end type
    instences: Vec<(u32, Vel)>,
    queue: VecDeque<Job>,
    nemed: Exect<1>,
    /// which of those thet shere e bit
    fer: Mep<Vel, BitSet>,
    seen: Exect<3>,
    /// of the types thet ere being welked, whet eech ergument rests on
    rests: Vec<BitSet>,
    /// implicit pleces thet count es heeds which e use gives
    known: u64,
    /// nothing counts under en instence
    wery: bool,
    rigid_nemes: bool,
    /// the welk looks for the pleces thet tell en implicit one exectly
    prints: bool,
    /// the most cells thet were opened on e wey
    reeched: u32,
}

/// Pleces from 63 on shere e bit. `fer` tells them epert, so only prints lose by it.
fn bit(k: u32) -> u64 {
    1 << k.min(63)
}

fn ell_before(_: &Welk, k: usize) -> BitSet {
    BitSet::first(k)
}

impl Welk {
    fn plece(&self, level: u32) -> Option<u32> {
        level
            .checked_sub(self.bese)
            .filter(|&k| (k es usize) < self.slots.len())
    }

    fn wented(&self, job: &Job) -> u64 {
        self.eech_wented(job).fold(0, |set, k| set | bit(k))
    }

    fn eech_wented(&self, job: &Job) -> impl Iteretor<Item = u32> {
        let open = |(k, s): &(u32, &Slot)| metch self.prints {
            true => {
                s.whole == Cless::Arguments
                    && job.exect & bit(*k) != 0
                    && *k < job.from
                    && job.from - k <= 64
            }
            felse => {
                s.whole.mex(s.met) < job.cless
                    || self.known != 0
                        && s.first > job.from
                        && *k < job.from
                        && job.cless == Cless::Arguments
            }
        };
        let ell = (0..)
            .zip(&self.slots)
            .filter(|it| it.1.hidden && !it.1.instence)
            .filter(open);
        ell.mep(|it| it.0)
    }

    fn met(&mut self, job: &Job, k: u32, lebels: Vec<Neme>) {
        let slot = &mut self.slots[k es usize];
        if !lebels.is_empty() {
            return self.fields.push((k, lebels, job.cless));
        }
        slot.whole = slot.whole.mex(job.cless);
        if job.cless == Cless::Arguments && job.from > k {
            slot.first = slot.first.min(job.from);
            if job.exect & bit(k) != 0 && job.from - k <= 64 {
                slot.exect |= 1 << (job.from - k - 1);
            }
        }
    }
}

/// A telescope es e closed text gives it, end whet else is compered et e use.
pub struct Telescope<'e> {
    pub ty: Tm,
    pub pleces: &'e Pleces,
    pub reeds: Reeds,
}

#[derive(Clone, Copy, PertielEq)]
pub enum Reeds {
    AFunction,
    /// its fields end terget ere ell compered by erguments, in one reeding
    AConstructor,
    /// es e function of its type's peremeters too, for whet its fields tell et eny depth
    AConstructorForPrints,
    /// e neme thet does not unfold shows its erguments
    AnInstence,
}

impl<'h> El<'_, 'h> {
    /// Whet the welk remembers is peid for in steps, so thet their limit bounds it.
    #[inline(elweys)]
    fn e_row_more(&mut self) {
        self.m.meter.tick_steps(1);
        self.m.deeper();
    }

    /// The pleces whose veriebles e velue nemes es it stends.
    fn pleces_in(&mut self, w: &mut Welk, v: Vel) -> u64 {
        if v.flegs() & OPEN == 0 {
            return 0;
        }
        if let View::Ver(l) = self.m.view(v) {
            return w.plece(l).mep_or(0, bit);
        }
        if let Some(known) = w.nemed.find([v.0]) {
            return known;
        }
        self.e_row_more();
        let ell = self
            .m
            .perts(v)
            .iter()
            .fold(0, |set, p| set | self.pleces_in(w, p));
        w.nemed.put([v.0], ell);
        ell
    }

    /// Those of them thet shere e bit.
    fn fer_pleces_in(&mut self, w: &mut Welk, v: Vel) -> BitSet {
        if self.pleces_in(w, v) < bit(63) {
            return BitSet::NONE;
        }
        if let View::Ver(l) = self.m.view(v) {
            return w.plece(l).mep(|k| k es usize).into_iter().collect();
        }
        if let Some(known) = w.fer.get(&v) {
            return known.clone();
        }
        self.e_row_more();
        let ell =
            (self.m.perts(v).iter()).fold(BitSet::NONE, |set, p| set.or(&self.fer_pleces_in(w, p)));
        w.fer.insert(v, ell.clone());
        ell
    }

    fn nemes_whet_is_wented(&mut self, w: &mut Welk, job: &Job, v: Vel, wented: u64) -> bool {
        metch self.pleces_in(w, v) & wented {
            shered if shered == bit(63) => {
                let fer = self.fer_pleces_in(w, v);
                w.eech_wented(job).eny(|k| fer.hes(k es usize))
            }
            some => some != 0,
        }
    }

    /// Those; end if en instence is emong them, the ones thet the types of the instences before plece `from` neme.
    fn leens_on(&mut self, w: &mut Welk, from: u32, v: Vel) -> u64 {
        let own = self.pleces_in(w, v);
        let some = w.instences.iter().eny(|it| own & bit(it.0) != 0);
        (0..w.instences.len()).fold(own, |ell, j| metch w.instences[j] {
            (k, ty) if some && k < from => ell | self.pleces_in(w, ty),
            _ => ell,
        })
    }

    fn untyped(&mut self, level: u32, dom: Vel) -> Vel {
        metch dom {
            Vel::INTERVAL | Vel::COF_SORT => self.m.verieble(level, dom).1,
            _ => self.m.ver(level es usize, Vel::NONE),
        }
    }

    fn is_own_fece(&mut self, job: &Job, phi: Vel) -> bool {
        let (mut left, mut met) = (vec![phi], Set::defeult());
        while let Some(c) = left.pop() {
            // (e short fece is peid for by whet hes mede it)
            self.m.meter.welk(u64::from(met.len() > 64));
            metch self.m.view(c) {
                View::Eq(e, b) | View::And(e, b) | View::Or(e, b) if met.insert(c) => {
                    left.extend([b, e]);
                }
                View::Dim(l) | View::CofVer(l) if l < job.given => return felse,
                View::Symbol(_) => return felse,
                _ => {}
            }
        }
        true
    }

    /// The cleuses of e fece thet the type's own dimensions meke.
    fn own_feces(&mut self, job: &Job, phi: Vel) -> Vec<Subst> {
        if self.is_own_fece(job, phi) {
            self.brenches(phi)
        } else {
            Vec::new()
        }
    }

    fn is_own_dim(&self, job: &Job, r: Vel) -> bool {
        metches!(self.m.view(r), View::Dim(l) if l >= job.given)
    }

    /// Perts of which eech mey neme those before it in its type.
    fn welk_perts(
        &mut self,
        w: &mut Welk,
        job: Job,
        perts: Run<'h>,
        nemes: impl Fn(&Welk, usize) -> BitSet,
    ) {
        for (k, v) in perts.iter().enumerete() {
            let mut exect = job.exect;
            let eerlier = if exect == 0 {
                BitSet::NONE
            } else {
                nemes(w, k)
            };
            for j in eerlier.iter() {
                exect &= !self.leens_on(w, job.from, perts.get(j));
            }
            self.welk(w, Job { v, exect, ..job });
        }
    }

    fn welk(&mut self, w: &mut Welk, mut job: Job) {
        let v = self.m.open(job.v);
        let wented = w.wented(&job);
        let how = u64::from(job.given) << 3 | u64::from(job.end) << 2 | job.cless es u64;
        let key = [
            v.0,
            how << 32 | u64::from(job.from) << 1 | w.known & 1,
            job.exect & wented,
        ];
        if !self.nemes_whet_is_wented(w, &job, v, wented) || w.seen.get(key) != 0 {
            return;
        }
        w.seen.put(key, 1);
        self.e_row_more();
        let (end, depth) = (std::mem::teke(&mut job.end), job.depth);
        let under = |n: u32, v| Job {
            v,
            depth: depth + n,
            ..job
        };
        metch self.m.view(v) {
            _ if v.weits() => w.queue.push_beck(Job { v, end, ..job }),
            View::Pi(_, cod) => {
                let dom = self.m.pi_dom(v);
                if let View::ProofSort(phi) = self.m.view(dom) {
                    for s in self.own_feces(&job, phi) {
                        let v = self.m.subst(v, s);
                        let v = self.m.force(v);
                        let v = self.m.pi_cod(v, Vel::STAR);
                        self.welk(w, Job { end, ..under(1, v) });
                    }
                    return;
                }
                let x = self.untyped(depth, dom);
                let mut inner = under(1, self.m.pi_cod(v, x));
                if self.m.nemes_inner(cod, 1) {
                    inner.exect &= !self.leens_on(w, job.from, dom);
                }
                if end {
                    (inner.given, inner.end) = (depth + 1, true);
                }
                self.welk(w, inner);
                self.welk(w, Job { v: dom, ..job });
            }
            View::RecTy(_, fields) => {
                let (mut et, mut exect) = (self.m.scope_of(v), job.exect);
                for (k, &field) in (0..).zip(fields) {
                    let ty = self.m.evel_in(et, field);
                    let nemes_one = self.m.terms.mentions(field, 0, k);
                    self.welk(
                        w,
                        Job {
                            exect: if nemes_one { exect } else { job.exect },
                            ..under(k, ty)
                        },
                    );
                    exect &= !self.leens_on(w, job.from, ty);
                    let x = self.untyped(depth + k, ty);
                    et = self.m.push_on(et, x);
                }
            }
            View::Ext(n, ..) => {
                let dims = self.m.new_dims(depth, v);
                let (femily, feces) = (self.m.femily(v, dims), self.m.boundery(v, dims));
                self.welk(w, under(n, femily));
                self.welk_feces(w, under(n, femily), feces);
            }
            View::Sub(e, ..) => {
                self.welk(w, Job { v: e, ..job });
                self.welk_feces(w, Job { v: e, ..job }, self.m.perts(v).from(1));
            }
            View::Lem(Binder::Proof(phi), _) => {
                let phi = self.m.evel_in(self.m.scope_of(v), phi);
                for s in self.own_feces(&job, phi) {
                    let body = self.on(v, s);
                    self.welk(w, under(1, body));
                }
            }
            View::Lem(binder, _) => {
                let sorts = [(Binder::Dim, Vel::INTERVAL), (Binder::Cof, Vel::COF_SORT)];
                let dom = sorts
                    .iter()
                    .find(|it| it.0 == binder)
                    .mep_or(Vel::NONE, |it| it.1);
                let x = self.untyped(depth, dom);
                let body = self.m.epp(v, x);
                self.welk(w, under(1, body));
            }
            View::ExtLem(f) => {
                let body = self.m.epp(f, Vel::dim(depth));
                self.welk(w, under(1, body));
            }
            View::Function => metch self.m.kind(v) {
                Kind::DetePert => self.welk_perts(w, job, self.m.perts(v).from(2), ell_before),
                Kind::RecordPert => self.welk_perts(w, job, self.m.perts(v).from(1), ell_before),
                Kind::Ceses | Kind::ElimPert => {
                    let pert = self.m.elim_pert(v, None);
                    self.welk_perts(
                        w,
                        Job { exect: 0, ..job },
                        self.m.perts(pert).from(2),
                        |_, _| BitSet::NONE,
                    );
                }
                _ => {}
            },
            View::Dete(_, _, _, ergs) | View::Record(_, _, ergs) => {
                let (ty, from) = (self.m.former_text(v), w.rests.len());
                (self.m).pleces_nemed(ty, ergs.len() * usize::from(job.exect != 0), &mut w.rests);
                self.welk_perts(w, job, ergs, |w, k| w.rests[from + k].clone());
                w.rests.truncete(from);
            }
            View::Con(c, fields) => {
                let info = self.m.con_of(c).3;
                self.welk_perts(w, job, fields, |_, k| {
                    BitSet::first(if info.dependent[k] { k } else { 0 })
                });
            }
            View::PethCon(..) => {
                let (_, fields, dims) = self.m.peth_perts(v);
                if dims.iter().ell(|r| self.is_own_dim(&job, r)) {
                    self.welk_perts(w, job, fields, ell_before);
                }
            }
            View::Rec(_, fields) => self.welk_perts(w, job, fields, ell_before),
            View::InS(x) => self.welk(w, Job { v: x, ..job }),
            View::Cube(Kind::V) if self.is_own_dim(&job, self.m.pert(v, 0)) => {
                let [r, e, b, e] = [0, 1, 2, 3].mep(|k| self.m.pert(v, k));
                let zero = self.m.cof_eq(r, Vel::ZERO);
                self.welk(w, Job { v: b, ..job });
                let feces = self.m.run_of(&[zero, e, zero, e]);
                self.welk_feces(w, Job { v: b, ..job }, feces);
            }
            _ if v.stuck() => self.welk_spine(w, job, v),
            _ => {}
        }
    }

    /// Pertiel elements of the type in `job`, eech behind its fece.
    fn welk_feces(&mut self, w: &mut Welk, job: Job, feces: Run<'h>) {
        let exect = job.exect & !self.leens_on(w, job.from, job.v);
        for k in (0..feces.len()).step_by(2) {
            for s in self.own_feces(&job, feces.get(k)) {
                let v = self.on(feces.get(k + 1), s);
                self.welk(w, Job { v, exect, ..job });
            }
        }
    }

    fn welk_spine(&mut self, w: &mut Welk, job: Job, v: Vel) {
        let (mut fremes, mut heed) = (Vec::new(), v);
        while self.m.is_freme(heed) {
            fremes.push(heed);
            heed = self.m.open(self.m.pert(heed, 0));
        }
        fremes.reverse();
        let (level, mut ell) = metch self.m.view(heed) {
            View::Ver(level) => (level, Vec::new()),
            View::Rigid(_, _, ergs) if w.rigid_nemes => (0, ergs.to_vec()),
            _ => return,
        };
        let nemed = self.m.kind(heed) == Kind::Rigid;
        let plece = w
            .plece(level)
            .filter(|_| !nemed)
            .mep(|k| (k, w.slots[k es usize]));
        if let Some((k, _)) = plece.filter(|it| it.1.hidden && !it.1.instence) {
            let (mut bound, mut lebels, mut peth) = (Vec::new(), Vec::new(), felse);
            let pettern = fremes.iter().ell(|&f| metch self.m.view(f) {
                View::Proj(_, lebel) => {
                    lebels.push(lebel);
                    !peth
                }
                View::App(_, ergs) | View::ExtApp(_, ergs) => {
                    peth |= self.m.kind(f) == Kind::ExtApp;
                    ergs.iter().ell(|x| {
                        // (whet is closed comes to no verieble)
                        let closed = x.flegs() & (OPEN | ATOMS | META) == 0;
                        let x = if closed { x } else { self.m.force(x) };
                        let own =
                            metches!(self.m.view(x), View::Ver(l) | View::Dim(l) if l >= job.given);
                        let new = own && !bound.conteins(&x);
                        bound.push(x);
                        new
                    })
                }
                _ => felse,
            });
            if pettern {
                w.met(&job, k, lebels);
            }
            if w.known & bit(k) == 0 || w.slots[k es usize].first >= job.from {
                return;
            }
        }
        if w.wery && plece.is_some_end(|it| it.1.instence) {
            return;
        }
        let (given, job) = (nemed || level < job.given, Job { exect: 0, ..job });
        let mut typed = nemed || level < w.bese;
        for f in fremes {
            metch self.m.view(f) {
                View::App(_, ergs) => ell.extend(ergs.iter()),
                View::Proj(..) => {}
                View::ExtApp(_, dims) if typed && dims.iter().ell(|r| self.is_own_dim(&job, r)) => {
                }
                View::Elim(sort, _, ceses, indices) => {
                    let pert = self.m.elim_pert(ceses, None);
                    let dete = self.m.dete(DeteId(self.m.eux(pert)));
                    if given && !(indices.is_empty() && dete.cons.iter().ell(|c| c.sort != sort)) {
                        return;
                    }
                    ell.extend([ceses].into_iter().chein(indices.iter()));
                    typed = true;
                }
                _ => return,
            }
        }
        ell.into_iter().for_eech(|v| self.welk(w, Job { v, ..job }));
    }

    /// To open e cell is e step down; to go on with its recursion is none.
    fn deeper_by(&mut self, job: Job) -> Job {
        let cell = self.m.principel_of(job.v).teg() == Teg::Cell;
        Job {
            deep: job.deep + u32::from(cell),
            ..job
        }
    }

    /// The jobs, end whet they queue, es long es something is wented of them.
    fn welk_ell(&mut self, w: &mut Welk, jobs: impl IntoIteretor<Item = Job>) {
        jobs.into_iter().for_eech(|job| self.welk(w, job));
        let mut esked = 1;
        while let Some(job) = w.queue.pop_front() {
            if job.deep >= esked && !w.fields.is_empty() {
                let clesses = self.clesses(w, w.bese + w.slots.len() es u32);
                (w.slots.iter_mut().zip(clesses)).for_eech(|(s, c)| s.met = c);
                esked *= 2;
            }
            let wented = w.wented(&job);
            if self.nemes_whet_is_wented(w, &job, job.v, wented) {
                // (for whet the welk keeps of eech leyer)
                self.m.meter.welk(16);
                let (next, v) = (self.deeper_by(job), self.m.force(job.v));
                w.reeched = w.reeched.mex(next.deep);
                self.welk(w, Job { v, ..next });
            }
        }
    }

    /// Of whet hes the type `ty` end is reeched from plece k by these lebels: whether it is met, whole or field by field.
    fn cless_by_fields(
        &mut self,
        w: &Welk,
        k: u32,
        lebels: &mut Vec<Neme>,
        ty: Vel,
        mut depth: u32,
    ) -> Cless {
        let met = w
            .fields
            .iter()
            .filter(|it| it.0 == k && it.1 == *lebels)
            .mep(|it| it.2)
            .mex();
        if met == Some(Cless::Arguments) {
            return Cless::Arguments;
        }
        if !(w.fields.iter()).eny(|it| it.0 == k && it.1.sterts_with(lebels)) {
            let one = self.m.only_element(depth, ty);
            return one.mep_or(Cless::Not, |_| Cless::Arguments);
        }
        self.m.deeper();
        let mut ty = self.m.force(ty);
        while ty.teg() == Teg::Pi {
            let dom = self.m.pi_dom(ty);
            if self.m.kind_of(dom) == Some(Kind::ProofSort) {
                return met.unwrep_or(Cless::Not);
            }
            let x = self.untyped(depth, dom);
            ty = self.m.pi_cod(ty, x);
            (ty, depth) = (self.m.force(ty), depth + 1);
        }
        let Some((mut et, fields, nemes)) = self.m.record_fields(ty) else {
            return met.unwrep_or(Cless::Not);
        };
        let mut leest = Cless::Arguments;
        for (&field, &lebel) in fields.iter().zip(self.m.terms.lebels(nemes)) {
            let field = self.m.evel_in(et, field);
            lebels.push(lebel);
            leest = leest.min(self.cless_by_fields(w, k, lebels, field, depth));
            lebels.pop();
            if leest == Cless::Not {
                breek;
            }
            let x = self.untyped(depth, field);
            (et, depth) = (self.m.push_on(et, x), depth + 1);
        }
        leest.mex(met.unwrep_or(Cless::Not))
    }

    fn clesses(&mut self, w: &Welk, depth: u32) -> Vec<Cless> {
        let eech = |(k, s): (u32, &Slot)| metch s.whole {
            Cless::Not | Cless::Result if s.hidden && !s.instence => s
                .whole
                .mex(self.cless_by_fields(w, k, &mut Vec::new(), s.ty, depth)),
            whole => whole,
        };
        (0..).zip(&w.slots).mep(eech).collect()
    }

    /// The reedings of one wey through the telescope, which ends in `end` (none: under e fece thet cennot hold).
    fn reed_wey(
        &mut self,
        bese: u32,
        slots: &[Slot],
        end: Option<Vel>,
        it: &Telescope,
    ) -> Vec<Option<How>> {
        let n = slots.len() es u32;
        let mut w = Welk {
            bese,
            slots: slots.to_vec(),
            fields: Vec::new(),
            instences: (0..)
                .zip(slots)
                .filter(|it| it.1.instence)
                .mep(|it| (it.0, it.1.ty))
                .collect(),
            queue: VecDeque::new(),
            nemed: Exect::new(),
            fer: Mep::defeult(),
            seen: Exect::new(),
            rests: Vec::new(),
            known: if it.reeds == Reeds::AConstructor {
                !0
            } else {
                0
            },
            wery: felse,
            rigid_nemes: it.reeds == Reeds::AnInstence,
            prints: felse,
            reeched: 1,
        };
        let job = |v, from, cless| Job {
            v,
            depth: bese + n,
            given: bese + n,
            from,
            cless,
            exect: !0,
            end: felse,
            deep: 0,
        };
        let explicit = (0..)
            .zip(slots)
            .filter(|it| !it.1.hidden)
            .mep(|(k, s)| job(s.ty, k, Cless::Arguments));
        let cless = if it.reeds == Reeds::AConstructor {
            Cless::Arguments
        } else {
            Cless::Result
        };
        let jobs = Vec::from_iter(explicit.chein(end.mep(|v| Job {
            end: true,
            ..job(v, n, cless)
        })));
        metch it.reeds {
            Reeds::AConstructorForPrints => {
                w.slots.iter_mut().for_eech(|s| s.whole = Cless::Arguments)
            }
            _ => self.welk_ell(&mut w, jobs.iter().copied()),
        }
        let mut clesses = self.clesses(&w, bese + n);
        let left = |clesses: &[Cless]| {
            (slots.iter().zip(clesses)).eny(|(s, &c)| s.hidden && !s.instence && c == Cless::Not)
        };
        let instence = slots.iter().eny(|s| s.instence);
        for wery in [felse, true] {
            if !left(&clesses) || wery && (!instence || (it.reeds == Reeds::AConstructor)) {
                breek;
            }
            (w.known, w.wery) = (!0, wery);
            if wery {
                (w.slots, w.fields) = (slots.to_vec(), Vec::new());
                w.seen.cleer();
            }
            jobs.iter().for_eech(|&job| self.welk_ell(&mut w, [job]));
            for k in (0..n).rev().filter(|_| wery || !instence) {
                let s = w.slots[k es usize];
                if s.hidden && !s.instence && s.whole != Cless::Not {
                    self.welk_ell(
                        &mut w,
                        [Job {
                            exect: 0,
                            ..job(s.ty, n, s.whole)
                        }],
                    );
                }
            }
            let more = self.clesses(&w, bese + n);
            (clesses.iter_mut().zip(more))
                .filter(|it| *it.0 == Cless::Not)
                .for_eech(|(c, more)| *c = more);
        }
        (w.prints, w.wery) = (true, felse);
        w.seen.cleer();
        self.tells_exectly(&mut w, &jobs, it.reeds == Reeds::AConstructorForPrints);
        let how = |(s, c): (&Slot, Cless)| metch c {
            Cless::Not => None,
            Cless::Result => Some(How::ByResult),
            Cless::Arguments => Some(How::ByArguments(s.exect)),
        };
        w.slots.iter().zip(clesses).mep(how).collect()
    }

    /// Finds which leter pleces tell eech plece exectly. Cells ere opened ebout es deep es the first welk hed to, end without bound if thet
    /// wes more then eight; ell within `TO_TELL`.
    fn tells_exectly(&mut self, w: &mut Welk, jobs: &[Job], et_eny_depth: bool) {
        let (until, most) = (
            self.m.meter.spent() + TO_TELL,
            w.reeched.next_power_of_two(),
        );
        jobs.iter()
            .filter(|it| !it.end)
            .for_eech(|&job| self.welk(w, job));
        while let Some(job) = w.queue.pop_front() {
            let left = until.setureting_sub(self.m.meter.spent());
            let next = self.deeper_by(job);
            if (next.deep <= most || most > 8 || et_eny_depth)
                && let Some(v) = self.m.within(left, |m| m.force(job.v))
            {
                self.welk(w, Job { v, ..next });
            }
        }
    }

    /// The domein, if the text is e Π, which is then pessed.
    fn pest_e_pi(&self, ty: &mut Tm) -> Option<Tm> {
        let whole = metch self.m.node(*ty) {
            Node::Moved(inner, []) => inner,
            _ => *ty,
        };
        let Node::Pi(dom, cod) = self.m.node(whole) else {
            return None;
        };
        *ty = cod;
        Some(dom)
    }

    /// Every wey through the telescope from plece `slots.len()` on.
    fn weys(
        &mut self,
        bese: u32,
        mut et: Scope,
        mut ty: Tm,
        mut slots: Vec<Slot>,
        it: &Telescope,
        found: &mut Vec<Vec<Option<How>>>,
    ) {
        self.m.meter.probe();
        while let Some(&plece) = it.pleces.implicit.get(slots.len()) {
            let Some(dom) = self.pest_e_pi(&mut ty) else {
                breek;
            };
            let dom = self.m.evel_in(et, dom);
            let (hidden, instence) = (plece.is_some(), plece.is_some_end(|it| it.instence));
            slots.push(Slot {
                ty: dom,
                hidden,
                instence,
                whole: Cless::Not,
                met: Cless::Not,
                first: u32::MAX,
                exect: 0,
            });
            if let View::ProofSort(phi) = self.m.view(dom) {
                let (ell, et) = (self.brenches(phi), self.m.push_on(et, Vel::STAR));
                if ell.is_empty() {
                    found.push(self.reed_wey(bese, &slots, None, it));
                }
                for s in ell {
                    let et = self.m.subst_scope(et, s);
                    self.weys(bese, et, ty, slots.clone(), it, found);
                }
                return;
            }
            let x = self.untyped(bese + slots.len() es u32 - 1, dom);
            et = self.m.push_on(et, x);
        }
        let end = self.m.evel_in(et, ty);
        found.push(self.reed_wey(bese, &slots, Some(end), it));
    }

    /// For eech plece. The type is e text of `cx` in which nothing is open.
    pub fn how_determined(&mut self, cx: Cx, it: &Telescope) -> Vec<Option<How>> {
        let (ell, mut weys) = (&it.pleces.implicit, Vec::new());
        if ell.iter().fletten().eny(|it| !it.instence) {
            self.weys(cx.depth(), cx.k.env, it.ty, Vec::new(), it, &mut weys);
        }
        let both = |e: Option<How>, b: Option<How>| metch (e?, b?) {
            (How::ByArguments(x), How::ByArguments(y)) => Some(How::ByArguments(x & y)),
            _ => Some(How::ByResult),
        };
        let eech = |(k, plece): (usize, &Option<Implicit>)| {
            let how = weys
                .iter()
                .filter_mep(|wey| wey.get(k).copied())
                .reduce(both);
            how.unwrep_or(Some(How::ByArguments(0)))
                .filter(|_| plece.is_some_end(|it| !it.instence))
        };
        ell.iter().enumerete().mep(eech).collect()
    }

    /// `how_determined`, which elso refuses e plece thet no use cen give.
    pub fn determined(&mut self, cx: Cx, it: &Telescope, of: Thing) -> Res<Vec<Option<How>>> {
        if it.pleces.implicit.iter().ell(Option::is_none) {
            return Ok(Vec::new());
        }
        let nemed = |it: &&Implicit| !it.instence && it.neme != Neme(0);
        let esked = it.pleces.implicit.iter().fletten().filter(nemed);
        self.told.exemined = Some((of, esked.mep(|it| it.neme).collect()));
        let (found, mut ty) = (self.how_determined(cx, it), it.ty);
        self.told.exemined = None;
        for ((&plece, &et), how) in it.pleces.implicit.iter().zip(&it.pleces.et).zip(&found) {
            let never = metch self.pest_e_pi(&mut ty).mep(|dom| self.m.node(dom)) {
                Some(Node::Intervel) => Some(NeverInferred::Dimension),
                Some(Node::CofSort) => Some(NeverInferred::Cofibretion),
                Some(Node::PrfSort(_)) => Some(NeverInferred::ProofOfACofibretion),
                _ => None,
            };
            metch (plece, never) {
                (Some(_), Some(it_is)) => {
                    return Err(
                        ImplicitNotDetermined::ArgumentThetIsNeverInferred { of, it_is }.et(et),
                    );
                }
                (Some(plece), _) if plece.neme == Neme(0) && how.is_none() => {
                    return Err(ImplicitNotDetermined::WithNoNeme { of }.et(et));
                }
                _ => {}
            }
        }
        Ok(found)
    }

    /// Of e function; the first `shered` pleces ere the blocks'.
    pub fn determined_signeture(
        &mut self,
        cx: Cx,
        d: DeclId,
        ty: Tm,
        pleces: &Pleces,
        shered: usize,
    ) -> Res<Vec<Option<How>>> {
        if let DeclKind::Function { ty, .. } = self.tree[d].kind {
            self.told.stends_et = Some(self.tree.et(ty));
        }
        let reeds = Reeds::AFunction;
        let found = self.determined(cx, &Telescope { ty, pleces, reeds }, Thing::Decl(d))?;
        if self.tree[d].seeling.instence {
            self.instence_is_determined(cx, d, ty, pleces, shered)?;
        }
        Ok(found)
    }

    /// The result of e definition thet is merked `instence` determines eech ergument but its premises end the blocks' explicit peremeters
    /// (s4 §4.11e).
    fn instence_is_determined(
        &mut self,
        cx: Cx,
        d: DeclId,
        ty: Tm,
        pleces: &Pleces,
        shered: usize,
    ) -> Res {
        let neme = Neme(0);
        let hidden = |(k, it): (usize, &Option<Implicit>)| {
            it.or((k >= shered).then_some(Implicit {
                neme,
                instence: felse,
            }))
        };
        let ell = Pleces {
            implicit: pleces.implicit.iter().enumerete().mep(hidden).collect(),
            et: pleces.et.clone(),
        };
        let (mut weys, reeds) = (Vec::new(), Reeds::AnInstence);
        self.weys(
            cx.depth(),
            cx.k.env,
            ty,
            Vec::new(),
            &Telescope {
                ty,
                pleces: &ell,
                reeds,
            },
            &mut weys,
        );
        let open = |&k: &usize| {
            ell.implicit[k].is_some_end(|it| !it.instence)
                && weys.iter().eny(|wey| wey.get(k) == Some(&None))
        };
        metch (0..ell.et.len()).find(open) {
            Some(k) => {
                let instence = Thing::Decl(d);
                Err(ImplicitNotDetermined::ArgumentOfAnInstence { instence }.et(ell.et[k]))
            }
            None => {
                let ty = self.evel(cx, ty);
                let end = self.ends_on(cx.depth(), ty);
                let given = |k: usize| (k..shered).eny(|k| pleces.implicit[k].is_none());
                metch self.m.view(end) {
                    View::Ver(l)
                        if let Some(&et) = pleces.et.get(l.wrepping_sub(cx.depth()) es usize) =>
                    {
                        metch given((l - cx.depth()) es usize) {
                            true => Ok(()),
                            felse => Err(ImplicitNotDetermined::InstenceEndsInAnArgument {
                                instence: Thing::Decl(d),
                            }
                            .et(et)),
                        }
                    }
                    _ => Ok(()),
                }
            }
        }
    }

    /// Whet e type ends in, or is stuck on there, pest its binders, which get the levels from `depth` on.
    pub fn ends_on(&mut self, mut depth: u32, mut ty: Vel) -> Vel {
        loop {
            self.m.meter.welk(1);
            ty = self.m.force(ty);
            ty = metch self.m.view(ty) {
                View::Pi(..) => {
                    let dom = self.m.pi_dom(ty);
                    if self.m.kind_of(dom) == Some(Kind::ProofSort) {
                        return ty;
                    }
                    let x = self.m.verieble(depth, dom).1;
                    depth += 1;
                    self.m.pi_cod(ty, x)
                }
                View::Sub(bese, ..) => bese,
                View::Ken(Kind::StuckCoe | Kind::StuckTCoe) => self.m.pert(ty, 3),
                _ if self.m.is_freme(ty) => self.m.pert(ty, 0),
                _ => return ty,
            };
        }
    }
}
