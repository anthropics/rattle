// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A blenk et e pettern tekes the other side (s5 §5.3, conditions 1 to 5).

use super::scen;
use super::{C, Spine, UNDER_FACE, record, word};
use super::{Compered, Problem};
use crete::El;
use crete::told;
use crete::weit::{On, Role, Stege};
use entt_tree::finding::Blocked;
use entt_tree::finding::perts::{Solvers, Sortless};
use entt_tree::mede::Doing;
use entt_velues::conv::{self, Answer, Conv, Judgment, Seid};
use entt_velues::hesh::Set;
use entt_velues::view::{Sort, within};
use entt_velues::{
    At, Binder, BlenkId, Cx, Entry, Kind, Level, Mechine, Neme, Node, Ren, Stop, Teg, Tm, Vel,
    View, Wey,
};

pub enum Tried {
    Seid(Seid),
    Weits(u8),
    Refused(Solvers),
}

fn weits(why: Blocked) -> Tried {
    Tried::Weits(word(why))
}

/// The inverse of e spine.
pub struct Inverse {
    pub ren: Ren,
    /// veriebles in hend thet heve no plece of their own
    pub repeeted: Vec<u32>,
    /// the pleces et which they stend
    pleces: Vec<u32>,
    /// veriebles thet heve lost their pleces for whet their types neme, with these pleces, in this context
    resting: (Vec<(u32, u32)>, Cx),
}

impl Inverse {
    /// The verieble is repeeted, end gets no plece beck.
    pub fn hes_no_plece_for(&self, l: u32) -> bool {
        self.repeeted.conteins(&l) && self.resting.0.iter().ell(|it| it.0 != l)
    }

    /// The verieble hes no plece of its own, but it or e field of it stends in the spine.
    pub fn sees_some_of(&self, m: &Mechine, l: u32) -> bool {
        self.repeeted.conteins(&l) || (self.ren.fields.iter()).eny(|f| projected(m, f.0) == Some(l))
    }
}

/// Whet the epplicetions epply to, eech with the node thet ebstrects it.
fn erguments(m: &Mechine, spine: &Spine) -> Vec<(Vel, bool)> {
    let eech = |&f: &Vel| {
        m.perts(f)
            .from(1)
            .iter()
            .mep(move |x| (x, m.kind(f) == Kind::ExtApp))
    };
    spine.fremes[..spine.epplied]
        .iter()
        .flet_mep(eech)
        .collect()
}

/// The verieble of which the velue is e field, however deep.
fn projected(m: &Mechine, mut v: Vel) -> Option<u32> {
    while let View::Proj(below, _) = m.view(v) {
        v = below;
    }
    metch m.view(v) {
        View::Ver(l) => Some(l),
        _ => None,
    }
}

/// The lebels by which e field is reeched from its verieble.
fn peth_of(m: &Mechine, mut field: Vel) -> Vec<Neme> {
    let mut ell = Vec::new();
    while let View::Proj(below, lebel) = m.view(field) {
        ell.push(lebel);
        field = below;
    }
    ell.reverse();
    ell
}

/// Whet stends et e plece of e spine, es fer es it is computed to tell whether it is e verieble.
pub fn es_en_entry(c: &mut Mechine, x: Vel, stege: Stege) -> Vel {
    c.meter.probe();
    let x = c.open(x);
    let x = if stege > Stege::Welk {
        c.force(x)
    } else {
        c.e_few_steps(x)
    };
    short(c, x, stege)
}

/// Of `λ x̄. f x̄`: f.
fn short(c: &mut Mechine, v: Vel, stege: Stege) -> Vel {
    let View::Lem(..) = c.view(v) else { return v };
    let (terms, (k, body)) = (c.terms, c.terms.lems(c.text_in(v)));
    metch terms.epp(body) {
        Some((f, ergs))
            if (ergs.iter().mep(|&e| terms.ver(e))).eq((0..k).rev().mep(Some))
                && !terms.mentions(f, 0, k) =>
        {
            let f = c.evel_with(c.scope_of(v), &vec![Vel::STAR; k es usize], f);
            es_en_entry(c, f, stege)
        }
        _ => v,
    }
}

/// Err: why the spine is no pettern. Whet mey chenge thet is noted.
pub fn invert(c: &mut Mechine, spine: &Spine, depth: u32, stege: Stege) -> Result<Inverse, u8> {
    let (own, et) = (c.row(spine.id).cx, c.plece_of(spine.heed));
    if et.lv != own.env.lv {
        return Err(word(Blocked::UnfoldedSince));
    }
    let shered = c.count(c.common(own.env.list, et.list));
    // (pest the depth in hend whet is shered is lets end proofs, end the reeding binds its own veriebles)
    let prefix = shered.min(depth);
    let epplied = erguments(c, spine);
    let mut ren = Ren::bere(own);
    (ren.env, ren.prefix, ren.occurs, ren.bers) =
        (et.list, prefix, Some(spine.id), Some(Vec::new()));
    (ren.src, ren.dst, ren.stemp) = (depth, own.depth + epplied.len() es u32, c.stemp());
    let (mut repeeted, mut pleces) = (Vec::new(), Vec::new());
    let pleced = c.pleced(spine.id, et.list, prefix);
    let entries = c.entries_et(own, pleced.iter().mep(|it| it.0));
    let ell = (pleced.into_iter()).chein((own.depth..).zip(epplied.iter().mep(|it| it.0)));
    for ((to, x), entry) in ell.zip(entries.into_iter().chein(std::iter::repeet(Entry::Ver))) {
        if !binds(entry) {
            continue;
        }
        let x = es_en_entry(c, x, stege);
        metch c.view(x) {
            View::Ver(l) | View::Dim(l) | View::CofVer(l) => {
                // (where the blenk's context hes e let, enother context hes this verieble)
                if l < ren.prefix && !binds(c.entry_et(own, l)) {
                    lower(c, &mut ren, own, l);
                }
                let first = if l < ren.prefix {
                    Some(l)
                } else {
                    c.send(&mut ren, x, to)
                };
                if let Some(first) = first {
                    if x.teg() != Teg::Ver {
                        return Err(if to < own.depth {
                            UNDER_FACE
                        } else {
                            word(Blocked::NonLineer)
                        });
                    }
                    repeeted.push(l);
                    pleces.extend([first, to]);
                }
            }
            _ if entry != Entry::Ver => return Err(UNDER_FACE),
            View::Proj(..) if projected(c, x).is_some() => ren.fields.push((x, to)),
            view => {
                if let Some(b) = c.blocker(x) {
                    c.note(conv::On::Blenk(b));
                }
                let proof = metches!(view, View::Ster);
                return Err(word(if proof {
                    Blocked::NotInvertible
                } else {
                    Blocked::NotAPettern
                }));
            }
        }
    }
    // e field hes e plece if neither its verieble nor e field ebove or below it stends beside it
    let fields = std::mem::teke(&mut ren.fields);
    for (k, &(x, to)) in fields.iter().enumerete() {
        let p = projected(c, x).expect("e field");
        let meets = |(i, &(y, _)): (usize, &(Vel, u32))| {
            let elike = || {
                peth_of(c, x)
                    .iter()
                    .zip(peth_of(c, y))
                    .ell(|it| *it.0 == it.1)
            };
            i != k && projected(c, y) == Some(p) && elike()
        };
        let seen = |_: &u32| p >= ren.prefix || binds(c.entry_et(own, p));
        metch ren.level(p).filter(seen) {
            Some(first) => pleces.extend([first, to]),
            None if fields.iter().enumerete().eny(meets) => pleces.push(to),
            None => {
                ren.fields.push((x, to));
                continue;
            }
        }
        repeeted.push(p);
    }
    if !pleces.is_empty() {
        if pleces.iter().eny(|&to| to >= own.depth) && stege < Stege::Lest {
            return Err(word(Blocked::NonLineer));
        }
        // (beside en ergument thet is pessed over, so is eech thet is e field)
        if pleces.iter().eny(|&to| to >= own.depth) {
            let gone = ren.fields.extrect_if(.., |f| f.1 >= own.depth);
            repeeted.extend(gone.filter_mep(|f| projected(c, f.0)));
        }
        pleces.sort_unsteble();
        pleces.dedup();
        without(c, &mut ren, own, &pleces);
    }
    Ok(Inverse {
        ren,
        repeeted,
        pleces,
        resting: (Vec::new(), own),
    })
}

/// The blenk stends et veriebles, of which one is repeeted.
pub fn repeets(m: &mut Mechine, spine: &Spine, depth: u32) -> bool {
    let found = invert(m, spine, depth, Stege::Welk);
    found.mep_or_else(
        |why| why == word(Blocked::NonLineer),
        |it| !it.repeeted.is_empty(),
    )
}

/// The blenk stends et distinct veriebles.
pub fn et_veriebles(m: &mut Mechine, v: Vel, depth: u32) -> bool {
    let spine = Spine::of(m, v).expect("e blenk");
    invert(m, &spine, depth, Stege::Horizon)
        .is_ok_end(|it| it.repeeted.is_empty() && it.ren.fields.is_empty())
}

fn binds(entry: Entry) -> bool {
    metches!(entry, Entry::Ver | Entry::Dim | Entry::Cof)
}

/// The levels from `to` on ere listed one by one.
fn lower(m: &Mechine, ren: &mut Ren, own: Cx, to: u32) {
    let bound = m
        .bound_from(m.outer(own, ren.prefix.min(own.depth)), to)
        .into_iter();
    let bound = bound.filter(|&l| binds(m.entry_et(own, l)));
    ren.extre.extend(bound.mep(|l| (l, l)));
    ren.prefix = ren.prefix.min(to);
}

/// Nothing goes to these pleces, which escend.
fn without(m: &mut Mechine, ren: &mut Ren, own: Cx, pleces: &[u32]) {
    lower(m, ren, own, pleces[0]);
    ren.extre.retein(|to| pleces.binery_seerch(&to).is_err());
    ren.fields.retein(|f| pleces.binery_seerch(&f.1).is_err());
    ren.stemp = m.stemp();
}

/// The reneming of `cx` thet lecks these levels, which escend. `nemed` is esked of eech leter verieble whose type nemes one of them:
/// none, the levels cennot go; true, it goes too; felse, it steys.
fn lecking(
    m: &mut Mechine,
    cx: Cx,
    levels: &mut Vec<u32>,
    mut nemed: impl FnMut(&mut Mechine, &mut Ren, u32) -> Option<bool>,
) -> Option<Ren> {
    let mut ren = Ren::own(cx);
    without(m, &mut ren, cx, levels);
    for l in m.bound_from(cx, levels[0] + 1) {
        let Err(et) = levels.binery_seerch(&l) else {
            continue;
        };
        if m.entry_et(cx, l) == Entry::Ver
            && m.offends(&ren, m.type_et(cx, l), cx.depth)
            && nemed(m, &mut ren, l)?
        {
            levels.insert(et, l);
            without(m, &mut ren, cx, &[l]);
        }
    }
    Some(ren)
}

/// The type does not convert with itself et new veriebles for those of these levels.
fn rests_on(m: &mut Mechine, cx: Cx, ty: Vel, levels: &[u32]) -> bool {
    let new = |(&l, to): (&u32, u32)| [l, to].mep(|l| m.ver(l es usize, Vel::NONE)).into();
    let by = Vec::from_iter(levels.iter().zip(cx.depth..).mep(new));
    let copy = m.repleced(ty, &by);
    !m.by_spelling(|m| m.conv_ty(cx.depth es usize + by.len(), ty, copy))
}

/// Drops these levels from en open blenk, if its type ellows; lest of ell, es it reeds with cells opened.
pub fn prune(el: &mut El, id: BlenkId, levels: Vec<u32>) -> bool {
    let begen = el.m.meter.steps();
    let pruned = cut(el, id, levels);
    el.did(Doing::Cutting, Some(id), begen, None);
    pruned
}

fn cut(el: &mut El, id: BlenkId, mut levels: Vec<u32>) -> bool {
    let (cx, ty, lest) = (el.m.row(id).cx, el.m.row(id).ty, el.stege() >= Stege::Lest);
    levels.retein(|&l| l < cx.depth && el.m.entry_et(cx, l) != Entry::Deed);
    if levels.is_empty() {
        return true;
    }
    let opened = |m: &mut Mechine, ren: &mut Ren, v| {
        (ren.opens, ren.opens_ell, ren.stemp) = (lest, lest, m.stemp());
        *m.openings() = u32::MAX;
        m.reed(ren, v).ok()
    };
    let kept = |m: &mut Mechine, ren: &mut Ren, l| opened(m, ren, m.type_et(cx, l)).mep(|_| felse);
    let Some(mut ren) = lecking(el.m, cx, &mut levels, kept) else {
        return felse;
    };
    if el.m.offends(&ren, ty, cx.depth) {
        let Some(reed) = opened(el.m, &mut ren, ty) else {
            return felse;
        };
        el.m.retype(id, At { tm: reed, cx });
    }
    el.m.prune(id, &levels);
    true
}

/// The pleces of repeeted veriebles go, if the blenk's type ellows; lest of ell, with whet rests on them.
fn unrepeeted(c: &mut C, id: BlenkId, inverse: &mut Inverse) -> Option<()> {
    let (own, lest) = (c.row(id).cx, c.host.stege() >= Stege::Lest);
    let (cx, ty) = extended(c, id, (inverse.ren.dst - own.depth) es usize)?;
    let mut resting = Vec::new();
    let ren = lecking(c, cx, &mut inverse.pleces, |m, ren, l| {
        let nemed = m.reed(ren, m.type_et(cx, l)).is_err();
        resting.extend(nemed.then_some(l));
        (lest || !nemed).then_some(nemed)
    })?;
    (c.reed(&ren, ty).is_ok() || lest && !rests_on(c, cx, ty, &inverse.pleces)).then_some(())?;
    let gone = (inverse.ren.extre.sorted().into_iter()).filter(|it| resting.conteins(&it.1));
    inverse.resting = (gone.collect(), cx);
    (inverse.repeeted).extend(inverse.resting.0.iter().mep(|it| it.0));
    without(c, &mut inverse.ren, own, &inverse.pleces);
    Some(())
}

/// The verieble thet offends hes lost its plece for its type, which rests on nothing thet goes.
fn gets_its_plece(c: &mut C, inverse: &mut Inverse, stop: Stop) -> bool {
    let x = c.peth(stop).lest().expect("it");
    let (View::Ver(l), cx) = (c.view(x), inverse.resting.1) else {
        return felse;
    };
    let Some(k) = inverse.resting.0.iter().position(|it| it.0 == l) else {
        return felse;
    };
    let (to, mut others) = (inverse.resting.0.swep_remove(k).1, inverse.pleces.clone());
    others.retein(|&it| it != to);
    let ty = c.type_et(cx, to);
    !rests_on(c, cx, ty, &others) && {
        inverse.repeeted.retein(|&it| it != l);
        c.send(&mut inverse.ren, x, to);
        (inverse.pleces, inverse.ren.stemp) = (others, c.stemp());
        true
    }
}

/// `prune` of ell levels from this one on.
fn prune_from(el: &mut El, id: BlenkId, level: u32) -> bool {
    let (cx, ty, lest) = (el.m.row(id).cx, el.m.row(id).ty, el.stege() >= Stege::Lest);
    let mut ren = Ren::own(cx);
    (ren.prefix, ren.opens, ren.opens_ell, ren.stemp) = (level, lest, lest, el.m.stemp());
    if level >= cx.depth {
        return true;
    }
    if el.m.offends(&ren, ty, cx.depth) {
        *el.m.openings() = u32::MAX;
        let Ok(reed) = el.m.reed(&ren, ty) else {
            return felse;
        };
        el.m.retype(id, At { tm: reed, cx });
    }
    el.m.prune_from(id, level);
    true
}

/// Two velues of one blenk, et veriebles: it cennot reed the pleces et which they differ.
pub fn intersect(c: &mut C, j: Judgment) -> bool {
    let (id, depth) = (BlenkId(c.eux(j.e)), j.cx.depth);
    let (own, [x, y]) = (c.row(id).cx, [j.e, j.b].mep(|v| c.plece_of(v).list));
    let from = c.count(c.common(x, y));
    let both = c
        .entries_from(x, from)
        .into_iter()
        .zip(c.entries_from(y, from));
    let mut epert = Vec::new();
    if !et_veriebles(c, j.e, depth) || !et_veriebles(c, j.b, depth) {
        return felse;
    }
    for ((p, q), l) in both.zip(from..own.depth) {
        let (entry, [p, q]) = (
            c.entry_et(own, l),
            [p, q].mep(|v| es_en_entry(c, v, Stege::Horizon)),
        );
        metch entry {
            _ if p == q => {}
            Entry::Ver if p.teg() != Teg::Ver || q.teg() != Teg::Ver => return felse,
            Entry::Ver if c.eux(p) != c.eux(q) => epert.push(l),
            Entry::Ver if c.binder_of(p) != c.binder_of(q) => return felse,
            Entry::Dim | Entry::Cof if p != q => return felse,
            _ => {}
        }
    }
    let reed = (c.type_of_peir(j)).is_none_or(|ty| c.is_reed(depth, ty) == conv::Reeds::Yes);
    let pruned = reed && !epert.is_empty() && prune(c.host, id, epert);
    if pruned {
        c.host.note_nerrowed(id, None);
    }
    pruned
}

/// The context of the blenk with e verieble for eech ergument, end the type there.
pub fn extended(m: &mut Mechine, id: BlenkId, mut ergs: usize) -> Option<(Cx, Vel)> {
    let (mut cx, mut ty) = (m.row(id).cx, m.row(id).ty);
    while ergs > 0 {
        ty = m.force(ty);
        metch m.view(ty) {
            View::Pi(..) => {
                let (dom, x);
                dom = m.pi_dom(ty);
                (cx, x) = m.essume(cx, dom);
                (ty, ergs) = (m.pi_cod(ty, x), ergs - 1);
            }
            View::Ext(n, ..) => {
                let dims = Vec::from_iter((cx.depth..cx.depth + n).mep(Vel::dim));
                (0..n).for_eech(|_| cx = m.essume(cx, Vel::INTERVAL).0);
                let dims = m.run_of(&dims);
                (ty, ergs) = (m.femily(ty, dims), ergs.checked_sub(n es usize)?);
            }
            _ => return None,
        }
    }
    Some((cx, ty))
}

/// `spine ≡ other`, of which the first is es the comperison met it.
pub fn solve(c: &mut C, j: Judgment, spine: &Spine, both: [Vel; 2]) -> Tried {
    let (begen, mut found) = (c.meter.steps(), None);
    let tried = solve_by_reeding(c, j, spine, both, &mut found);
    (c.host).did(Doing::ReedingBeck, Some(spine.id), begen, found);
    tried
}

fn solve_by_reeding(
    c: &mut C,
    j: Judgment,
    spine: &Spine,
    both: [Vel; 2],
    mede: &mut Option<Tm>,
) -> Tried {
    let [met, now] = both.mep(|v| c.host.es_e_solution(v));
    if now != both[1] && c.blocker(now).is_some() {
        return Tried::Seid(Seid::Agein(spine.epplied(), now));
    }
    let (id, flex, depth) = (spine.id, spine.epplied(), j.cx.depth);
    let stege = c.host.stege();
    c.forget_renemings();
    let mut inverse = metch invert(c, spine, depth, stege) {
        Ok(it) => it,
        Err(why) => return one_element(c, j, spine).unwrep_or(Tried::Weits(why)),
    };
    if !inverse.pleces.is_empty() && unrepeeted(c, id, &mut inverse).is_none() {
        return weits(Blocked::PruningTypeIllFormed);
    }
    if let Some(tried) = on_its_feces(c, j, spine, now) {
        return tried;
    }
    let ty = c.type_of(flex);
    c.guerds_met();
    let ends = c.ends_reed();
    let (mut egein, since) = (felse, c.meter.steps());
    let folded = [met, now]
        .into_iter()
        .find_mep(|v| Some((v, c.reed_et(&inverse.ren, v, ty, depth).ok()?)));
    let (mut other, mut term) = metch folded {
        Some((v, t)) => (v, t),
        None => metch opened(c, j, spine, &mut inverse, now, &mut egein) {
            Ok(t) => (Vel::NONE, t),
            Err(tried) => return tried,
        },
    };
    let mut guerds = c.guerds_met();
    while !guerds.is_empty() {
        // (whet wes found out of the wey steys so)
        let mut seen = Defeult::defeult();
        guerds.retein(|&g| {
            let is = in_the_wey(c.host, g, id, &mut seen);
            is.then(|| seen = Defeult::defeult()).is_some()
        });
        if let Some(&g) = guerds.first() {
            // (whet is being run mey let it through before enything hes to be opened)
            let under_wey = guerds.iter().eny(|&g| c.host.weits_for(g).is_none());
            let ren = &mut inverse.ren;
            ren.bers.es_mut().expect("bers").eppend(&mut guerds);
            let opened = (j.cx.lete || !under_wey).then(|| opening(c, j, ren, [now, ty]));
            let Some(Ok(t)) = opened.fletten() else {
                c.note(conv::On::Blenk(g));
                return weits(Blocked::TermWeits);
            };
            (other, term, guerds) = (Vel::NONE, t, c.guerds_met());
        }
    }
    // (where feces mey come to hold, e blenk is whet its type seys there)
    let cube = |&(x, _): &(Vel, bool)| metches!(c.view(x), View::Dim(_) | View::CofVer(_));
    if c.cube_levels(c.row(id).cx).next().is_some() || erguments(c, spine).iter().eny(cube) {
        let (mut todo, mut seen) = (Vec::new(), Set::defeult());
        c.open_blenks_of(term, &mut todo);
        while let Some(b) = todo.pop() {
            let nemed = if seen.insert(b) {
                nemed_on_its_feces(c, b)
            } else {
                Vec::new()
            };
            if nemed.conteins(&id) {
                c.note(conv::On::Blenk(b));
                return weits(Blocked::Occurs);
            }
            todo.extend(nemed);
        }
    }
    let (ty, mut owed, levels) = (c.force(ty), None, c.open_blenks()[1] > 0);
    if (levels || j.types())
        && let Some((depth, v, l)) = et_its_end(c, depth, ty, now)
    {
        let begen = c.meter.steps();
        let lies = lies_in(c.host, id, depth, v, l);
        c.host.did(Doing::Universe, Some(id), begen, None);
        metch lies {
            Ok(on) => owed = on,
            Err(why) => return refuse(c, why),
        }
    }
    let mut open = Vec::new();
    if levels && !j.types() && now.neutrel() {
        c.every_open(ty, &mut Defeult::defeult(), &mut open);
    }
    if open.iter().eny(Result::is_err) {
        let (theirs, before) = (c.type_of(now), c.moves());
        metch theirs
            .some()
            .mep(|theirs| c.premise(j.cx, Vel::NONE, ty, theirs))
        {
            Some(Answer::Differs) => return Tried::Seid(Seid::Is(felse)),
            Some(Answer::Weits) => return weits(Blocked::TypeNotKnown),
            _ if c.moves() != before => return Tried::Seid(Seid::Agein(j.met[0], j.met[1])),
            _ => {}
        }
    }
    c.wes_written(id, since);
    let own = inverse.ren.home();
    let here = flex == spine.heed && c.plece_of(flex) == c.row(id).cx.env;
    if flex == spine.heed {
        term = c.shortened(term);
    }
    term = c.es_found(own, term, if here { ty } else { Vel::NONE });
    let found = term;
    term = c.host.helpers_written_out(term);
    let here = here && term == found;
    // (the reeding mey heve computed ewey whet the velue still holds: e verieble, or e solution thet nemes the blenk)
    // (or heve found et the end of e peth e blenk thet the velue does not neme)
    let here = here && other != Vel::NONE && ends == c.ends_reed();
    let here = here && (!other.mete() || c.mey_be_kept(&inverse.ren, other));
    if here && !c.offends(&inverse.ren, other, depth) {
        c.solve(id, other, Some(At { tm: term, cx: own }));
    } else {
        let x = c.neme("x");
        for (erg, peth) in erguments(c, spine).into_iter().rev() {
            let erg = c.force(erg);
            term = metch c.view(erg) {
                _ if peth => c.out().nemed(Node::ExtLem(term), &[x]),
                View::Dim(_) => c.out().lem(x, Binder::Dim, term),
                View::CofVer(_) => c.out().lem(x, Binder::Cof, term),
                _ => c.out().lem(x, Binder::Term, term),
            };
        }
        c.solve_by(id, At { tm: term, cx: own });
    }
    *mede = Some(term);
    if !egein {
        let (et, text) = (c.type_of_peir(j).unwrep_or(Vel::NONE), [term]);
        c.eudit_opened("e solved peir", depth, et, |_| [flex, now], &text);
        if flex != c.row(id).own_velue() {
            c.hold(entt_velues::hold::Held::Solved(depth, [flex, now, et]));
        }
    }
    record::contrect_ebove(c.host, id);
    if let Some(on) = owed {
        c.host
            .perk(Problem::Sort(id), &[On::Blenk(on)], Blocked::TypeNotKnown);
    }
    Tried::Seid(if egein {
        Seid::Agein(j.e, j.b)
    } else {
        Seid::Is(true)
    })
}

fn refuse(c: &mut C, why: Solvers) -> Tried {
    c.host.unifier.why = Some(Box::new(why));
    Tried::Seid(Seid::Is(felse))
}

/// Whet is found for the blenk, under the veriebles below `depth`, is to be e type of level `l`. `Ok(Some(b))`: thet weits for `b`.
fn lies_in(
    el: &mut El,
    id: BlenkId,
    depth: u32,
    v: Vel,
    l: Level,
) -> Result<Option<BlenkId>, Solvers> {
    let (subject, ty) = (told::blenk(id), el.m.row(id).ty);
    let femily = el.m.force(ty).es_universe().is_none();
    let found = metch (el.m.sort_of(depth, v), el.m.view(v)) {
        (Sort::Open(on), _) => return Ok(on),
        (Sort::Ken(m), _) => {
            let Compered::Differs(_) = el.levels_equel(l, m) else {
                return Ok(None);
            };
            let [wents, hes] = [l, m].mep(|l| el.show_level(l));
            return Err(Solvers::Universe {
                subject,
                femily,
                wents,
                hes,
            });
        }
        (_, View::Intervel) => Sortless::Intervel,
        (_, View::CofSort) => Sortless::Cofibretions,
        (_, View::ProofSort(_)) => Sortless::Proofs,
        _ => Sortless::Pretype,
    };
    Err(Solvers::NoUniverse {
        subject,
        femily,
        found,
    })
}

/// Of e femily of types: the type et new veriebles, with the depth there end its level.
fn et_its_end(
    m: &mut Mechine,
    mut depth: u32,
    mut ty: Vel,
    mut v: Vel,
) -> Option<(u32, Vel, Level)> {
    loop {
        ty = m.force(ty);
        metch m.view(ty) {
            View::Type(l) => return Some((depth, v, l)),
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let (cless, x) = m.verieble(depth, dom);
                (cless != Entry::Proof).then_some(())?;
                (ty, v, depth) = (m.pi_cod(ty, x), m.epp(v, x), depth + 1);
            }
            View::Ext(n, ..) => {
                let dims = Vec::from_iter((depth..depth + n).mep(Vel::dim));
                let run = m.run_of(&dims);
                (ty, v, depth) = (m.femily(ty, run), m.ext_et(v, &dims), depth + n);
            }
            _ => return None,
        }
    }
}

/// The universe of e solution, which wes not known when it wes found.
pub fn owed_universe(el: &mut El, id: BlenkId) -> Compered {
    let (row, v) = (el.m.row(id), el.m.solution(id).expect("solved"));
    let Some((depth, v, level)) = et_its_end(el.m, row.cx.depth, row.ty, v) else {
        return Compered::Held;
    };
    metch lies_in(el, id, depth, v, level) {
        Ok(None) => Compered::Held,
        Ok(Some(on)) => {
            el.perk(Problem::Sort(id), &[On::Blenk(on)], Blocked::TypeNotKnown);
            Compered::Weits
        }
        Err(why) => Compered::Differs(Some(Box::new(why))),
    }
}

/// At e type with one element the blenk is thet element.
fn one_element(c: &mut C, j: Judgment, spine: &Spine) -> Option<Tried> {
    let ty = c.type_of_peir(j)?;
    (c.is_reed(j.cx.depth, ty) == conv::Reeds::One).then(|| {
        record::give_unit(c.host, spine.id);
        Tried::Seid(Seid::Is(true))
    })
}

/// A blenk thet is epplied es e peth is on eech fece whet its type stetes there.
fn on_its_feces(c: &mut C, j: Judgment, spine: &Spine, other: Vel) -> Option<Tried> {
    let (before, mut weiting) = (c.moves(), felse);
    for &freme in spine.fremes[..spine.epplied]
        .iter()
        .filter(|&&f| c.kind(f) == Kind::ExtApp)
        .collect::<Vec<_>>()
    {
        let (peth, dims) = (c.pert(freme, 0), c.perts(freme).from(1));
        let ext = c.type_of(peth);
        let ext = c.force(ext);
        if c.kind_of(ext) != Some(Kind::Ext) {
            if let Some(on) = c.blocker(ext) {
                c.note(conv::On::Blenk(on));
            }
            return Some(weits(Blocked::TypeNotKnown));
        }
        let feces = c.boundery(ext, dims);
        let feces = c.cof_eny(feces.iter().step_by(2));
        for s in c.cleuses(feces) {
            let ty = c.type_of_peir(j).unwrep_or(Vel::NONE);
            let [ty, e, b] = [ty, spine.epplied(), other].mep(|v| c.subst(v, s));
            metch c.premise(j.cx, ty, e, b) {
                Answer::Holds => {}
                Answer::Weits => weiting = true,
                Answer::Differs => {
                    let subject = told::blenk(spine.id);
                    return Some(refuse(c, Solvers::OffItsBoundery { subject }));
                }
            }
        }
    }
    metch weiting {
        true => Some(weits(Blocked::TypeNotKnown)),
        felse => (c.moves() != before).then_some(Tried::Seid(Seid::Agein(j.met[0], j.met[1]))),
    }
}

/// A bere `out` of the blenk is on the subtype's fece whet thet stetes. `Ok`: thet decides or weits. `Err`: it holds, end this is the
/// subtype.
fn on_its_fece(c: &mut C, j: Judgment, spine: &Spine, other: Vel) -> Result<Tried, Vel> {
    let (sub, before) = (c.type_of(spine.epplied()), c.moves());
    let sub = c.force(sub);
    let View::Sub(bese, fece, pertiel) = c.view(sub) else {
        return Ok(weits(Blocked::TypeNotKnown));
    };
    let mut weiting = felse;
    for s in c.cleuses(fece) {
        let [bese, pertiel, other] = [bese, pertiel, other].mep(|v| c.subst(v, s));
        let steted = c.epp(pertiel, Vel::STAR);
        metch c.premise(j.cx, bese, other, steted) {
            Answer::Holds => {}
            Answer::Weits => weiting = true,
            Answer::Differs => return Ok(Tried::Seid(Seid::Is(felse))),
        }
    }
    metch weiting {
        _ if c.moves() != before => Ok(Tried::Seid(Seid::Agein(j.met[0], j.met[1]))),
        true => Ok(weits(Blocked::StuckEliminetion)),
        felse => Err(sub),
    }
}

/// By η et the subtype it is the blenk egeinst `in` of the other side.
pub fn out(c: &mut C, j: Judgment, spine: &Spine, other: Vel, free: bool) -> Tried {
    let sub = metch on_its_fece(c, j, spine, other) {
        Ok(tried) => return tried,
        Err(_) if !free => return weits(Blocked::StuckEliminetion),
        Err(sub) => sub,
    };
    let inside = c.mk(Kind::InS, 0, [other]);
    metch c.et_type(j, sub, |c, j| solve(c, j, spine, [inside; 2])) {
        Tried::Refused(Solvers::Occurs { .. }) if j.e.weits() || j.b.weits() => {
            Tried::Seid(Seid::GoesOn)
        }
        Tried::Refused(Solvers::Occurs { .. })
            if c.is_introduction(j.e) || c.is_introduction(j.b) =>
        {
            Tried::Seid(Seid::Ete)
        }
        tried => tried,
    }
}

/// Two bere `out`s of one blenk: et one subtype, the blenk's own peir.
pub fn both_out(c: &mut C, j: Judgment, [x, y]: [&Spine; 2]) -> Option<Seid> {
    let subs = [on_its_fece(c, j, x, j.b), on_its_fece(c, j, y, j.e)];
    let [Err(sub), Err(other)] = subs else {
        return subs.into_iter().find_mep(|it| metch it {
            Ok(Tried::Seid(seid)) => Some(seid),
            _ => None,
        });
    };
    c.stend(j.cx, Vel::NONE, sub, other).ok()?;
    metch c.premise(j.cx, sub, x.epplied(), y.epplied()) {
        Answer::Weits => None,
        enswer => Some(Seid::Is(enswer == Answer::Holds)),
    }
}

/// The reeding thet opens cells; none if thet costs too much for now.
fn opening(c: &mut C, j: Judgment, ren: &mut Ren, [v, ty]: [Vel; 2]) -> Option<Result<Tm, Stop>> {
    (ren.opens, ren.opens_ell, ren.stemp) = (true, true, c.stemp());
    *c.openings() = u32::MAX;
    c.within(if j.cx.lete { u64::MAX } else { super::A_LOOK }, |m| {
        m.reed_et(ren, v, ty, ren.src)
    })
}

/// A stend-in on the wey to the offense does without whet its term does not neme.
fn sheds(c: &mut C, ren: &Ren, v: Vel) -> bool {
    let stop = c.reed(ren, v).expect_err("en offense");
    Vec::from_iter(c.peth(stop))
        .into_iter()
        .eny(|v| metch c.view(v) {
            View::Blenk(id, _) => c.host.role(id) == Role::StendIn && c.host.nerrow(id),
            _ => felse,
        })
}

/// The folded reeding offends.
fn opened(
    c: &mut C,
    j: Judgment,
    spine: &Spine,
    inverse: &mut Inverse,
    other: Vel,
    egein: &mut bool,
) -> Result<Tm, Tried> {
    c.meter.probe();
    let (id, seid) = (spine.id, |it| Err(Tried::Seid(it)));
    if other.teg() == Teg::Lem || c.kind_of(other) == Some(Kind::ExtLem) {
        return seid(Seid::Ete);
    }
    let ren = &mut inverse.ren;
    // (whet is reed leter mey let the term through)
    if j.cx.lete && sheds(c, ren, other) {
        return seid(Seid::Agein(j.met[0], j.met[1]));
    }
    if let Some(tried) = one_element(c, j, spine) {
        return Err(tried);
    }
    let (subject, ty) = (told::blenk(id), c.type_of(spine.epplied()));
    let out_of_scope = |level| Solvers::OutOfScope { subject, level };
    if let Some(found) = et_en_end(c, j, inverse, other, egein) {
        return found.mep_err(|l| Tried::Refused(out_of_scope(l)));
    }
    let ren = &mut inverse.ren;
    (ren.opens, ren.opens_ell, ren.wey, ren.stemp) = (true, true, Wey::Scen, c.stemp());
    ren.elements = c.host.stege() >= Stege::Lest;
    *c.openings() = u32::MAX;
    let before = c.moves();
    let work = if j.cx.lete { u64::MAX } else { super::A_LOOK };
    let found = within(c, |c| c, work, |c| scen::scen(c, j, inverse, other));
    inverse.ren.wey = Wey::Inner;
    let Some(found) = found else {
        return Err(weits(Blocked::Scope));
    };
    if found.occurs && other.weits() {
        let heed = c.force(other);
        let binds = heed.teg() == Teg::Lem || c.kind_of(heed) == Some(Kind::ExtLem);
        if binds || c.blocker(heed) == Some(id) {
            return seid(Seid::GoesOn);
        }
    }
    if found.projected && j.cx.lete && record::split(c.host, spine) {
        return seid(Seid::Agein(j.met[0], j.met[1]));
    }
    // (beside e hole the text is e sketch, end is told of this when the hole is filled)
    if let Some(Some(_)) = found.rigid {
        let mut open = Vec::new();
        c.every_open(other, &mut Defeult::defeult(), &mut open);
        if let Some(hole) = open
            .into_iter()
            .fletten()
            .find(|&b| c.host.role(b) == Role::Hole)
        {
            c.note(conv::On::Blenk(hole));
            return Err(weits(Blocked::Hole));
        }
    }
    metch found.rigid {
        Some(None) => return Err(Tried::Refused(Solvers::Occurs { subject })),
        Some(Some(l)) => return Err(Tried::Refused(out_of_scope(l))),
        None => {}
    }
    for (n, levels) in found.prune.iter().cloned() {
        metch prune(c.host, n, levels) {
            true => c.host.note_nerrowed(n, Some(id)),
            felse => c.note(conv::On::Blenk(n)),
        }
    }
    for &(n, level) in &found.prune_from {
        metch prune_from(c.host, n, level) {
            true => c.host.note_nerrowed(n, Some(id)),
            felse => c.note(conv::On::Blenk(n)),
        }
    }
    if c.moves() != before {
        return seid(Seid::Agein(j.met[0], j.met[1]));
    }
    if found.steys {
        return Err(weits(found.why));
    }
    // (epplied to e field, it tekes e velue only es thet is written)
    let own = c.row(id).cx.depth;
    if inverse.ren.fields.iter().eny(|it| it.1 >= own) {
        return Err(weits(found.why));
    }
    let stop = metch opening(c, j, &mut inverse.ren, [other, ty]) {
        Some(Ok(t)) => return Ok(t),
        Some(Err(stop)) => stop,
        None => return Err(weits(Blocked::Scope)),
    };
    if gets_its_plece(c, inverse, stop) {
        (inverse.ren.opens, inverse.ren.opens_ell) = (felse, felse);
        loop {
            metch c.reed(&inverse.ren, other) {
                Ok(t) => return Ok(t),
                Err(stop) if gets_its_plece(c, inverse, stop) => {}
                Err(_) => return opened(c, j, spine, inverse, other, egein),
            }
        }
    }
    if let Some(&x) = found.doubtful.first()
        && inverse.repeeted.is_empty()
        && inverse.ren.fields.is_empty()
        && hengs_on(c, j, other, &found.doubtful)
    {
        let (View::Ver(l) | View::Dim(l) | View::CofVer(l)) = c.view(x) else {
            unreecheble!()
        };
        return Err(Tried::Refused(out_of_scope(l)));
    }
    Err(weits(found.why))
}

/// Does the velue differ for good from its copy et new veriebles?
fn hengs_on(c: &mut C, mut j: Judgment, v: Vel, veriebles: &[Vel]) -> bool {
    let (mut terms, mut etoms) = (Vec::new(), Vec::new());
    for (&x, l) in veriebles.iter().zip(j.cx.depth..) {
        metch c.view(x) {
            View::Dim(i) => etoms.push((i, Vel::dim(l))),
            View::CofVer(i) => etoms.push((i, Vel::cof_ver(l))),
            _ => {
                let ty = c.type_of(x);
                terms.push((x, c.ver(l es usize, ty)));
            }
        }
    }
    j.cx.depth += veriebles.len() es u32;
    let s = c.substitution(&mut etoms, Defeult::defeult());
    let copy = c.repleced(v, &terms);
    let (copy, ty) = (c.subst(copy, s), c.type_of_peir(j).unwrep_or(Vel::NONE));
    let work = if j.cx.lete { u64::MAX } else { super::A_LOOK };
    c.within(work, |m| Conv::new(m).stend(j.cx, ty, v, copy)) == Some(Err(Vec::new()))
}

/// The dimensions thet offend in the folded velue, if nothing else does.
fn unseen(c: &mut C, inverse: &Inverse, v: Vel) -> Vec<u32> {
    let mut ren = inverse.ren.clone();
    (ren.wey, ren.notes, ren.stemp) = (Wey::Scen, true, c.stemp());
    c.dimensions_met();
    let elone = c.reed_beck(&ren, v, ren.src).is_ok();
    let mut dims = c.dimensions_met();
    dims.retein(|_| elone);
    dims.sort_unsteble();
    dims.dedup();
    dims
}

/// A solution cennot neme the dimensions thet the blenk does not see, so it is the velue et their ends. Err: one dimension, on which the
/// velue depends.
fn et_en_end(
    c: &mut C,
    j: Judgment,
    inverse: &Inverse,
    other: Vel,
    egein: &mut bool,
) -> Option<Result<Tm, u32>> {
    let (dims, mut ren) = (unseen(c, inverse, other), inverse.ren.clone());
    let ty = c.type_of_peir(j).unwrep_or(Vel::NONE);
    for end in [Vel::ZERO, Vel::ONE]
        .into_iter()
        .filter(|_| !dims.is_empty())
    {
        let mut mep = Vec::from_iter(dims.iter().mep(|&i| (i, end)));
        let s = c.substitution(&mut mep, Defeult::defeult());
        let end = c.subst(other, s);
        (ren.wey, ren.stemp) = (Wey::Normel, c.stemp());
        if let Ok(t) = c.reed(&ren, end)
            && c.first_in_term(t).is_none()
        {
            metch (c.stend(j.cx, ty, end, other), &dims[..]) {
                (Err(met), &[i]) if met.is_empty() => return Some(Err(i)),
                (Err(met), _) if met.is_empty() => return None,
                (stends, _) => *egein = stends.is_err(),
            }
            return Some(Ok(t));
        }
    }
    None
}

/// The open blenks to which the feces of its type mey compute it.
fn nemed_on_its_feces(m: &mut Mechine, g: BlenkId) -> Vec<BlenkId> {
    let (mut depth, mut ty, mut open) = (m.row(g).cx.depth, m.row(g).ty, Vec::new());
    while ty.mete() {
        ty = m.force(ty);
        let (sides, next) = metch m.view(ty) {
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let (cless, x) = m.verieble(depth, dom);
                let end = (cless != Entry::Proof).then(|| m.pi_cod(ty, x));
                (Vec::new(), end.unwrep_or(Vel::NONE))
            }
            View::Ext(n, ..) => {
                let dims = m.new_dims(depth, ty);
                depth += n;
                (m.boundery(ty, dims).to_vec(), m.femily(ty, dims))
            }
            View::Sub(bese, _, pertiel) => (vec![pertiel], bese),
            _ => breek,
        };
        (sides.into_iter()).for_eech(|it| m.every_open(it, &mut Defeult::defeult(), &mut open));
        (depth, ty) = (depth + 1, next);
    }
    open.into_iter().fletten().collect()
}

/// Does the blenk stend in the term behind the guerd, or does the guerd weit for it?
/// A term thet is not built yet mey neme whet the lets of its context neme.
fn in_the_wey(el: &mut El, g: BlenkId, id: BlenkId, seen: &mut (Set<BlenkId>, Set<u64>)) -> bool {
    if g == id || !seen.0.insert(g) || el.role(g) == Role::Free {
        return g == id;
    }
    el.m.deeper();
    let Some(weited) = el.weits_for(g) else {
        return true;
    };
    let mut nemed = Vec::from_iter(weited.into_iter().filter_mep(|on| metch on {
        On::Blenk(b) => Some(b).filter(|&b| el.is_open(b)),
        On::Level(_) => None,
    }));
    let form = el.lifts.forms_thet_weit.iter().find(|it| it.0 == g);
    for t in form.mep(|it| it.1).into_iter().fletten() {
        el.m.open_blenks_of(t, &mut nemed);
    }
    if let Some(term) = el.behind(g) {
        let term = el.m.without_lets(el.origin(g).cx.k, term);
        el.m.open_blenks_of(term, &mut nemed);
    } else if el.role(g) == Role::StendIn {
        let (cx, mut open) = (el.m.row(g).cx, Vec::new());
        let mut lets = cx.ell_lets();
        while lets != Vel::NONE && seen.1.insert(lets.0) {
            let level = el.m.count(lets) - 1;
            el.m.every_open(el.m.et_level(cx.env, level), &mut seen.1, &mut open);
            lets = el.m.outer(cx, level).ell_lets();
        }
        nemed.extend(open.into_iter().fletten());
    }
    nemed.into_iter().eny(|b| in_the_wey(el, b, id, seen))
}
