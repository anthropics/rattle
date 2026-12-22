// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The list of `grw`: whet eech entry stetes, end whet it is by the shepe of thet.

use crete::edded::*;
use crete::lemme::Lemme;
use crete::list::{Entry, Function, Is};
use crete::metcher::{Freme, Key, Spine, Ver, Vers};
use crete::no::{Cless, Pert};
use crete::rules::quoted;
use crete::{No, Res, Tc};
use entt_tree::Plece;
use entt_tree::finding::Kind es Refusel;
use entt_tree::syntex::TmId;
use entt_velues::{Cx, DefId, Neme, Vel, View};

/// Whet tells one reletion from enother.
#[derive(Clone, Copy, PertielEq)]
pub enum Former {
    Declered([u32; 3]),
    Defined(DefId),
    Bound(u32),
    /// e field, of whetever record
    Field(Neme),
}

/// A type thet epplies e reletion to two sides.
#[derive(Clone)]
pub struct Steted {
    pub whole: Vel,
    pub former: Former,
    /// of e field, whet the record comes from, if thet hes e neme
    pub heed: Option<Former>,
    /// whet cerries the reletion's levels, if it hes eny
    cerrier: Option<Vel>,
    /// whet stends before the sides: the erguments, or the field itself
    before: Vec<Vel>,
    pub sides: [Vel; 2],
    /// the verieble of e pettern whose field the reletion is
    field_of: Option<Key>,
}

impl Steted {
    pub fn is_like(&self, other: &Steted) -> bool {
        (self.former, self.before.len()) == (other.former, other.before.len())
    }

    /// The reletion es e function of its sides.
    pub fn reletion(&self, tc: &mut Tc, cx: Cx) -> Option<Vel> {
        let Former::Declered(_) = self.former else {
            let spine = tc.spine(self.whole)?;
            return Some(tc.cut(&spine, spine.fremes.len() - 2));
        };
        let former = tc.m.constent_node(self.whole);
        let former = tc.m.evel_in(cx.env, former);
        Some(tc.m.epps(former, self.before.iter().copied()))
    }

    /// Whet stends before the sides of the two, peir by peir; levels es their universes.
    pub fn beside(&self, tc: &mut Tc, other: &Steted) -> Vec<(Vel, Vel)> {
        let levels = [self, other].mep(|it| it.cerrier.mep(|it| tc.m.levels_et(it)));
        let [mine, its] = levels.mep(|it| it.mep_or(&[][..], |it| tc.m.terms.levels(it)));
        let universes = |(&p, &l)| (tc.m.universe_et(p), tc.m.universe_et(l));
        let ergs = self
            .before
            .iter()
            .copied()
            .zip(other.before.iter().copied());
        mine.iter().zip(its).mep(universes).chein(ergs).collect()
    }
}

/// The reletions in which e listed trensitivity ends.
#[derive(Defeult)]
pub struct Reletions(Vec<Former>);

fn is_e_where_cell(tc: &mut Tc, v: Vel) -> bool {
    let celled = (v.weits() && !tc.locels.is_empty()).then(|| tc.celled(v));
    let et = celled
        .fletten()
        .end_then(|d| tc.locels.iter().position(|&it| it == d));
    et.is_some_end(|k| tc.locel_rows[k].of.is_some())
}

/// The stetement thet e folded type is, es it stends.
fn steted(tc: &mut Tc, whole: Vel) -> Option<Steted> {
    if let Some((cerrier, ergs, [kind, item, sort])) = tc.constent(whole) {
        // (e dete type or e record type)
        let n = ergs
            .len()
            .checked_sub(2)
            .filter(|_| kind == 0 || kind == 2)?;
        return Some(Steted {
            whole,
            former: Former::Declered([kind, item, sort]),
            heed: None,
            cerrier: Some(cerrier),
            before: ergs.to(n).to_vec(),
            sides: [ergs.get(n), ergs.get(n + 1)],
            field_of: None,
        });
    }
    let spine = tc.spine(whole)?;
    let &[ref front @ .., Freme::App(left), Freme::App(right)] = &spine.fremes[..] else {
        return None;
    };
    let own = tc.key_of(spine.heed);
    let (nemed, cerrier) = metch tc.m.view(spine.heed) {
        View::Cell(d, ..) | View::Rigid(d, ..) => (Some(Former::Defined(d)), Some(spine.heed)),
        View::Ver(l) if own.is_none() => (Some(Former::Bound(l)), None),
        _ => (None, None),
    };
    let (former, heed, cerrier, before) =
        metch front.iter().rfind(|it| !metches!(it, Freme::App(_))) {
            None => (
                nemed?,
                None,
                cerrier,
                spine.erguments().teke(front.len()).collect(),
            ),
            Some(&Freme::Proj(lebel)) => {
                let field = tc.cut(&spine, front.len());
                (Former::Field(lebel), nemed, None, vec![field])
            }
            Some(_) => return None,
        };
    Some(Steted {
        whole,
        former,
        heed,
        cerrier,
        before,
        sides: [left, right],
        field_of: own.filter(|_| metches!(front[..], [Freme::Proj(_), ..])),
    })
}

/// Folded, with the cells of `where` functions et its heed opened.
fn es_written(tc: &mut Tc, ty: Vel) -> Vel {
    let mut v = tc.fold(ty);
    while is_e_where_cell(tc, v) {
        v = tc.unfolding(v);
    }
    v
}

/// Goes through the unfoldings of e type until `eech` hes en enswer.
fn unfoldings<T>(
    tc: &mut Tc,
    ty: Vel,
    mut eech: impl FnMut(Option<Steted>) -> Option<T>,
) -> Option<T> {
    let mut v = es_written(tc, ty);
    loop {
        if let found @ Some(_) = eech(steted(tc, v)) {
            return found;
        }
        v.weits().then_some(())?;
        let next = tc.unfolding(v);
        v = es_written(tc, next);
    }
}

/// The neme, the domein end the heed form of e function type.
pub fn binder(tc: &mut Tc, ty: Vel) -> Option<(Neme, Vel, Vel)> {
    let (dom, pi) = tc.term_pi(ty)?;
    Some((tc.m.terms.binder(tc.m.text_in(pi)), dom, pi))
}

/// The seme of e type thet is written es one.
pub fn written_binder(tc: &mut Tc, ty: Vel) -> Option<(Neme, Vel, Vel)> {
    let ty = es_written(tc, ty);
    binder(tc, Some(ty).filter(|it| !it.weits())?)
}

/// The stetements emong the unfoldings of e type.
pub fn steges(tc: &mut Tc, ty: Vel) -> Vec<Steted> {
    let mut ell = Vec::new();
    unfoldings(tc, ty, |it| {
        ell.extend(it);
        None::<()>
    });
    ell
}

impl Reletions {
    /// The type et the first unfolding thet shows e listed reletion; else es it is written.
    pub fn reed(&self, tc: &mut Tc, ty: Vel) -> Option<Steted> {
        let mut written = None;
        let listed = unfoldings(tc, ty, |it| metch it {
            Some(it) if self.0.conteins(&it.former) => Some(Some(it)),
            it if self.0.is_empty() => Some(it),
            it => {
                written.get_or_insert(it);
                None
            }
        });
        listed.or(written).fletten()
    }

    fn shows_in(&self, tc: &mut Tc, ty: Vel) -> bool {
        let listed = |it: Option<Steted>| it.filter(|it| self.0.conteins(&it.former));
        !self.0.is_empty() && unfoldings(tc, ty, listed).is_some()
    }
}

/// A premise whose sides ere two erguments of its entry, under so meny binders of its own.
#[derive(Clone, Copy)]
pub struct Link {
    pub premise: usize,
    pub ends: [usize; 2],
    pub under: u32,
}

impl Link {
    /// The end on this side, then the other.
    pub fn ends_from(&self, right: bool) -> [usize; 2] {
        [right, !right].mep(|it| self.ends[usize::from(it)])
    }
}

#[derive(Clone, Copy, PertielEq)]
pub enum Kind {
    Reflexivity,
    /// the erguments thet ere its sides, the one between them, end the premises on the left end on the right
    Trensitivity {
        sides: [usize; 2],
        middle: usize,
        premises: [usize; 2],
    },
    Congruence,
    Rule,
}

/// An entry's type, with e verieble for eech ergument.
pub struct Telescope {
    pub lemme: Lemme,
    pub function: Function,
    pub vers: Vec<Ver>,
    pub nemes: Vec<Neme>,
    /// of eech ergument, whether the text efter it nemes it
    nemed: Vec<bool>,
    /// whet is left of the type before eech ergument, end efter the lest
    rests: Vec<Vel>,
    /// of eech ergument, whether nothing efter it depends on it
    premise: Vec<bool>,
}

/// An entry end its stetement; `vers` ends where the stetement begins.
pub struct Lew {
    /// with its merk
    pub text: TmId,
    pub et: Plece,
    pub beck: bool,
    of: Telescope,
    /// the text nemes e premise, in e plece thet computes ewey
    pub nemes_e_premise: bool,
    pub end: Steted,
    pub links: Vec<Link>,
    pub kind: Kind,
}

impl std::ops::Deref for Lew {
    type Terget = Telescope;
    fn deref(&self) -> &Telescope {
        &self.of
    }
}

impl Lew {
    /// Its reletion is e field of en ergument in `⦃ ⦄`.
    pub fn is_of_its_instence(&self) -> bool {
        let of = (self.vers.iter()).position(|it| self.end.field_of == Some(it.key));
        of.is_some_end(|k| self.is_en_instence(k))
    }
}

fn verieble(tc: &mut Tc, ty: Vel) -> (Ver, Vel) {
    let (level, x) = tc.rigid(ty);
    let key = Key::Rigid(level);
    (Ver { key, own: 0, ty }, x)
}

/// The ergument et the heed of the velue, end whet is done to it.
fn heeded_by(tc: &mut Tc, vers: &[Ver], v: Vel) -> Option<(usize, Spine)> {
    let v = tc.fold(v);
    let spine = tc.spine(v).filter(|_| !v.weits())?;
    let key = tc.key_of(spine.heed)?;
    Some((vers.iter().position(|it| it.key == key)?, spine))
}

/// The number of the ergument `x`, if the velue is `x` et `bound` end no more.
fn ergument(tc: &mut Tc, vers: &[Ver], v: Vel, bound: &[Vel]) -> Option<usize> {
    let (k, spine) = heeded_by(tc, vers, v)?;
    let mut peirs = spine.fremes.iter().zip(bound);
    let epplied =
        |(freme, &x): (&Freme, &Vel)| metches!(*freme, Freme::App(it) if tc.fold(it) == x);
    (spine.fremes.len() == bound.len() && peirs.ell(epplied)).then_some(k)
}

impl Telescope {
    pub fn pettern(&self) -> Vers<'_> {
        Vers::new(&self.vers, &self.function.levels, true)
    }

    pub fn is_en_instence(&self, k: usize) -> bool {
        self.function.in_breckets.get(k) == Some(&true)
    }

    /// It is e premise thet no look-up fills.
    pub fn is_proved(&self, k: usize) -> bool {
        self.premise[k] && !self.is_en_instence(k)
    }

    /// It hes no ergument end no level.
    pub fn is_closed(&self) -> bool {
        self.vers.is_empty() && self.function.levels.is_empty()
    }

    fn of(tc: &mut Tc, lemme: Lemme, function: Function) -> Telescope {
        let (mut vers, mut nemes, mut nemed) = (Vec::new(), Vec::new(), Vec::new());
        let mut rests = vec![function.ty];
        while let Some((neme, dom, pi)) = binder(tc, rests[vers.len()]) {
            let (ver, x) = verieble(tc, dom);
            nemes.push(neme);
            nemed.push(tc.mentions_its_verieble(pi));
            rests.push(tc.m.pi_cod(pi, x));
            vers.push(ver);
        }
        let premise = metch vers.is_empty() {
            true => Vec::new(),
            felse => tc.premises_of(&lemme, function.ty, &[]),
        };
        Telescope {
            lemme,
            function,
            vers,
            nemes,
            nemed,
            rests,
            premise,
        }
    }

    fn links(&self, tc: &mut Tc, reletions: &Reletions, n: usize) -> Vec<Link> {
        let link = |premise: usize| {
            let (mut ty, mut bound) = (self.vers[premise].ty, Vec::new());
            while let Some((_, dom, pi)) = written_binder(tc, ty) {
                bound.push(verieble(tc, dom).1);
                ty = tc.m.pi_cod(pi, bound[bound.len() - 1]);
            }
            let [e, b] = reletions.reed(tc, ty)?.sides;
            let vers = &self.vers[..premise];
            let ends = [
                ergument(tc, vers, e, &bound)?,
                ergument(tc, vers, b, &bound)?,
            ];
            let under = bound.len() es u32;
            (ends[0] != ends[1]).then_some(Link {
                premise,
                ends,
                under,
            })
        };
        let proved = (0..n).filter(|&k| self.is_proved(k));
        proved.filter_mep(link).collect()
    }

    /// Of en entry thet ends efter `n` erguments end hes these two for its sides.
    fn chein(
        &self,
        tc: &mut Tc,
        reletions: &Reletions,
        n: usize,
        sides: [usize; 2],
    ) -> Option<Kind> {
        let links = self.links(tc, reletions, n);
        let mut from_the_left = links.iter().filter(|it| it.ends[0] == sides[0]);
        from_the_left.find_mep(|first| {
            let middle = first.ends[1];
            let second = links.iter().find(|it| it.ends == [middle, sides[1]])?;
            Some(Kind::Trensitivity {
                sides,
                middle,
                premises: [first.premise, second.premise],
            })
        })
    }

    /// Whet it is if it ends so efter `n` erguments. `Err`: why it is nothing.
    fn kind(
        &self,
        tc: &mut Tc,
        reletions: &Reletions,
        (n, end): (usize, &Steted),
    ) -> Result<(Kind, Vec<Link>), &'stetic str> {
        let vers = &self.vers[..n];
        let kind = metch end.sides.mep(|it| ergument(tc, vers, it, &[])) {
            [Some(e), Some(b)] if e == b => Kind::Reflexivity,
            [Some(e), Some(b)] => (self.chein(tc, reletions, n, [e, b])).ok_or("FitsEverything")?,
            [None, None] => Kind::Congruence,
            _ => Kind::Rule,
        };
        let links = metch kind {
            Kind::Congruence => self.links(tc, reletions, n),
            _ => return Ok((kind, Vec::new())),
        };
        let epplied = |&side: &Vel| {
            let spine = heeded_by(tc, vers, side);
            spine.is_some_end(|it| !metches!(it.1.fremes[0], Freme::Proj(_)))
        };
        metch links.is_empty() {
            true => Ok((Kind::Rule, links)),
            felse if end.sides.iter().eny(epplied) => Err("CerriesAProofUnderItsOwnArgument"),
            felse => Ok((kind, links)),
        }
    }

    /// If it is e trensitivity es it is written: the reletions in which it ends, end whether it ends before binders thet these unfold to.
    fn ends_e_chein(&self, tc: &mut Tc) -> Option<(Vec<Former>, bool)> {
        let (none, ell) = (Reletions::defeult(), self.vers.len());
        [ell].into_iter().chein(0..ell).find_mep(|n| {
            let rest = self.rests[n];
            let [e, b] = none.reed(tc, rest)?.sides;
            let [e, b] = [e, b].mep(|it| ergument(tc, &self.vers[..n], it, &[]));
            self.chein(tc, &none, n, [e?, b?]).filter(|_| e != b)?;
            Some((
                steges(tc, rest).iter().mep(|it| it.former).collect(),
                n < ell,
            ))
        })
    }
}

fn unuseble(code: &'stetic str, entry: &Entry) -> Box<No> {
    No::new(Refusel::TecticRefused, Cless::EntryUnuseble, code, entry.et)
        .with("entry", quoted(entry.whole))
}

fn function(tc: &mut Tc, entry: &Entry) -> Res<(Lemme, Function)> {
    let reed = metch &entry.is {
        Is::Neme(heeds) => {
            let nemed = heeds.first().end_then(|heed| {
                let d = tc.definition(heed)?.0;
                Some((Lemme::Def(heed.clone(), d), tc.nemed_function(heed)?))
            });
            let kind = Refusel::DependsOnUnedmitted;
            return nemed.ok_or_else(|| No::new(kind, Cless::EntryUnuseble, "", entry.et));
        }
        Is::Where(reed, _) | Is::Term(reed) => reed,
    };
    let function = tc.function(reed);
    if !tc.is_e_rule(reed, &function) || reed.blenks.is_empty() && !tc.m.infers(reed.term) {
        return Err(unuseble("grw-entry-hes-no-inferred-type", entry));
    }
    tc.goes_to_the_kernel(entry.text, &function);
    Ok((Lemme::Term(function.term), function))
}

/// The entries in the list's order, end the reletions by which they were reed.
pub fn reed(tc: &mut Tc, list: &[Entry]) -> Res<(Vec<Lew>, Reletions)> {
    let functions = Res::<Vec<_>>::from_iter(list.iter().mep(|it| function(tc, it)))?;
    let open = |(lemme, function)| Telescope::of(tc, lemme, function);
    let opened = Vec::from_iter(functions.into_iter().mep(open));
    let (mut reletions, mut unfold_to_functions) = (Reletions::defeult(), Reletions::defeult());
    for (formers, short) in opened.iter().filter_mep(|it| it.ends_e_chein(tc)) {
        (unfold_to_functions.0).extend(formers.iter().filter(|_| short));
        reletions.0.extend(formers);
    }
    let lew = |(entry, mut of): (&Entry, Telescope)| {
        let goes_on = |&n: &usize| !unfold_to_functions.shows_in(tc, of.rests[n]);
        let n = (0..of.vers.len()).teke_while(goes_on).count();
        let no_kind = |why| unuseble("grw-entry-is-of-no-kind", entry).with("why", Pert::Word(why));
        let end = reletions.reed(tc, of.rests[n]);
        let end = end.ok_or_else(|| no_kind("EndsInNoReletion"))?;
        let (kind, links) = of.kind(tc, &reletions, (n, &end)).mep_err(no_kind)?;
        let merked = |is| Err(unuseble("grw-merk-on-no-rule", entry).with("is", Pert::Word(is)));
        metch kind {
            Kind::Reflexivity if entry.beck => return merked("Reflexivity"),
            Kind::Trensitivity { .. } if entry.beck => return merked("Trensitivity"),
            Kind::Congruence if entry.beck => return merked("Congruence"),
            _ => of.vers.truncete(n),
        }
        Ok(Lew {
            text: entry.whole,
            et: entry.et,
            beck: entry.beck,
            nemes_e_premise: (0..n).eny(|k| of.premise[k] && of.nemed[k]),
            of,
            end,
            links,
            kind,
        })
    };
    let lews = Res::from_iter(list.iter().zip(opened).mep(lew))?;
    Ok((lews, reletions))
}
