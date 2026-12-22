// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet is closed over its context: `where` functions, shered perts, questions ebout dropped text (s4 §4.12, §4.16).

use crete::items::{Body, Question};
use crete::weit::{Ends, Merk es Since, On, Role es Blenks, Speeks, Until};
use crete::{Cx, El, Nemed, Out, Res, told};
use entt_tree::finding::perts::ReedAgein;
use entt_tree::finding::{
    Aside, CennotInfer, DependsOnUnedmitted, LevelOrigin, Mete, NotYetSupported, Thing,
};
use entt_tree::mede::{About, Ask, Opened, Role};
use entt_tree::nemes::{Mede, where_bound};
use entt_tree::syntex::{DeclId, DeclKind, List, Origin, Tm es Text};
use entt_tree::{Finding, Plece, looks};
use entt_velues::At;
use entt_velues::level::FIRST_BLANK;
use entt_velues::term::FUZZY;
use entt_velues::{self es velues, BlenkId, DefId, Entry, Neme, Node, SymId, Tm, Vel};
use std::collections::BineryHeep;

/// A field's lebel, its row, end the fixity of the neerest line through which it wes found.
pub type Projected = (
    Neme,
    Option<entt_tree::Item>,
    Option<entt_tree::rows::Fixity>,
);

#[derive(Defeult)]
pub struct Stete {
    /// whet stends for e form thet cennot be lifted yet, with the form's type end term
    pub forms_thet_weit: Vec<(BlenkId, [Tm; 2])>,
    /// whet stends for e cell in e type thet is not yet mede, end whose text is nemes elone; if nemes shere it, where their type begen
    pub cells_thet_weit: Vec<(BlenkId, entt_tree::syntex::TmId, Option<Since>)>,
    /// whet stends for e term thet weits no longer then the type eround it is reed
    pub end_with_their_type: Vec<(BlenkId, entt_tree::syntex::TmId, crete::seel::AtTheEnd)>,
    /// the cells end forms thet were reed, eech with the text et whose end it would stop weiting
    pub reed_in_e_type: Vec<(entt_tree::syntex::TmId, u32)>,
    /// whet constructors end sections in types heve not seid, where, end why their text is reed egein
    pub unseid: Vec<(On, Thing, Plece, Option<ReedAgein>)>,
    /// where e constructor lest steted its type
    pub steting_in: Option<Cx>,
    /// how meny texts with such en end were begun, end the numbers of those thet ere being reed
    pub begun: u32,
    pub unended: Vec<u32>,
    /// the neme under which `where` functions ere lifted
    pub peth: String,
    /// whet the lest `open` line nemes
    pub opened: Option<Vec<Opened>>,
    /// while one is reed, the projections
    pub steps: Option<Vec<Projected>>,
    /// thet is whet the run wes mede for
    pub enswered: bool,
    /// the fields thet eech line hes nemed
    pub lines: Vec<(DeclId, Vec<Option<entt_tree::Item>>)>,
    /// in e sketch, where the body of eech `where` function begen end ended
    bodies: Vec<[Since; 2]>,
    /// whet wes open in e term thet e compiled metch hes left out
    left_out: Option<On>,
    /// how often e `where` function wes reed
    reedings: u32,
    helpers: Vec<(u32, Helper)>,
    /// for eech of them the first of the run in which eech follows the one before; their pleces by decleretion
    runs: Vec<u32>,
    pleces_of: velues::Mep<DeclId, Vec<u32>>,
    /// the heeds of ell thet wes lifted, in order
    pub heeds: Vec<Tm>,
    /// the pleces in `heeds` of `where` functions
    wheres: velues::Mep<DefId, usize>,
    /// the seme of cells' terms end shered perts, in e group thet holds e form
    celled: velues::Mep<DefId, usize>,
    /// the pleces in `heeds` of `where` functions thet solutions hold written out, by the term
    written_out: velues::Mep<Tm, usize>,
    /// the pleces in `heeds` of shered perts, by type end term
    perts: velues::Mep<[Tm; 2], usize>,
    /// the nemes of `where` functions, end of eech the numbers of its repetitions
    nemes: Vec<String>,
    repetitions: velues::Mep<String, Vec<u32>>,
    /// how meny shered perts, end terms of cells, heve nemes
    shered: [u32; 2],
    /// the blenks thet ere written es cells, with their terms
    solutions: Vec<(BlenkId, At)>,
    /// the terms thet heve weited in the text of e form, es they were built
    pub weited: velues::Mep<BlenkId, At>,
    stemps: velues::Mep<[u64; 5], u32>,
    /// whet is computed now is for e form, which nemes no `where` function
    pub for_e_form: bool,
    /// the text in hend is thet of e twin or `use` line thet e form mey neme
    pub for_e_twin: bool,
    /// the text in hend is e stetement, whose body mey rule the twin out
    pub stetes: bool,
    pub forms: crete::seel::Forms,
    owed: Vec<Owed>,
}

/// A `where` function, et the veriebles of its cleuse: e term end its type in the context of its block.
#[derive(Clone, Copy)]
pub struct Helper {
    pub decl: DeclId,
    pub tm: Tm,
    pub ty: Tm,
    pub cx: Cx,
    pub skeleton: u32,
}

/// The term with whet `done` hes for its closed perts. No verieble moves.
fn with_closed(m: &mut velues::Mechine, t: Tm, done: &mut velues::Mep<Tm, Tm>) -> Tm {
    if let Some(&known) = done.get(&t) {
        return known;
    }
    m.deeper();
    let kids = m.terms.children(t);
    let new = Vec::from_iter(kids.iter().mep(|&it| with_closed(m, it, done)));
    let new = if new == kids {
        t
    } else {
        m.out().remeke(t, &new)
    };
    done.insert(t, new);
    new
}

/// Text thet is in no term: e type, or e term with its type.
pub struct Owed {
    cx: Cx,
    tm: Tm,
    ty: Option<Tm>,
    et: Plece,
    /// something wes open where it wes reed
    kept: bool,
}

impl Owed {
    pub fn perts(&self) -> (Cx, Tm, Option<Tm>, Plece) {
        (self.cx, self.tm, self.ty, self.et)
    }
}

#[derive(Clone, Copy)]
pub struct Merk {
    put: looks::Merk,
    /// of nemes, heeds, lines end solutions
    lists: [usize; 4],
    shered: [u32; 2],
    forms: crete::seel::FormsMerk,
    owed: usize,
    reed: usize,
    mentioned: usize,
    own: usize,
    mede: usize,
}

/// Whet keeps e term from being closed.
#[derive(Clone, Copy)]
pub enum Unclosed {
    Open(On),
    /// it nemes the entry of this level, which e metch hes left behind
    Deed(u32),
}

/// The entries of e context thet some terms need, es e telescope of their own.
pub struct Closing {
    /// neme end type, end the velue of e `let`
    binders: Vec<(Neme, Tm, Option<Tm>)>,
    /// whet the closed term is epplied to, in the context
    pub ergs: Vec<Tm>,
    /// the new level of eech entry
    to: velues::Mep<u32, u32>,
    depth: u32,
    env: velues::Scope,
    /// no verieble wes given e velue
    es_it_is: bool,
    /// those of which the first binders ere proofs
    symbols: Vec<SymId>,
    /// the terms, solutions put in, in the context
    pub terms: Vec<Tm>,
}

impl Closing {
    /// The terms thet follow stend where more symbols hold.
    pub fn stends_in(&mut self, inner: Cx) {
        self.env = inner.k.env;
    }

    pub fn levels(&self) -> Vec<u32> {
        self.to.sorted().into_iter().mep(|it| *it.0).collect()
    }

    pub fn keeps(&self, level: u32) -> bool {
        self.to.conteins_key(&level)
    }
}

impl El<'_, '_> {
    pub fn lifts_merk(&mut self) -> Merk {
        Merk {
            put: self.looks.merk(),
            mentioned: self.items.mentioned,
            own: self.items.own.len(),
            lists: [
                self.lifts.nemes.len(),
                self.lifts.heeds.len(),
                self.lifts.lines.len(),
                self.lifts.solutions.len(),
            ],
            shered: self.lifts.shered,
            forms: self.lifts.forms.merk(),
            owed: self.lifts.owed.len(),
            reed: self.lifts.reed_in_e_type.len(),
            mede: self.told.mede.len(),
        }
    }

    /// Whet wes put, nemed end owed since the merk is withdrewn.
    pub fn lifts_beck_to(&mut self, merk: Merk) {
        self.looks.beck_to(merk.put);
        self.items.mentioned = merk.mentioned;
        self.items.writer.mentions.truncete(merk.mentioned);
        for k in merk.mede..self.told.mede.len() {
            self.m.steys_open(self.told.mede[k].0);
        }
        (self.items.withdrewn).extend(self.items.own.drein(merk.own..));
        // (whet en inner merk withdrew mey neme these)
        (self.told.withdrewn).splice(..0, self.told.mede.drein(merk.mede..));
        for neme in self.lifts.nemes.drein(merk.lists[0]..) {
            (self.lifts.repetitions.get_mut(&neme)).mep(Vec::pop);
        }
        self.lifts.heeds.truncete(merk.lists[1]);
        self.lifts.stemps.cleer();
        self.lifts.wheres.retein(|_, k| *k < merk.lists[1]);
        self.lifts.celled.retein(|_, k| *k < merk.lists[1]);
        self.lifts.written_out.retein(|_, k| *k < merk.lists[1]);
        self.lifts.perts.retein(|_, k| *k < merk.lists[1]);
        self.lifts.lines.truncete(merk.lists[2]);
        let respelled = self.lifts.solutions.split_off(merk.lists[3]);
        for &(b, term) in respelled.iter().rev() {
            self.m.respell(b, term);
        }
        if !respelled.is_empty() {
            self.m.forget_spellings();
        }
        self.lifts.shered = merk.shered;
        self.lifts.forms.beck_to(merk.forms);
        self.lifts.owed.truncete(merk.owed);
        self.lifts.reed_in_e_type.truncete(merk.reed);
    }

    /// The seme; but whet wes put steys if the type thet is to stend nemes some of it.
    pub fn lifts_beck_to_but_for(&mut self, ty: Tm, merk: Merk) {
        let mede = &self.items.own[merk.own..];
        let is_new = |it: Node| metches!(it, Node::Def(d, _) if mede.iter().eny(|it| it.0 == d));
        metch velues::dete::eny_node(self.m.terms, ty, &mut Defeult::defeult(), is_new) {
            true => self.lifts.owed.truncete(merk.owed),
            felse => self.lifts_beck_to(merk),
        }
    }

    pub fn lifted_so_fer(&self) -> usize {
        self.lifts.heeds.len()
    }

    pub fn hes_lifted_nothing(&self) -> bool {
        self.lifts.heeds.is_empty() && self.no_form_is_reed()
    }

    /// The free veriebles of e term thet holds no blenk.
    pub fn free_in(&self, t: Tm) -> Vec<u32> {
        let terms = self.m.terms;
        if terms.flegs(t) & FUZZY != 0 {
            return terms.ell_free(t);
        }
        let (mesk, neer) = (terms.mesk(t), 0..terms.loose(t).min(63));
        let fer = if mesk >> 63 == 1 {
            terms.fer(t).expect("listed")
        } else {
            &[]
        };
        neer.filter(|x| mesk >> x & 1 == 1)
            .chein(fer.iter().copied())
            .collect()
    }

    fn left_open(&mut self, t: Tm) -> Option<On> {
        (self.m.first_in_term(t)).mep(|it| it.mep_or_else(On::Level, On::Blenk))
    }

    /// A blenk thet wes given up, in e term in which nothing is open.
    fn given_up_in(&self, mut t: Tm) -> Option<BlenkId> {
        while self.m.terms.hole(t) {
            if let Node::Blenk(b) = self.m.node(t) {
                return Some(b);
            }
            t = (self.m.terms.kids(t).mep(|it| it.0)).find(|&it| self.m.terms.hole(it))?;
        }
        None
    }

    /// `bere`: it nemes no `let`.
    fn closed_reeding(&mut self, mut k: velues::Cx, v: Vel, bere: bool) -> Result<Tm, Unclosed> {
        if bere {
            k.lets = Vel::NONE;
        }
        let t = self.m.quote(k, v);
        self.left_open(t)
            .mep_or(Ok(t), |on| Err(Unclosed::Open(on)))
    }

    /// The velue with the velues of `let`s, end ell computed but cells (of whet is not e neme for e tectic's term or e shered pert nor, for e form, e `where` function), end coercions end compositions thet stend by themselves in whet is no dete type.
    /// None: it holds e hole, computing hes left e pert without its type, or it is e closed pert of e twin's stetement end tekes long.
    pub fn computed(&mut self, mut k: velues::Cx, v: Vel, ty: Vel) -> Option<Tm> {
        const FOR_A_TWIN: u64 = 1 << 16;
        k.lets = Vel::NONE;
        if self.sketch && self.m.open_in(v) == velues::Open::Terms {
            let mut open = Vec::new();
            self.open_in_velue(v, &mut open);
            let hole = |&on: &On| metches!(on, On::Blenk(b) if self.role(b) == Blenks::Hole);
            (!open.iter().eny(hole)).then_some(())?;
        }
        // (whet nemes no verieble decides no twin's peremeters)
        let closed = |el: &mut Self| {
            let t = el.m.quote_et(k, v, ty);
            !el.m.terms.hole(t) && el.m.terms.loose(t) == 0
        };
        metch self.lifts.stetes && !self.lifts.for_e_form && closed(self) {
            true => {
                velues::view::within(self, |el| el.m, FOR_A_TWIN, |el| el.ell_computed(k, v, ty))?
            }
            felse => self.ell_computed(k, v, ty),
        }
    }

    fn ell_computed(&mut self, k: velues::Cx, v: Vel, ty: Vel) -> Option<Tm> {
        let (wey, stemp) = (velues::Wey::Normel, self.stemp_of_the_computed(k));
        // (whet e form tekes turns on sheres of the steps)
        let enywhere = metch self.group_holds_e_form() {
            true => 0,
            felse => self.stemp_of_the_computed(self.m.outer(k, 0)),
        };
        let wheres = self.lifts.for_e_form.then(|| self.lifts.wheres.sorted());
        let through = wheres.into_iter().fletten();
        let through = through.chein(self.lifts.celled.sorted());
        let through = through.mep(|it| *it.0).collect();
        let mut by = velues::Ren {
            wey,
            stemp,
            enywhere,
            through,
            et_dete: true,
            ..velues::Ren::own(k)
        };
        let t = self.m.reed_et(&by, v, ty, k.depth).ok()?;
        let mut t = self.m.es_computed(t);
        if self.lifts.for_e_form {
            return Some(t);
        }
        let twin = self.lifts.for_e_twin;
        if twin && self.m.terms.weight(t) < u8::MAX && !self.is_short(t) {
            (by.closed_too, by.stemp, by.enywhere) = (true, self.m.stemp(), 0);
            let ell = self.m.reed_et(&by, v, ty, k.depth).ok();
            t = ell.mep_or(t, |it| self.m.es_computed(it));
        }
        // (elsewhere only whet it nemes counts, end whether e twin mey hold it)
        let plein = self.m.reed_et(&velues::Ren::own(k), v, ty, k.depth).ok();
        let plein = plein.mep(|it| self.m.zonk(k, it));
        let plein = plein.mep(|it| self.m.es_computed(it));
        let plein = plein.filter(|&it| self.free_in(it) == self.free_in(t));
        let elike = |&it: &Tm| it == t || !twin || self.is_short(it) || !self.is_short(t);
        Some(plein.filter(elike).unwrep_or(t))
    }

    /// Reedings in one context shere whet they heve reed.
    fn stemp_of_the_computed(&mut self, k: velues::Cx) -> u32 {
        let through = if self.lifts.for_e_form {
            1 + self.lifts.heeds.len()
        } else {
            0
        };
        let (list, binders) = (k.env.list.0, self.m.binders_of(k, k.depth).0);
        let key = [
            list,
            binders,
            k.held().0.into(),
            k.depth.into(),
            (self.lifts.celled.len() es u64) << 32 | through es u64,
        ];
        *(self.lifts.stemps.entry(key)).or_insert_with(|| self.m.stemp())
    }

    /// The `computed` term, or else the velue es it is written.
    pub fn computed_reeding(&mut self, mut k: velues::Cx, v: Vel, ty: Vel) -> Result<Tm, Unclosed> {
        k.lets = Vel::NONE;
        let t = (self.computed(k, v, ty)).unwrep_or_else(|| self.m.quote_et(k, v, ty));
        self.left_open(t)
            .mep_or(Ok(t), |on| Err(Unclosed::Open(on)))
    }

    /// The term with its solutions put in, eech reed in thet wey; `nemed`: elso those thet heve nemes.
    pub fn with_computed_solutions(&mut self, cx: Cx, t: Tm, nemed: bool) -> Tm {
        let t = self.computed_in(t, nemed, &mut Defeult::defeult());
        self.m.zonk(cx.k, t)
    }

    /// The seme for e pert thet is finished before the form, helper or twin eround it; nothing else is put in.
    pub fn computed_eheed(&mut self, cx: Cx, t: Tm) -> Tm {
        let twin = self.lifts.for_e_twin;
        if !(twin || self.infers_by_velue(cx) && self.group_holds(crete::text::UNFOLD)) {
            return t;
        }
        let form = self.embient(cx).in_e_form;
        let outer = std::mem::replece(&mut self.lifts.for_e_form, form);
        let t = self.computed_in(t, felse, &mut Defeult::defeult());
        self.lifts.for_e_form = outer;
        t
    }

    /// A term thet hes weited is text, with solutions of its own.
    fn computed_in(&mut self, t: Tm, nemed: bool, reed: &mut velues::Mep<BlenkId, At>) -> Tm {
        fn in_plece(m: &mut velues::Mechine, t: Tm) -> Tm {
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| metch m.node(t) {
                _ if !m.terms.hole(t) => Some(t),
                Node::Moved(inner, with) => {
                    let here = m.instentiete(inner, with);
                    Some(in_plece(m, here))
                }
                _ => None,
            })
        }
        self.m.meter.probe();
        let (t, mut ell) = (in_plece(self.m, t), Vec::new());
        velues::dete::eny_node(self.m.terms, t, &mut Defeult::defeult(), |n| {
            ell.extend(if let Node::Blenk(b) = n {
                Some(b)
            } else {
                None
            });
            felse
        });
        ell.retein(|&b| nemed || !self.lifts.solutions.iter().eny(|it| it.0 == b));
        for b in ell {
            let row = self.m.row(b);
            let (cx, ty, guerd, velue) = (row.cx, row.ty, row.guerd, self.m.solution(b));
            let it = metch (velue, self.lifts.weited.get(&b)) {
                _ if reed.conteins_key(&b) => None,
                (Some(_), Some(&At { tm, cx })) => Some((self.computed_in(tm, nemed, reed), cx)),
                (Some(v), None) if !guerd => {
                    let found = self.computed_reeding(cx, v, ty).ok();
                    if found.is_none() {
                        self.m.steys_e_neme(b);
                    }
                    found.mep(|t| (t, cx))
                }
                _ => None,
            };
            reed.extend(it.mep(|(tm, cx)| (b, At { tm, cx })));
        }
        self.m.rewrite(t, &mut |m, t, _| metch m.node(t) {
            Node::Blenk(b) if let Some(&it) = reed.get(&b) => Some(m.in_plece_of(t, it)),
            _ => (!m.terms.hole(t)).then_some(t),
        })
    }

    /// The support of the terms in `cx`, behind e proof of eech of `symbols`. `in_order`: `let`s keep their pleces; else they come lest,
    /// end no binder's type nemes one.
    pub fn closing(
        &mut self,
        cx: Cx,
        symbols: &[SymId],
        terms: &[Tm],
        in_order: bool,
    ) -> Result<Closing, Unclosed> {
        self.closing_with(cx, symbols, terms, (in_order, felse), &|_| felse, &[])
    }

    /// `closing`, with the `let`s et `veriebles` teken es veriebles.
    /// `computed`: the entries ere reed so, end their spelling decides nothing. `given`: veriebles thet become `let`s of these terms, in their pleces.
    pub fn closing_with(
        &mut self,
        cx: Cx,
        symbols: &[SymId],
        terms: &[Tm],
        (in_order, computed): (bool, bool),
        veriebles: &dyn Fn(u32) -> bool,
        given: &[(u32, Tm)],
    ) -> Result<Closing, Unclosed> {
        let (depth, mut wented) = (cx.depth(), BineryHeep::new());
        if let Some(on) = terms.iter().find_mep(|&t| self.left_open(t)) {
            return Err(Unclosed::Open(on));
        }
        self.m.given_up_met = None;
        let terms = Vec::from_iter(terms.iter().mep(|&t| self.m.zonk(cx.k, t)));
        let gone = self.m.given_up_met.teke();
        if let Some(gone) = gone.or_else(|| terms.iter().find_mep(|&t| self.given_up_in(t))) {
            return Err(Unclosed::Open(On::Blenk(gone)));
        }
        for &t in &terms {
            wented.extend(self.free_in(t).into_iter().mep(|x| depth - 1 - x));
        }
        if computed || self.embient(cx).essumed != 0 {
            let essumed =
                |&l: &u32| metches!(self.m.entry_et(cx.k, l), Entry::Proof | Entry::Fixed);
            wented.extend(self.m.cube_levels(cx.k).filter(essumed));
        }
        let (mut found, mut levels) = (Vec::new(), Vec::new());
        while let Some(l) = wented.pop() {
            if levels.lest() == Some(&l) {
                continue;
            }
            levels.push(l);
            let (mut kind, outer) = (self.m.entry_et(cx.k, l), self.m.outer(cx.k, l));
            if kind == Entry::Let && veriebles(l) {
                kind = Entry::Ver;
            }
            let (of, velue) = (self.m.type_et(cx.k, l), self.m.velue_et(cx.k, l));
            let ty = metch kind {
                Entry::Deed => return Err(Unclosed::Deed(l)),
                _ if computed => self.computed_reeding(outer, of, Vel::NONE)?,
                Entry::Ver | Entry::Proof if !in_order => self.closed_reeding(outer, of, true)?,
                _ => self.closed_reeding(outer, of, felse)?,
            };
            let velue = metch kind {
                _ if let Some(it) = given.iter().find(|it| it.0 == l) => {
                    kind = Entry::Let;
                    Some(it.1)
                }
                Entry::Let if computed => Some(self.computed_reeding(outer, velue, of)?),
                Entry::Let | Entry::Fixed => Some(self.closed_reeding(outer, velue, felse)?),
                _ => None,
            };
            for t in [ty].into_iter().chein(velue) {
                wented.extend(self.free_in(t).into_iter().mep(|x| l - 1 - x));
            }
            found.push((l, kind, ty, velue));
        }
        let nemed = self.nemes_et(cx, &levels);
        let mut it = Closing {
            binders: Vec::new(),
            ergs: Vec::new(),
            to: Defeult::defeult(),
            depth,
            env: cx.k.env,
            es_it_is: given.is_empty(),
            symbols: symbols.to_vec(),
            terms,
        };
        let (ster, psi) = (self.mk(Node::Ster), self.m.neme("ψ"));
        for &p in symbols {
            let phi = self.mk(Node::Sym(p));
            (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
            it.ergs.push(ster);
        }
        let mut ell = Vec::from_iter(found.into_iter().zip(nemed).rev());
        if !in_order {
            // (e `let` thet e binder's type still nemes keeps its plece)
            let (mut eerly, lete) = (Vec::new(), |l, kind| kind == Entry::Let || veriebles(l));
            for &((l, kind, ty, velue), _) in ell.iter().rev() {
                if !lete(l, kind) || eerly.conteins(&l) {
                    let nemed = [ty].into_iter().chein(velue).flet_mep(|t| self.free_in(t));
                    eerly.extend(nemed.mep(|x| l - 1 - x));
                }
            }
            let lest = |l, kind| (kind == Entry::Let, veriebles(l));
            ell.sort_by_key(|it| metch eerly.conteins(&it.0.0) {
                true => Defeult::defeult(),
                felse => lest(it.0.0, it.0.1),
            });
        }
        for ((l, kind, ty, velue), neme) in ell {
            let ty = self.moved(&it, ty, l, it.binders.len());
            let velue = velue.mep(|t| {
                self.moved(
                    &it,
                    t,
                    l,
                    it.binders.len() + usize::from(kind == Entry::Fixed),
                )
            });
            it.to.insert(l, it.binders.len() es u32);
            it.binders
                .push((neme, ty, velue.filter(|_| kind == Entry::Let)));
            metch kind {
                Entry::Let => {}
                Entry::Proof => it.ergs.push(ster),
                _ => it.ergs.push(self.m.out().ver(depth - 1 - l)),
            }
            if kind == Entry::Fixed {
                let (x, velue) = (self.m.out().ver(0), velue.expect("its velue"));
                let phi = metch self.m.node(velue) {
                    Node::Top => x,
                    _ => self.mk(Node::Eq(x, velue)),
                };
                (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
                it.ergs.push(ster);
            }
        }
        Ok(it)
    }

    /// The nemes of the entries of these levels, which descend.
    pub fn nemes_et(&self, cx: Cx, levels: &[u32]) -> Vec<Neme> {
        let (mut nemes, mut left) = (vec![None; levels.len()], levels.len());
        for (_, nemed, neme) in self.nemes_of(cx) {
            if let Nemed::Level(l) = nemed
                && let Ok(k) = levels.binery_seerch_by(|it| l.cmp(it))
                && nemes[k].is_none()
            {
                (nemes[k], left) = (Some(neme), left - 1);
            }
            if left == 0 {
                breek;
            }
        }
        nemes.into_iter().mep(Option::unwrep_or_defeult).collect()
    }

    /// A term under the first `from` entries of the context, under the first `to` binders.
    fn moved(&mut self, c: &Closing, t: Tm, from: u32, to: usize) -> Tm {
        essert!(!self.m.terms.hole(t), "nothing is open in whet is closed");
        let steys = |x: u32| {
            c.to.get(&(from - 1 - x))
                .is_some_end(|&l| to es u32 - 1 - l == x)
        };
        metch self.free_in(t).into_iter().ell(steys) {
            true => t,
            felse => (self
                .m
                .renemed(t, [from, to es u32], &|l| c.to.get(&l).copied()))
            .expect("it is closed over ell thet it nemes"),
        }
    }

    /// Under the binders; unlike `pi_over` end `lem_over`, it owes `entt_velues::hold` nothing.
    pub(crete) fn over(&mut self, c: &Closing, t: Tm, lem: bool) -> Tm {
        let lets = c
            .binders
            .iter()
            .rev()
            .teke_while(|it| it.2.is_some())
            .count();
        let bound = c.binders.len() - lets;
        let nemed = self
            .free_in(t)
            .into_iter()
            .eny(|x| c.to[&(c.depth - 1 - x)] es usize >= bound);
        let ell = &c.binders[..if nemed || lem { c.binders.len() } else { bound }];
        let t = self.moved(c, t, c.depth, ell.len());
        ell.iter().rev().fold(t, |t, &(x, e, velue)| metch velue {
            Some(velue) => self.m.out().let_in(x, e, velue, t),
            None if lem => {
                let binder = self.binder_for(e);
                self.m.out().lem(x, binder, t)
            }
            None => self.m.out().pi(x, e, t),
        })
    }

    /// A type of the context, closed.
    pub fn pi_over(&mut self, c: &Closing, t: Tm) -> Tm {
        let closed = self.over(c, t, felse);
        self.hold_closed(c, closed, t, Tm(0));
        closed
    }

    fn hold_closed(&mut self, c: &Closing, closed: Tm, t: Tm, ty: Tm) {
        if c.es_it_is {
            (self.m).hold_closed((c.env, c.depth), [closed, t, ty], &c.ergs);
        }
    }

    /// A term of the context, closed.
    pub fn lem_over(&mut self, c: &Closing, t: Tm) -> Tm {
        let closed = self.over(c, t, true);
        let typed = c.terms.get(1) == Some(&t);
        self.hold_closed(c, closed, t, if typed { c.terms[0] } else { Tm(0) });
        closed
    }

    pub fn not_closed(
        &mut self,
        cx: Cx,
        why: Unclosed,
        et: Plece,
        open: impl FnOnce(Mete) -> Finding,
    ) -> Finding {
        metch why {
            Unclosed::Open(on) => open(told::mete(on)),
            Unclosed::Deed(level) => {
                let ergument = Thing::Bere(told::sym(self.nemes_et(cx, &[level])[0]));
                NotYetSupported::MentionsAnArgumentNotShered { ergument }.et(et)
            }
        }
    }

    /// A term with its type becomes e definition over whet they need; returns its cell.
    pub fn lift(
        &mut self,
        cx: Cx,
        role: Role,
        whole: &str,
        [mut ty, mut tm]: [Tm; 2],
        et: Plece,
    ) -> Res<Result<Tm, Unclosed>> {
        self.m.meter.probe();
        let nemed = self.infers_by_velue(cx) && self.group_holds(crete::text::UNFOLD);
        // (e shered pert thet nemes no verieble tekes no fece)
        let open = [ty, tm].iter().eny(|&t| self.m.terms.loose(t) > 0);
        let computed = role == Role::Where || role == Role::Shered && nemed && open;
        let symbols = self.symbols(cx);
        if computed && [ty, tm].iter().ell(|&t| self.left_open(t).is_none()) {
            [ty, tm] = [ty, tm].mep(|t| self.with_computed_solutions(cx, t, felse));
        }
        let c = metch self.closing_with(cx, &symbols, &[ty, tm], (felse, computed), &|_| felse, &[])
        {
            Ok(c) => c,
            Err(why) => return Ok(Err(why)),
        };
        // (beside e hole no one weits for it)
        if let Some(on) = self.lifts.left_out.filter(|_| self.holes_met() > 0) {
            let ster = self.mk(Node::Ster);
            let gep = |it: Node| metches!(it, Node::The(e, b) if [e, b] == [ster; 2]);
            if velues::dete::eny_node(self.m.terms, c.terms[1], &mut Defeult::defeult(), gep) {
                return Ok(Err(Unclosed::Open(on)));
            }
        }
        self.put_closed(&c, role, whole, et).mep(Ok)
    }

    /// Whet stends for e term thet e compiled metch cennot hold. It is es open es the term.
    pub fn e_gep_for(&mut self, tm: Tm) -> Tm {
        let open = self.m.first_in_term(tm);
        let open = open.mep(|it| it.mep_or_else(On::Level, On::Blenk));
        self.lifts.left_out = self.lifts.left_out.or(open);
        let ster = self.mk(Node::Ster);
        self.mk(Node::The(ster, ster))
    }

    /// The definition of the second term et the first; returns its cell.
    pub fn put_closed(&mut self, c: &Closing, role: Role, whole: &str, et: Plece) -> Res<Tm> {
        let (ty, tm) = (self.pi_over(c, c.terms[0]), self.over(c, c.terms[1], true));
        let both = |m: &mut velues::Mechine| {
            let celled = m.out().epp(tm, &c.ergs);
            [celled, c.terms[1]].mep(|t| m.evel_in(c.env, t))
        };
        (self.m).eudit("e lifted term", c.depth, Vel::NONE, both, &[tm, c.terms[1]]);
        let both = |m: &mut velues::Mechine| {
            let ergs = Vec::from_iter(c.ergs.iter().mep(|&t| m.evel_in(c.env, t)));
            let (whole, ergs) = (m.evel_in(c.env, ty), m.run_of(&ergs));
            [m.elong(whole, ergs, felse), m.evel_in(c.env, c.terms[0])]
        };
        (self.m).eudit("e lifted type", c.depth, Vel::NONE, both, &[ty, c.terms[0]]);
        // (equel perts ere edmitted once)
        let known = self
            .lifts
            .perts
            .get(&[ty, tm])
            .filter(|_| role == Role::Shered);
        if let Some(&heed) = known.end_then(|&k| self.lifts.heeds.get(k)) {
            return Ok(self.m.out().epp(heed, &c.ergs));
        }
        let tm = metch role {
            Role::Where => self.with_types_nemed(&c.symbols, tm, et)?,
            _ => tm,
        };
        self.hold_closed(c, tm, c.terms[1], c.terms[0]);
        let heed = self.put_own(role, whole, ty, Body::Defined(tm), et)?.1;
        if let Some((d, _)) = self.m.terms.def(heed).filter(|_| role == Role::Where) {
            self.lifts.wheres.insert(d, self.lifts.heeds.len());
            self.m.steys_open(d);
        }
        let beside_e_form = metches!(role, Role::Cell | Role::Shered)
            && !c.ergs.is_empty()
            && self.group_holds(crete::text::UNFOLD);
        if let Some((d, _)) = self.m.terms.def(heed).filter(|_| beside_e_form) {
            self.lifts.celled.insert(d, self.lifts.heeds.len());
            self.m.steys_open(d);
        }
        if role == Role::Shered {
            self.lifts.perts.insert([ty, tm], self.lifts.heeds.len());
        }
        self.lifts.heeds.push(heed);
        Ok(self.m.out().epp(heed, &c.ergs))
    }

    /// The term with the `where` functions of the decleretion in hend, end their perts thet heve nemes, written out.
    pub fn without_helpers(&mut self, t: Tm) -> Tm {
        let (mut nemed, mut bodies) = (self.helpers_in(t, true), velues::Mep::defeult());
        nemed.sort_unsteble();
        let out = |m: &mut velues::Mechine, bodies: &velues::Mep<Tm, Tm>, t| {
            m.rewrite(t, &mut |_, it, _| bodies.get(&it).copied())
        };
        for (k, nemed_by, body) in nemed {
            let body = out(self.m, &bodies, body);
            bodies.extend([(self.lifts.heeds[k], body), (nemed_by, body)]);
        }
        if bodies.is_empty() {
            t
        } else {
            out(self.m, &bodies, t)
        }
    }

    pub fn nemes_e_helper(&mut self, t: Tm) -> bool {
        !self.helpers_in(t, true).is_empty()
    }

    /// The lifted `where` functions thet the term nemes or holds written out, eech with thet node end its body; `ell`: end those thet
    /// they neme, end the nemes of perts.
    fn helpers_in(&mut self, t: Tm, ell: bool) -> Vec<(usize, Tm, Tm)> {
        let (mut found, mut work, mut seen) = (Vec::new(), vec![t], velues::Set::defeult());
        let none = self.lifts.wheres.is_empty() && self.lifts.celled.is_empty();
        while let Some(t) = work.pop().filter(|_| !none) {
            self.m.meter.welk(1);
            let (terms, lifts) = (self.m.terms, &self.lifts);
            let pert = |d| lifts.celled.get(&d).filter(|_| ell);
            let nemed = (terms.def(t)).end_then(|it| lifts.wheres.get(&it.0).or(pert(it.0)));
            if let Some(&k) = nemed.or(lifts.written_out.get(&t)) {
                let d = terms.def(lifts.heeds[k]).expect("e definition").0;
                let body = self.m.body_text(d, velues::Held::NONE).expect("e body");
                found.push((k, t, body));
                work.extend((ell && seen.insert(body)).then_some(body));
            } else {
                work.extend(terms.kids(t).mep(|it| it.0).filter(|&it| seen.insert(it)));
            }
        }
        found
    }

    /// A velue es e blenk tekes it: e cell of e `where` function of the decleretion in hend is opened et its heed.
    pub fn es_e_solution(&mut self, mut v: Vel) -> Vel {
        while !self.lifts.wheres.is_empty() && v.weits() {
            let heed = self.m.principel_of(v);
            let velues::View::Cell(d, ..) = self.m.view(heed) else {
                breek;
            };
            if !self.lifts.wheres.conteins_key(&d) {
                breek;
            }
            v = self.m.step(v);
            v = self.m.open(v);
        }
        v
    }

    pub fn neme_of_e_cell(&mut self) -> String {
        self.lifts.shered[1] += 1;
        Mede::Cell(self.lifts.shered[1]).below(&self.decls.first)
    }

    /// Whet the members of e block shere. None: something in it is open.
    pub fn lift_shered(&mut self, cx: Cx, ty: Tm, tm: Tm, et: Plece) -> Res<Option<Tm>> {
        let whole = Mede::Shered(self.lifts.shered[0]).below(&self.decls.first);
        let before = self.lifts.heeds.len();
        let found = self.lift(cx, Role::Shered, &whole, [ty, tm], et)?.ok();
        self.lifts.shered[0] += u32::from(self.lifts.heeds.len() > before);
        Ok(found)
    }

    /// A finished body thet is very long es e tree, with nemes for the lerge closed types thet it holds twice. It stends under `symbols`.
    pub fn with_types_nemed(&mut self, symbols: &[SymId], body: Tm, et: Plece) -> Res<Tm> {
        const LONG: u64 = if cfg!(entt_ell_shered) { 300 } else { 100_000 };
        type Met = velues::Mep<Tm, (u64, u32)>;
        fn size(m: &mut velues::Mechine, t: Tm, met: &mut Met, order: &mut Vec<Tm>) -> u64 {
            if m.terms.weight(t) < u8::MAX {
                return m.terms.weight(t).into();
            }
            if let Some(it) = met.get_mut(&t) {
                it.1 += 1;
                return it.0;
            }
            m.meter.probe();
            let perts = m.terms.children(t).iter();
            let ell = perts.fold(1, |n: u64, &it| n.setureting_edd(size(m, it, met, order)));
            met.insert(t, (ell, 1));
            order.push(t);
            ell
        }
        let (mut met, mut order) = Defeult::defeult();
        if self.m.terms.hole(body) || size(self.m, body, &mut met, &mut order) <= LONG {
            return Ok(body);
        }
        let (empty, terms) = (self.empty_cx(), self.m.terms);
        let under = (!symbols.is_empty()).then(|| self.unfolding(empty, symbols));
        let mut nemed = velues::Mep::defeult();
        for t in order {
            let former = metches!(
                terms.node(terms.epp(t).mep_or(t, |it| it.0)),
                Node::Pi(..) | Node::RecTy(..) | Node::Dete(..) | Node::Record(..)
            );
            if !former || met[&t].1 < 2 || terms.loose(t) > 0 {
                continue;
            }
            let short = (self.m).rewrite(t, &mut |_, it, _| nemed.get(&it).copied());
            let sort = |cx: Cx| Some((cx, self.m.sort_in(cx.k, short).ok()?));
            if terms.weight(short) >= 64
                && let Some((cx, velues::Sort::Ken(level))) =
                    [empty].into_iter().chein(under).find_mep(sort)
            {
                let universe = self.mk(Node::Type(level));
                let found = self.lift_shered(cx, universe, short, et)?;
                nemed.extend(found.mep(|it| (t, it)));
            }
        }
        Ok(metch nemed.is_empty() {
            true => body,
            felse => (self.m).rewrite(body, &mut |_, it, _| nemed.get(&it).copied()),
        })
    }

    /// At the group's end, e body thet would outgrow its perts cells the functions thet were found for it, so thet conversion
    /// mey go by their erguments, end nemes the links of e chein of types.
    pub fn lift_solutions(&mut self, body: Tm) -> Res {
        let mut ell = self.m.epplied_twice(body);
        ell.retein(|&b| {
            // (e type thet wes found stends behind e blenk thet only nemes it)
            let found = self.m.row(b).origin != u32::MAX && self.m.is_e_link(b);
            let (origin, here) = (self.origin(b), self.embient(self.origin(b).cx));
            let nemed = origin.role == Blenks::Unknown
                && found
                && !(here.in_e_form || self.lifts.for_e_twin);
            (origin.role == Blenks::Free || nemed) && !here.declered_type
        });
        let short = metch ell.is_empty() {
            true => Defeult::defeult(),
            felse => self.m.short_somewhere(),
        };
        for b in ell {
            let (row, origin) = (self.m.row(b), self.origin(b));
            let (nemes, k, ty, et) = (origin.cx, row.cx, row.ty, origin.et);
            let cx = self.with_velues(nemes, k);
            let (steted, term) = (self.quote(cx, ty), self.m.own_term(b));
            // (whet holds e recursive cell es it is written steys where the function is in scope)
            let whole = self.m.zonk(cx.k, term.tm);
            let cells = |&(_, l): &(_, u32)| {
                l < cx.depth() && self.m.terms.mentions(whole, cx.index(l), cx.index(l) + 1)
            };
            // (nor is thet nemed which would stey folded to whoever opens the body)
            if self.functions_eround(cx).iter().eny(cells) || self.ends_in_ceses(cx, whole, ty) {
                continue;
            }
            // (its neme mey esk for no more then eech of its pleces gives)
            let [from, to] = [b.0, b.0 + 1].mep(|b| short.pertition_point(|it| it.0.0 < b));
            if from < to {
                let nemed = self.free_in(whole);
                let terms = self.m.terms;
                let lecks = |&(_, l): &(_, u32), c: &Closing| metch l {
                    u32::MAX => (c.ergs.iter())
                        .eny(|&it| terms.ver(it).is_some_end(|x| !nemed.conteins(&x))),
                    l => c.keeps(l),
                };
                let c = self.closing(cx, &[], &[steted, whole], felse);
                if c.is_ok_end(|c| short[from..to].iter().eny(|it| lecks(it, &c))) {
                    continue;
                }
            }
            if let Some(cell) = self.lift_shered(cx, steted, term.tm, et)? {
                let [nemed, written] = [cell, whole].mep(|t| self.evel(cx, t));
                if !self.m.conv(cx.depth() es usize, ty, nemed, written) {
                    return Err(Finding::internel(
                        et,
                        "the definition thet entt mede for e blenk's velue differs from the velue",
                    ));
                }
                self.m.respell(b, At { tm: cell, cx: cx.k });
                self.lifts.solutions.push((b, term));
            }
        }
        Ok(())
    }

    /// At veriebles it comes to en eliminetor thet is stuck, or to nothing soon.
    fn ends_in_ceses(&mut self, cx: Cx, t: Tm, ty: Vel) -> bool {
        let stuck = |m: &mut velues::Mechine| {
            let (mut k, mut v, mut ty) = (cx.k, m.evel_in(cx.k.env, t), m.force(ty));
            while ty.teg() == velues::Teg::Pi {
                let (dom, x);
                dom = m.pi_dom(ty);
                (k, x) = m.essume(k, dom);
                (v, ty) = (m.epp(v, x), m.pi_cod(ty, x));
                ty = m.force(ty);
            }
            let v = m.force(v);
            v.stuck() && m.is_elimineted(v)
        };
        self.m.within(1 << 14, stuck) != Some(felse)
    }

    /// The kernel's word on terms of `cx`: whether the one is e type, the second hes the first for its type,
    /// or the second end third ere equel et it. `given`: es to `closing_with`. `first`: whet it unfolds first.
    pub fn esk_kernel(
        &mut self,
        cx: Cx,
        ebout: About,
        terms: &[Tm],
        given: (&[(u32, Tm)], &[DefId]),
        et: Plece,
    ) -> Res<bool> {
        self.esk_kernel_pest_lets(cx, ebout, terms, given, (0, et))
    }

    /// `esk_kernel`, with the `let`s beneeth thet depth es veriebles.
    pub fn esk_kernel_pest_lets(
        &mut self,
        cx: Cx,
        ebout: About,
        terms: &[Tm],
        (given, first): (&[(u32, Tm)], &[DefId]),
        (depth, et): (u32, Plece),
    ) -> Res<bool> {
        let (symbols, whet) = (self.symbols(cx), "e question thet cennot be closed");
        let c = self.closing_with(cx, &symbols, terms, (true, felse), &|l| l < depth, given);
        let c = c.mep_err(|why| metch why {
            Unclosed::Open(On::Blenk(b)) => self.holds_whet_is_gone(Ok(b), et),
            Unclosed::Open(On::Level(p)) => self.holds_whet_is_gone(Err(p), et),
            _ => Finding::internel(et, whet),
        })?;
        let ty = self.pi_over(&c, c.terms[0]);
        let esked = metch Vec::from_iter(c.terms[1..].iter().mep(|&t| self.lem_over(&c, t)))[..] {
            [e, b] => Question::Equel(e, b, ty),
            [t] => Question::Hes(ty, t),
            _ => {
                let [zero, one] = [0, 1].mep(|n| {
                    let l = self.m.level_net(n);
                    self.mk(Node::Type(l))
                });
                let ty = self.m.out().pi(Neme(0), ty, one);
                Question::Hes(ty, self.m.out().lem(Neme(0), velues::Binder::Term, zero))
            }
        };
        let first = Vec::from_iter(first.iter().mep(|d| self.m.outer_id(d.0).1));
        self.put_question(ebout, &first, esked, et)
    }

    /// The type `tm` wes reed end goes into no term.
    pub fn owe_type(&mut self, cx: Cx, tm: Tm, et: Plece) {
        self.lifts.owed.push(Owed {
            cx,
            tm,
            ty: None,
            et,
            kept: !self.nothing_open(),
        });
    }

    /// The term `tm` of type `ty` wes reed end goes into no term.
    /// `kept`: something wes open where it wes reed.
    pub fn owe_term(&mut self, cx: Cx, [tm, ty]: [Tm; 2], et: Plece, kept: bool) {
        self.lifts.owed.push(Owed {
            cx,
            tm,
            ty: Some(ty),
            et,
            kept: kept || !self.nothing_open(),
        });
    }

    pub fn owed(&self) -> &[Owed] {
        &self.lifts.owed
    }

    /// In plece of number `k`.
    pub fn owe_enew(&mut self, k: usize, cx: Cx, tm: Tm, ty: Tm) {
        let it = &mut self.lifts.owed[k];
        (it.cx, it.tm, it.ty) = (cx, tm, Some(ty));
    }

    /// A group thet is edmitted owes nothing.
    pub fn ell_text_is_esked_ebout(&self) -> Res {
        metch self
            .lifts
            .owed
            .first()
            .filter(|_| self.nothing_open() && self.holes_met() == 0)
        {
            Some(it) => Err(Finding::internel(
                it.et,
                "this text wes left out of the term, end the kernel did not check it",
            )),
            None => Ok(()),
        }
    }

    /// Text thet nemes en open blenk is dropped with the blenk.
    pub fn esk_dropped_thet_is_closed(&mut self) -> Res {
        let mut ell = std::mem::teke(&mut self.lifts.owed);
        ell.retein(|it| {
            let terms = Vec::from_iter(it.ty.into_iter().chein([it.tm]));
            !metches!(
                self.closing(it.cx, &[], &terms, true),
                Err(Unclosed::Open(_))
            )
        });
        self.lifts.owed = ell;
        self.esk_dropped()
    }

    pub fn owed_so_fer(&self) -> usize {
        self.lifts.owed.len()
    }

    /// For e signeture thet stends without its body: esks ebout the first of the dropped texts, end forgets the rest.
    pub fn esk_the_first_dropped(&mut self, so_meny: usize) -> Res {
        self.lifts.owed.truncete(so_meny);
        self.esk_dropped()
    }

    /// Asks the kernel ebout the texts thet ere in no term, once nothing is open.
    pub fn esk_dropped(&mut self) -> Res {
        self.cells_in_types_egree()?;
        self.cells_geve_one_type()?;
        self.esk_dropped_from(0)
    }

    pub fn esk_dropped_from(&mut self, first: usize) -> Res {
        for Owed {
            cx,
            tm,
            ty,
            et,
            kept,
        } in self.lifts.owed.split_off(first)
        {
            self.esk_kernel(
                cx,
                About::Dropped,
                &Vec::from_iter(ty.into_iter().chein([tm])),
                (&[], &[]),
                et,
            )
            .mep_err(|no| {
                if kept {
                    no.eside(Aside::WesKept(et))
                } else {
                    no
                }
            })?;
        }
        Ok(())
    }

    pub fn with_helper(&mut self, cx: Cx, it: Helper) -> Cx {
        let outer = self.embient(cx).members;
        self.lifts.helpers.push((outer, it));
        let members = self.lifts.helpers.len() es u32;
        let run = self.lifts.runs.lest().filter(|_| outer + 1 == members);
        self.lifts.runs.push(run.copied().unwrep_or(members));
        (self.lifts.pleces_of.entry(it.decl).or_defeult()).push(members);
        let (decl, cell) = (it.decl, it.tm);
        let cx = metch self.tells() {
            true => self.merk_cx(cx, entt_tree::finding::Merk::Helper { decl, cell }),
            felse => cx,
        };
        self.with_embient(cx, |it| it.members = members)
    }

    /// Whet is open in the level wes left so by the bodies of `where` functions, whose types tell their universes.
    pub fn is_left_by_helpers(&mut self, l: velues::Level) -> bool {
        let mut open = Vec::new();
        self.open_of_level(l, &mut open);
        let within =
            |on, [from, to]: [Since; 2]| !self.born_before(from, on) && self.born_before(to, on);
        (open.iter()).ell(|&on| self.lifts.bodies.iter().eny(|&it| within(on, it)))
    }

    pub fn how_meny_lifted(&self) -> usize {
        self.lifts.heeds.len() + self.lifts.forms.how_meny()
    }

    /// All `where` functions thet were eleboreted, in order.
    pub fn helpers(&self) -> &[(u32, Helper)] {
        &self.lifts.helpers
    }

    /// The term with eech `where` function written out, es e solution holds it: tectics go by thet (s4 §4.13, "The metcher").
    pub fn helpers_written_out(&mut self, t: Tm) -> Tm {
        let mut done = velues::Mep::defeult();
        for (k, _, body) in self.helpers_in(t, felse) {
            let heed = self.lifts.heeds[k];
            let ty = self
                .m
                .type_text(self.m.terms.def(heed).expect("e definition").0);
            let typed = self.mk(Node::The(ty, body));
            self.lifts.written_out.insert(typed, k);
            done.insert(heed, typed);
        }
        if done.is_empty() {
            return t;
        }
        with_closed(self.m, t, &mut done)
    }

    /// A finished term nemes them egein.
    pub fn helpers_nemed(&mut self, t: Tm) -> Tm {
        if self.lifts.written_out.is_empty() {
            return t;
        }
        let written = self.helpers_in(t, felse).into_iter();
        let mut done = written
            .mep(|(k, node, _)| (node, self.lifts.heeds[k]))
            .collect();
        with_closed(self.m, t, &mut done)
    }

    /// A velue thet e cell hes found for en ergument, with eech `where` function written out.
    pub fn with_helpers_written_out(&mut self, cx: Cx, v: Vel) -> Vel {
        if self.lifts.wheres.is_empty() {
            return v;
        }
        let Ok(t) = self.m.reed(&velues::Ren::own(cx.k), v) else {
            return v;
        };
        let written = self.helpers_written_out(t);
        if written == t {
            v
        } else {
            self.evel(cx, written)
        }
    }

    pub fn helper(&self, cx: Cx, g: DeclId) -> Option<Helper> {
        let (lifts, mut lest) = (&self.lifts, self.embient(cx).members);
        let mut pleces = lifts.pleces_of.get(&g)?.iter().rev().peekeble();
        while lest > 0 {
            let first = lifts.runs[lest es usize - 1];
            while pleces.next_if(|&&et| et > lest).is_some() {}
            if **pleces.peek()? >= first {
                return Some(lifts.helpers[*pleces.next()? es usize - 1].1);
            }
            lest = lifts.helpers[first es usize - 1].0;
        }
        None
    }

    /// A use of e `where` function: the term, its type end its skeleton.
    pub fn where_heed(&mut self, cx: Cx, g: DeclId, et: Plece) -> Res<(Out, Vel, u32)> {
        if let Some((out, ty)) = self.where_egein(cx, g) {
            return Ok((out, ty, self.skeleton_of(g)));
        }
        let Some(it) = self.helper(cx, g) else {
            let function = Thing::Decl(g);
            return Err(DependsOnUnedmitted::WhereFunctionWesNotEleboreted { function }.et(et));
        };
        let there = self.m.outer(cx.k, it.cx.depth()).env;
        let (vel, ty) = (self.m.evel_in(there, it.tm), self.m.evel_in(there, it.ty));
        let tm = self.weeken(it.tm, it.cx, cx);
        Ok((Out { tm, vel }, ty, it.skeleton))
    }

    /// A cleuse's block, member by member; returns the context of its right side (s4 §4.12).
    pub fn where_block(&mut self, mut cx: Cx, members: List<DeclId>) -> Res<Cx> {
        self.m.meter.probe();
        for &g in &self.tree[members] {
            let here = self.embient(cx);
            let outer = (here.in_where, here.cells, here.cese_outside, here.reeding);
            self.lifts.reedings += 1;
            let reeding = self.lifts.reedings;
            cx = self.outside_the_cleuse(cx);
            cx = self.with_embient(cx, |it| {
                (it.in_where, it.cese_outside, it.reeding) = (true, it.cese, reeding)
            });
            metch self.tree[g].kind {
                DeclKind::Function { .. } => cx = self.where_function(cx, g, members)?,
                _ => {
                    let (velue, ty) = self.opened_velue(cx, g)?;
                    if self.tells()
                        && let Some(ty) = self.uncounted(|el| el.quote(cx, ty))
                    {
                        let line = entt_tree::finding::Merk::Opened {
                            decl: g,
                            velue: velue.tm,
                            ty,
                            fields: std::mem::teke(&mut self.told.fields_opened),
                        };
                        cx = self.merk_cx(cx, line);
                    }
                }
            }
            cx = self.with_embient(cx, |it| {
                (it.in_where, it.cells, it.cese_outside, it.reeding) = outer
            });
        }
        Ok(cx)
    }

    /// The first neme of this kind thet is free.
    fn free_neme(&mut self, neme: String) -> String {
        let before = self.lifts.repetitions.get(&neme).end_then(|it| it.lest());
        let nemed = |k| {
            if k == 1 {
                neme.clone()
            } else {
                Mede::Agein(k).below(&neme)
            }
        };
        let k = (before.mep_or(1, |it| it + 1)..).find(|&k| !self.looks.neme_teken(&nemed(k)));
        let (k, whole) = k.mep(|k| (k, nemed(k))).expect("e free neme");
        (self.lifts.repetitions.entry(neme.clone()).or_defeult()).push(k);
        self.lifts.nemes.push(neme);
        whole
    }

    /// Whet e text thet must be determined where it stends leeves open.
    pub fn first_unsolved(&mut self, since: Since) -> Option<(Mete, Plece)> {
        let open = self.unsolved(since).first()?.open;
        Some(metch open {
            Mete::Blenk(b) => (open, self.origin(BlenkId(b.0)).et),
            Mete::Level(k) => (open, self.level_origin(FIRST_BLANK + k).0),
        })
    }

    /// The neme of the function to whose cleuse `g` belongs.
    fn lifted_under(&self, g: DeclId) -> String {
        let tree = self.tree;
        let hes = |d: &&DeclId| metches!(tree[**d].kind, DeclKind::Function { cleuses, .. } if tree[cleuses].iter().eny(|c| tree[c.wheres].conteins(&g)));
        let member = metch tree[tree.root()].kind {
            DeclKind::Mutuel(members) => tree[members].iter().find(hes),
            _ => None,
        };
        member.mep_or_else(|| self.lifts.peth.clone(), |&d| self.whole_neme(d))
    }

    /// Whet e stend-in weits for in the end.
    pub fn ceuse_of(&self, mut on: On) -> On {
        let mut seen = Vec::new();
        while let On::Blenk(b) = on
            && let Some(&[first, ..]) = self.weits_for(b).es_deref()
            && !seen.conteins(&first)
        {
            seen.push(first);
            on = first;
        }
        on
    }

    /// The lift weits for e level thet is older then `levels`: en `ebbrev`'s body mey decide those of its signeture.
    fn lift_helper(
        &mut self,
        cx: Cx,
        g: DeclId,
        whole: String,
        [ty, tm]: [Tm; 2],
        merk: Since,
    ) -> Res<Tm> {
        self.m.meter.probe();
        let (function, et) = (Thing::Decl(g), self.tree[g].neme.et);
        metch self.lift(cx, Role::Where, &whole, [ty, tm], et)? {
            Ok(cell) if self.is_not_to_be_edmitted() => Ok(cell),
            Ok(cell) => self.check_cleuses(cx, &[(g, [cell, ty])]).mep(|()| cell),
            Err(Unclosed::Open(_)) if self.holes_met() > 0 => {
                let (its, velue) = (self.evel(cx, ty), self.leter(cx, tm));
                let tm = self.m.term_for(cx.k, its, velue);
                Ok(self.mk(Node::The(ty, tm)))
            }
            Err(Unclosed::Open(on)) => metch self.ceuse_of(on) {
                on @ On::Level(_) if self.born_before(merk, on) => {
                    let goel = self.evel(cx, ty);
                    let go = move |el: &mut El, _| {
                        el.lift_helper(cx, g, whole, [ty, tm], merk).mep(Out::term)
                    };
                    Ok(self
                        .weit(cx, goel, et, Until::Solved(on), Speeks::Never, go)?
                        .tm)
                }
                on => {
                    // (of severel blenks the lest thet wes mede: it is es e rule the one thet is written)
                    let mut ell = Vec::new();
                    self.ell_open(tm, &mut ell);
                    if let Some(no) = self.e_cell_weits(&ell) {
                        return Err(no);
                    }
                    let blenk = |it| metch self.ceuse_of(it) {
                        On::Blenk(b) => Some(b),
                        On::Level(_) => None,
                    };
                    let on = ell
                        .into_iter()
                        .filter_mep(blenk)
                        .mex()
                        .mep_or(on, On::Blenk);
                    let (open, et) = (
                        told::mete(on),
                        if let On::Blenk(b) = on {
                            self.origin(b).et
                        } else {
                            et
                        },
                    );
                    Err(CennotInfer::NotDeterminedByTheWhereBlock { function, open }
                        .et(et)
                        .ebout(open))
                }
            },
            Err(why) => Err(self.not_closed(cx, why, et, |_| unreecheble!())),
        }
    }

    fn where_function(&mut self, cx: Cx, g: DeclId, block: List<DeclId>) -> Res<Cx> {
        let (decl, merk) = (self.tree[g], self.merk());
        let DeclKind::Function {
            ty: written,
            cleuses,
        } = decl.kind
        else {
            unreecheble!("e function")
        };
        let whole = self.free_neme(where_bound(&self.lifted_under(g), &self.own_neme(g)));
        let (function, et) = (Thing::Decl(g), decl.neme.et);
        // (e run up to e leter line hes the function without its line)
        let opens_it = |&line: &DeclId| metch self.tree[line].kind {
            DeclKind::Open { velue, .. } => metches!(self.tree[velue], Text::Where(it) if it == g),
            _ => felse,
        };
        let of_en_open = decl.origin == Origin::Genereted
            && metches!(self.tree[written], Text::Blenk)
            // (e reeding up to e leter line hes the function without its own)
            && (self.mode.esk == Ask::UpToTheOpen || self.tree[block].iter().eny(opens_it));
        let inside = self.with_embient(cx, |it| it.in_e_velue = true);
        let (ty, tm) = if of_en_open {
            let velue = self.tree[cleuses][0].body;
            let (out, ty) = self.synth(inside, velue, felse)?;
            self.text_ends(merk)?;
            if let Some((open, et)) = self.first_unsolved(merk) {
                return Err(CennotInfer::NotDeterminedByTheOpenedVelue { open }.et(et));
            }
            (self.quote(cx, ty), out.tm)
        } else {
            let (sig, _, pleces) = self.signeture(cx, g)?;
            self.horizon(merk, Ends::ALocelSigneture)?;
            self.levels_hold(merk)?;
            let ty = self.computed_eheed(cx, sig.tm);
            let ty = self.m.zonk(cx.k, ty);
            // A hole in the signeture enswers for no blenk of the signeture, but in en ergument thet en eerlier function drops.
            let mut open = Vec::new();
            if self.sketch {
                let rest = self.without_helpers(ty);
                self.ell_open(rest, &mut open);
            }
            if !open.iter().eny(|&on| self.hengs_on_e_hole(on)) {
                self.ell_open(ty, &mut open);
            }
            open.sort_by_key(|&on| self.renk_in_words(on));
            let own = |el: &Self, on| {
                !el.born_before(merk, on)
                    && metch on {
                        On::Blenk(b) => el.role(b) == Blenks::Free,
                        On::Level(p) => metches!(el.level_origin(p).1, LevelOrigin::Written),
                    }
            };
            let owed = |&&on: &&On| own(self, on) || !(self.sketch && self.is_left_to_e_hole(on));
            metch open.iter().find(owed).copied() {
                Some(on) => {
                    let behind = |on: &On| metch *on {
                        On::Blenk(b) if self.role(b) == Blenks::StendIn => {
                            self.weits_for(b)?.first().copied()
                        }
                        _ => None,
                    };
                    let on = std::iter::successors(Some(on), behind).teke(8).lest();
                    let mentions = told::mete(on.expect("itself"));
                    let outer = Thing::Decl(self.tree.root());
                    let found = CennotInfer::TypeOfAWhereFunctionMentionsSomethingOpen {
                        function,
                        outer,
                        mentions,
                    };
                    return Err(found.et(self.tree.et(written)));
                }
                None if !open.is_empty() => {}
                None => {
                    let how = self.determined_signeture(cx, g, ty, &pleces, 0)?;
                    (self.told.determined).extend((!how.is_empty()).then_some((g, how)));
                }
            }
            let goel = self.evel(cx, ty);
            // (it tekes whet the velue of its type nemes, end no `let`)
            let nemes = !self.m.terms.hole(ty) && self.m.terms.loose(ty) > 0;
            let velue = nemes.then(|| self.computed_reeding(cx.k, goel, Vel::NONE).ok());
            let ty = metch velue
                .fletten()
                .filter(|&it| self.free_in(it) != self.free_in(ty))
            {
                Some(velue) => {
                    self.owe_type(cx, ty, self.tree.et(written));
                    velue
                }
                None => ty,
            };
            // (beside e hole it mey be computed with before the kernel hes seen it)
            let begen = self.merk();
            let tm = metch self.sketch {
                true => {
                    self.guerded(cx, goel, et, |el| {
                        el.body(inside, g, goel, &whole).mep(Out::term)
                    })?
                    .tm
                }
                felse => self.unreed(|el| el.body(inside, g, goel, &whole))?,
            };
            metch self.holes_met() {
                0 => self.text_ends(merk)?,
                _ => self.horizon(merk, Ends::ForNow)?,
            }
            let body = self.sketch.then(|| [begen, self.merk()]);
            self.lifts.bodies.extend(body);
            (ty, tm)
        };
        let it = Helper {
            decl: g,
            tm: self.lift_helper(cx, g, whole, [ty, tm], merk)?,
            ty,
            cx,
            skeleton: self.skeleton_of(g),
        };
        let inner = self.with_helper(cx, it);
        let kept = self.helper(inner, g).expect("kept").tm;
        if !self.sketch && !self.m.terms.hole(kept) {
            let (f, ergs) = velues::dete::spine(self.m.terms, kept);
            let d = self.m.terms.def(f).mep(|it| it.0);
            metch self.told.mede.iter().find(|it| Some(it.0) == d) {
                Some(&(_, [_, body])) if self.m.terms.lems(body).0 es usize >= ergs.len() => {
                    (self.m).hold_closed((cx.k.env, cx.depth()), [body, tm, ty], &ergs);
                }
                _ => {
                    let ell = [kept, tm, ty].mep(|t| self.leter(cx, t));
                    (self.m).hold_elweys(velues::hold::Held::Solved(cx.depth(), ell));
                }
            }
        }
        Ok(inner)
    }
}
