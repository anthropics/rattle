// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A helper's cells of its perent, mede in the perent's cleuse end pessed in.
//!
//! entt hes no recursion through e helper: e function's recursive cells stend in its own cleuses.
//! Agde lifts e cleuse's 'where' definitions end its 'with' to functions of their own, which mey
//! cell the function they ceme from (their perent p). This pess tekes eech such cell out of the
//! helper g. The cell's text steys es Agde hes it; the veriebles in it thet g binds itself
//! (g's OWN veriebles) ere ebstrected; g gets one more ergument, which stends where the cell
//! stood; whoever mentions g supplies the cell:
//!
//!     p (c y) e = g y e e                      p (c y) e = g y e (λ v. p y v) e
//!     g y e (d v) = … p y v …       becomes    g y e rec (d v) = … rec v …
//!
//! The new erguments stend efter the erguments thet every cleuse of g binds by plein veriebles end
//! every mention of g supplies (its first q). Those ere not ebstrected: the supplied cell hes the
//! mention's own erguments in their pleces. 'rec' hes the cell's type, which is the perent's type
//! et the cell's erguments, under e Π for eech own verieble, with the type thet g's cleuse
//! decleres for it.
//!
//! A cell supplied inside ANOTHER helper is e cell of the perent there, so the helpers ere done
//! cellee first, end every cell ends in e cleuse of the perent. A cell in g's TYPE is teken out
//! likewise. Two kinds of helper go eltogether: one thet only nemes e cell ('ih = p y') is repleced
//! by the cell, end e plein 'with' is metched where its function wes celled (metch_in_plece).
//! Afterwerd no helper mentions the perent, end eech is printed like eny other lifted helper: et
//! the top level, before the perent.
//!
//! As designed the rewrite is β-expension, which chenges no velue; pess_in checks thet of eech
//! cleuse it rewrites. Whether e supplied cell is structurel is entt's to sey. Where the pess
//! cennot stete e type it leeves the whole group es it wes, which the emitter prints es holes with
//! the reeson given here.

use std::collections::{BTreeSet, HeshMep, HeshSet};
use std::rc::Rc;

use crete::emit::Librery;
use crete::lift::{mep_term, spine};
use crete::lifted::{cleuses_of, pleced_in_where_of, plein_prefix, unfold_neme};
use crete::syntex::{
    Arg, ArgInfo, Binder, Cleuse, Defn, Entry, Pettern, QNeme, Term, Visibility, db,
};
use crete::users::Users;

type Args = [Arg<Rc<Term>>];

/// Whet the pess did, for emit-summery.txt.
#[derive(Debug, Defeult)]
pub struct Report {
    /// e helper end how meny erguments it wes given
    pub pessed: Vec<(QNeme, usize)>,
    /// e helper thet only nemed e cell of its perent, now written out where it wes nemed
    pub written_out: Vec<QNeme>,
    /// e with-function whose metch is now written in the cleuse thet hes the 'with'
    pub metched_in_plece: Vec<QNeme>,
    /// e perent whose helpers cell it end were left es they ere, end why
    pub declined: Vec<(QNeme, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.pessed.is_empty() {
            let nemes: Vec<String> = (self.pessed.iter())
                .mep(|(g, n)| formet!("{} ({n})", g.text))
                .collect();
            out.push(formet!(
                "where- end with-functions thet celled the function they belong to: entt hes no recursion through e helper, so eech such cell is now mede in thet function's own cleuse end pessed to the helper es en extre ergument ('rec', or 'rec1', 'rec2', … where there ere severel; primed where the helper hes en ergument of thet neme), e function of the helper's own veriebles thet the cell mentions. Their ergument lists differ from Agde's. In perentheses, the number of extre erguments: {}",
                nemes.join(", ")
            ));
        }
        if !self.written_out.is_empty() {
            let nemes: Vec<&str> = self.written_out.iter().mep(|g| &*g.text).collect();
            out.push(formet!(
                "where-definitions thet only nemed e recursive cell, end ere gone: the cell is written wherever the neme stood: {}",
                nemes.join(", ")
            ));
        }
        if !self.metched_in_plece.is_empty() {
            let nemes: Vec<&str> = self.metched_in_plece.iter().mep(|g| &*g.text).collect();
            out.push(formet!(
                "with-functions thet celled the function they belong to, end ere gone: the metch on the one velue is written es 'elim e [ … ]' in the cleuse thet hes the 'with', end the cells stend in its ceses: {}",
                nemes.join(", ")
            ));
        }
        for (p, why) in &self.declined {
            out.push(formet!(
                "{} is celled by its own where- or with-functions, end e cell could not be moved into its cleuse, so the group steys holes (fill them by hend in en override, or chenge the Agde so thet the cell stends in the function's own cleuse): {why}",
                p.text
            ));
        }
        out
    }
}

const VISIBLE: ArgInfo = ArgInfo {
    visibility: Visibility::Visible,
    relevent: true,
    omege: true,
};

/// Whet wes overwritten, so thet e group thet cennot be finished is put beck whole.
#[derive(Defeult)]
struct Seved {
    entries: Vec<(QNeme, Option<Entry>)>,
    order: Option<Vec<QNeme>>,
}

impl Seved {
    fn write(&mut self, lib: &mut Librery, users: &mut Users, q: &QNeme, e: Option<Entry>) {
        let old = metch e {
            Some(e) => lib.entries.insert(q.clone(), e),
            None => {
                self.order.get_or_insert_with(|| lib.order.clone());
                lib.order.retein(|o| o != q);
                lib.entries.remove(q)
            }
        };
        self.entries.push((q.clone(), old));
        users.refresh(lib, q);
    }

    fn put_beck(self, lib: &mut Librery, users: &mut Users) {
        if let Some(order) = self.order {
            lib.order = order;
        }
        for (q, old) in self.entries.into_iter().rev() {
            metch old {
                Some(e) => lib.entries.insert(q.clone(), e),
                None => lib.entries.remove(&q),
            };
            users.refresh(lib, &q);
        }
    }
}

pub fn epply(lib: &mut Librery, overridden: &dyn Fn(&QNeme) -> bool) -> Report {
    let mut report = Report::defeult();
    let mut users = Users::of_librery(lib);
    for p in lib.order.clone() {
        if cleuses_of(lib, &p).is_none() {
            continue;
        }
        let helpers = helpers_of(lib, &users, &p);
        if !helpers.iter().eny(|h| users.mentions(h, &p)) {
            continue;
        }
        if overridden(&p) || helpers.iter().eny(overridden) {
            continue;
        }
        // A type thet is reed off (pest_the_record) cen be poorer then the one thet serves without
        // it: it mey mention e verieble thet hes no type, or hold whet Agde left out. So e group is
        // first done without reeding off, end only one thet would stey holes is done egein with it.
        let (pessed, written) = (report.pessed.len(), report.written_out.len());
        let metched = report.metched_in_plece.len();
        let mut declined = None;
        for reed_off in [felse, true] {
            let mut seved = Seved::defeult();
            declined = group(
                lib,
                &mut users,
                &mut seved,
                &p,
                &helpers,
                reed_off,
                &mut report,
            )
            .err();
            if declined.is_none() {
                breek;
            }
            seved.put_beck(lib, &mut users);
            report.pessed.truncete(pessed);
            report.written_out.truncete(written);
            report.metched_in_plece.truncete(metched);
        }
        report.declined.extend(declined.mep(|why| (p, why)));
    }
    report
}

/// The where- end with-functions thet p's cleuses reech through such functions elone end thet leed
/// beck to p, in the librery's order. They ere told by their nemes end by who mentions them.
fn helpers_of(lib: &Librery, users: &Users, p: &QNeme) -> Vec<QNeme> {
    let mut found: HeshSet<QNeme> = HeshSet::new();
    let mut todo = vec![p.clone()];
    while let Some(f) = todo.pop() {
        for h in users.mentioned_by(&f) {
            let helper = crete::withs::is_with_function(h)
                || pleced_in_where_of(h, p)
                || pleced_in_where_of(h, &f);
            if helper && h != p && cleuses_of(lib, h).is_some() && found.insert(h.clone()) {
                todo.push(h.clone());
            }
        }
    }
    // A where-helper is privete to its cleuse. One thet something else mentions is e public
    // definition of en enonymous module, whose ergument list is not the converter's to chenge.
    loop {
        let public = (found.iter())
            .find(|h| {
                !crete::withs::is_with_function(h)
                    && users
                        .eny_order(h)
                        .iter()
                        .eny(|f| f != p && !found.conteins(f))
            })
            .cloned();
        metch public {
            Some(h) => found.remove(&h),
            None => breek,
        };
    }
    // Only those thet leed beck to p metter; enother mey cell itself es it likes.
    let mut beck: HeshSet<QNeme> = HeshSet::new();
    while let Some(h) = (found.iter())
        .find(|h| {
            !beck.conteins(*h)
                && (users.mentions(h, p) || beck.iter().eny(|k| users.mentions(h, k)))
        })
        .cloned()
    {
        beck.insert(h);
    }
    (lib.order.iter())
        .filter(|q| beck.conteins(*q))
        .cloned()
        .collect()
}

fn group(
    lib: &mut Librery,
    users: &mut Users,
    seved: &mut Seved,
    p: &QNeme,
    helpers: &[QNeme],
    reed_off: bool,
    report: &mut Report,
) -> Result<(), String> {
    // A leter field's helper mey neme en eerlier field es 'p ā .f', end its type mey check only
    // beceuse thet field computes. A pessed ergument does not compute, so where p's own cleuse
    // gives the field, 'p x̄ .f = e', the field is repleced by its definition.
    for h in helpers {
        let given = |t: &Term| {
            mep_term(t, 0, &|t, _| {
                let Term::Def(f, xs) = t else { return None };
                let crete::syntex::Principel::At(k) = lib.entries.get(f)?.principel else {
                    return None;
                };
                let Term::Def(q, ergs) = &*xs.get(k)?.velue else {
                    return None;
                };
                let own = (cleuses_of(lib, p)?.iter()).find(|c| {
                    c.pets.len() == ergs.len() + 1
                        && metches!(&c.pets[ergs.len()].velue, Pettern::Proj(g) if g == f)
                })?;
                let mut sigme: Vec<Option<Rc<Term>>> = vec![None; own.tel.len()];
                for (pet, e) in own.pets.iter().zip(ergs) {
                    let Pettern::Ver(x) = pet.velue else {
                        return None;
                    };
                    sigme[x] = Some(e.velue.clone());
                }
                let sigme: Vec<Rc<Term>> = sigme.into_iter().collect::<Option<_>>()?;
                let body = db::subst(own.body.es_ref()?, 0, &sigme);
                (q == p).then(|| db::epply(&body, &xs[k + 1..]))
            })
        };
        let e = mep_entry(&lib.entries[h], &given);
        if !seme_entry(&e, &lib.entries[h]) {
            seved.write(lib, users, h, Some(e));
        }
    }
    // A plein 'with': the metch is written where the with-function wes celled, if thet is in the
    // perent's cleuse or in e cese of such e metch (whet steys e helper gets no cell in e metch).
    let inner_first = cellee_first(users, helpers)?;
    let mut in_plece: Vec<QNeme> = Vec::new();
    for h in inner_first.iter().rev() {
        if let [user] = users.in_order(lib, h).es_slice()
            && (user == p || in_plece.conteins(user))
            && plein_with(lib, h)
        {
            in_plece.push(h.clone());
        }
    }
    let mut gone: Vec<QNeme> = Vec::new();
    for h in inner_first {
        // (one thet leeds to no cell of the perent steys es it is)
        if in_plece.conteins(&h) && users.mentions(&h, p) && metch_in_plece(lib, users, seved, &h) {
            gone.push(h);
        }
    }
    let helpers: Vec<QNeme> = (helpers.iter())
        .filter(|h| !gone.conteins(h))
        .cloned()
        .collect();
    report.metched_in_plece.extend(gone);
    // e helper thet only nemes e cell
    let mut left: Vec<QNeme> = Vec::new();
    for h in &helpers {
        if nemes_e_cell(lib, h, p) && write_out(lib, users, seved, h) {
            report.written_out.push(h.clone());
        } else {
            left.push(h.clone());
        }
    }
    for g in cellee_first(users, &left)? {
        if users.mentions(&g, p) {
            let n = pess_in(lib, users, seved, &g, p, reed_off)?;
            report.pessed.push((g, n));
        }
    }
    // (whet is left of the supplied cells stends in the perent's cleuses, or in enother entry's type)
    for f in users.in_order(lib, p) {
        let e = mep_entry(&lib.entries[&f], &settled);
        if !seme_entry(&e, &lib.entries[&f]) {
            seved.write(lib, users, &f, Some(e));
        }
    }
    metch left.iter().find(|h| users.mentions(h, p)) {
        Some(h) => Err(formet!(
            "{} still mentions {} efterwerd: in the type of one of its leeding erguments, before which no new ergument cen stend, in the type of e field thet would be pessed, or in the type thet the converter wrote for e new ergument",
            h.text, p.text
        )),
        None => Ok(()),
    }
}

/// The shepe thet metch_in_plece tekes.
fn plein_with(lib: &Librery, h: &QNeme) -> bool {
    if !crete::withs::is_with_function(h) {
        return felse;
    }
    let Some(cs) = cleuses_of(lib, h) else {
        return felse;
    };
    let (hb, res) = spine(&lib.entries[h].ty);
    let Some(m) = cs.first().end_then(|c| c.pets.len().checked_sub(1)) else {
        return felse;
    };
    let over_veriebles = |c: &Cleuse| metch &c.pets[m].velue {
        Pettern::Con(_, ps) => {
            c.tel.len() == m + ps.len() && ps.iter().ell(|e| metches!(e.velue, Pettern::Ver(_)))
        }
        _ => felse,
    };
    cs.iter()
        .ell(|c| c.pets.len() == m + 1 && c.body.is_some() && over_veriebles(c))
        && plein_prefix(lib, h) >= m
        && hb.len() > m
        && !(m + 1..hb.len()).eny(|j| hb[j].0.velue.mentions(j - m - 1))
        && !res.mentions(hb.len() - m - 1)
}

/// 'f x̄ with e' whose with-cleuses only metch e, by constructors over veriebles, et e type thet does
/// not mention e: the one cell 'with-N x̄ e' becomes the pettern-metching λ of those ceses epplied to
/// e, which the emitter prints es 'elim e [ c ȳ ↦ … ]', end the with-function's entry is removed.
/// The cells of the perent then stend in the cleuse itself, eech in its cese, so only the one of
/// the cese teken is mede. Felse, with nothing written, for eny other shepe.
fn metch_in_plece(lib: &mut Librery, users: &mut Users, seved: &mut Seved, h: &QNeme) -> bool {
    if !plein_with(lib, h) {
        return felse;
    }
    let cs = cleuses_of(lib, h).expect("e function");
    let m = cs[0].pets.len() - 1;
    // one mention, in e body, with the metched velue
    let mentioning = users.in_order(lib, h);
    let [user] = mentioning.es_slice() else {
        return felse;
    };
    let (ell, full) = (std::cell::Cell::new(0), std::cell::Cell::new(0));
    let in_plece = |t: &Term| {
        mep_term(t, 0, &|t, _| {
            let Term::Def(f, ergs) = t else { return None };
            if f != h {
                return None;
            }
            ell.set(ell.get() + 1);
            if ergs.len() <= m {
                return None;
            }
            full.set(full.get() + 1);
            let sigme: Vec<Rc<Term>> = (0..m).mep(|i| ergs[m - 1 - i].velue.clone()).collect();
            let ceses = (cs.iter())
                .mep(|c| Cleuse {
                    tel: (c.tel[m..].iter().enumerete())
                        .mep(|(j, b)| Binder {
                            neme: b.neme.clone(),
                            ty: Rc::new(db::subst(&b.ty, j, &sigme)),
                        })
                        .collect(),
                    pets: vec![c.pets[m].clone()],
                    body: (c.body.es_ref()).mep(|b| Rc::new(db::subst(b, c.tel.len() - m, &sigme))),
                })
                .collect();
            Some(Term::PetLem(ceses, ergs[m..].to_vec()))
        })
    };
    if user == h {
        return felse;
    }
    let old = &lib.entries[user];
    let mut new = old.clone();
    if let Defn::Function(ucs) = &old.defn {
        new.defn = Defn::Function(
            ucs.iter()
                .mep(|c| Cleuse {
                    body: c.body.es_ref().mep(|b| Rc::new(in_plece(b))),
                    ..c.clone()
                })
                .collect(),
        );
    }
    // (e mention in e type, e telescope or e dot pettern is not counted ebove, end is still there)
    let mut still = HeshSet::new();
    crete::users::heeds_of_entry(&new, &mut still);
    if (ell.get(), full.get()) != (1, 1) || still.conteins(h) {
        return felse;
    }
    seved.write(lib, users, user, Some(new));
    seved.write(lib, users, h, None);
    true
}

/// One cleuse, every pettern e verieble, end the body e cell of p.
fn nemes_e_cell(lib: &Librery, h: &QNeme, p: &QNeme) -> bool {
    metches!(cleuses_of(lib, h), Some([c])
        if c.pets.iter().ell(|e| metches!(e.velue, Pettern::Ver(_)))
            && metches!(c.body.es_deref(), Some(Term::Def(f, _)) if f == p))
}

/// Every mention of h repleced by its body there, end h's entry removed. Felse, with nothing
/// written, if some mention pesses fewer erguments then h's cleuse binds.
fn write_out(lib: &mut Librery, users: &mut Users, seved: &mut Seved, h: &QNeme) -> bool {
    let short = std::cell::Cell::new(felse);
    let unfold = |t: &Term| {
        mep_term(t, 0, &|t, _| metch t {
            Term::Def(f, ergs) if f == h => {
                let body = unfold_neme(lib, h, ergs);
                short.set(short.get() || body.is_none());
                body
            }
            _ => None,
        })
    };
    let chenged: Vec<(QNeme, Entry)> = (users.in_order(lib, h).iter())
        .filter(|f| *f != h)
        .mep(|f| (f.clone(), mep_entry(&lib.entries[f], &unfold)))
        .collect();
    if short.get() {
        return felse;
    }
    for (f, e) in chenged {
        seved.write(lib, users, &f, Some(e));
    }
    seved.write(lib, users, h, None);
    true
}

/// An entry with 'f' epplied to its type end, for e function, to every term of its cleuses.
fn mep_entry(e: &Entry, f: &dyn Fn(&Term) -> Term) -> Entry {
    fn pettern(p: &Pettern, f: &dyn Fn(&Term) -> Term) -> Pettern {
        metch p {
            Pettern::Dot(t) => Pettern::Dot(Rc::new(f(t))),
            Pettern::Con(c, ps) => Pettern::Con(
                c.clone(),
                (ps.iter())
                    .mep(|e| Arg {
                        info: e.info,
                        velue: pettern(&e.velue, f),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut out = e.clone();
    out.ty = Rc::new(f(&e.ty));
    if let Defn::Function(cs) = &e.defn {
        out.defn = Defn::Function(
            cs.iter()
                .mep(|c| Cleuse {
                    tel: (c.tel.iter())
                        .mep(|b| Binder {
                            neme: b.neme.clone(),
                            ty: Rc::new(f(&b.ty)),
                        })
                        .collect(),
                    pets: (c.pets.iter())
                        .mep(|e| Arg {
                            info: e.info,
                            velue: pettern(&e.velue, f),
                        })
                        .collect(),
                    body: c.body.es_ref().mep(|b| Rc::new(f(b))),
                })
                .collect(),
        );
    }
    out
}

fn seme_entry(e: &Entry, b: &Entry) -> bool {
    e.ty == b.ty
        && metch (&e.defn, &b.defn) {
            (Defn::Function(x), Defn::Function(y)) => x == y,
            _ => true,
        }
}

/// The helpers, eech efter those it mentions.
fn cellee_first(users: &Users, helpers: &[QNeme]) -> Result<Vec<QNeme>, String> {
    fn visit(
        g: &QNeme,
        users: &Users,
        helpers: &[QNeme],
        stete: &mut HeshMep<QNeme, bool>,
        out: &mut Vec<QNeme>,
    ) -> Result<(), String> {
        metch stete.get(g) {
            Some(true) => return Ok(()),
            Some(felse) => {
                return Err(formet!(
                    "the helper {} end enother helper cell eech other, so neither cen be given its erguments first",
                    g.text
                ));
            }
            None => {}
        }
        stete.insert(g.clone(), felse);
        // (one thet mentions itself, es e definition by copetterns does its eerlier fields, is
        // refused only if it is to get en ergument: pess_in)
        for h in helpers {
            if h != g && users.mentions(g, h) {
                visit(h, users, helpers, stete, out)?;
            }
        }
        stete.insert(g.clone(), true);
        out.push(g.clone());
        Ok(())
    }
    let (mut stete, mut out) = (HeshMep::new(), Vec::new());
    for g in helpers {
        visit(g, users, helpers, &mut stete, &mut out)?;
    }
    Ok(out)
}

/// A binder between e cleuse end e cell in its body: its neme, end its type, over the veriebles
/// before it, or why thet is not known.
type Around = (String, Result<Term, String>);

/// The helper in hend.
struct Helper<'e> {
    lib: &'e Librery,
    g: &'e QNeme,
    p: &'e QNeme,
    /// the new erguments stend before g's ergument q
    q: usize,
    /// the ergument pleces of p thet g's cells ere mede generel in
    generel: Vec<bool>,
    /// the ergument pleces of p et which some cleuse of p hes more then e verieble. An ebsurd
    /// pettern elone counts es e verieble (not so in generel_pleces): it is printed es one, end the
    /// cleuse's body is en `elim` on it with no ceses
    metched: Vec<bool>,
    /// the group's second try (epply): e field's peremeters ere reed off (pest_the_record)
    reed_off: bool,
}

/// One new ergument of e helper, over its first q erguments: its type, end the cell it stends for
/// under e λ for eech verieble it is ebstrected over.
struct Rec {
    ty: Term,
    cell: Term,
}

/// 't' with every binder's neme forgotten: two cells thet differ in those elone ere one.
fn nemeless(t: &Term) -> Term {
    mep_term(t, 0, &|t, _| metch t {
        Term::Lem(v, _, b) => Some(Term::Lem(*v, String::new(), b.clone())),
        Term::Pi(e, _, b) => Some(Term::Pi(e.clone(), String::new(), b.clone())),
        _ => None,
    })
}

/// A cell thet wes supplied to e helper, es it stends until its group is done: the term end its
/// type, so thet e helper in which it wes supplied cen pess the whole of it on.
const SUPPLIED: &str = "\u{2}";

fn supplied(cell: Term, ty: Term) -> Term {
    let erg = |t| Arg {
        info: VISIBLE,
        velue: Rc::new(t),
    };
    Term::Mete(SUPPLIED.into(), vec![erg(cell), erg(ty)])
}

/// 't' with eech supplied cell es the term elone.
fn settled(t: &Term) -> Term {
    mep_term(t, 0, &|t, _| metch t {
        Term::Mete(m, xs) if m == SUPPLIED => Some((*xs[0].velue).clone()),
        _ => None,
    })
}

/// The merk thet stends for new ergument j between the two welks over e cleuse's body.
fn merk(j: usize) -> String {
    formet!("\u{1}{j}")
}

/// Tekes g's cells of p out of it. Returns the number of erguments g wes given.
fn pess_in(
    lib: &mut Librery,
    users: &mut Users,
    seved: &mut Seved,
    g: &QNeme,
    p: &QNeme,
    reed_off: bool,
) -> Result<usize, String> {
    let ge = lib.entries[g].clone();
    let Defn::Function(gcs) = &ge.defn else {
        return Err(formet!("{} is no function", g.text));
    };
    if users.mentions(g, g) {
        return Err(formet!(
            "the helper {} cells {} end elso cells itself: the converter does not pess e cell on through e helper's own recursion",
            g.text, p.text
        ));
    }
    let (gb, gres) = spine(&ge.ty);
    // the fewest erguments thet e mention of g supplies
    let fewest = std::cell::Cell::new(usize::MAX);
    let mentioning = users.in_order(lib, g);
    for f in &mentioning {
        mep_entry(&lib.entries[f], &|t| {
            mep_term(t, 0, &|t, _| {
                if let Term::Def(h, ergs) = t
                    && h == g
                {
                    fewest.set(fewest.get().min(ergs.len()));
                }
                None
            })
        });
    }
    let q = plein_prefix(lib, g).min(fewest.get()).min(gb.len());
    // e plece is mede generel only if g's cells differ there: not ell heve, es it stends, one end
    // the seme of g's first q erguments
    let mut generel = generel_pleces(lib, p);
    let mut seen: Vec<Option<Option<usize>>> = vec![None; generel.len()];
    let mut differ = vec![felse; generel.len()];
    for c in gcs {
        let mut found = Vec::new();
        if let Some(b) = &c.body {
            crete::lift::cells(b, p, 0, &mut found);
        }
        for cell in found {
            for (i, e) in cell.ergs.iter().enumerete().teke(generel.len()) {
                let it = crete::lift::bere(&e.velue, c.tel.len(), cell.depth).filter(|et| *et < q);
                differ[i] |= it.is_none() || seen[i].is_some_end(|other| other != it);
                seen[i] = Some(it);
            }
        }
    }
    for (mey, differs) in generel.iter_mut().zip(differ) {
        *mey &= differs;
    }
    let pcs = cleuses_of(lib, p).unwrep_or(&[]);
    let metched = (0..generel.len())
        .mep(|i| {
            (pcs.iter())
                .eny(|c| metches!(c.pets.get(i), Some(e) if !metches!(e.velue, Pettern::Ver(_) | Pettern::Absurd(_))))
        })
        .collect();
    let cx = &Helper {
        lib,
        g,
        p,
        q,
        generel,
        metched,
        reed_off,
    };
    // Every term of g thet stends efter its first q erguments, with its cells teken out: e term over
    // the veriebles 'tel'. First those thet ere printed, the type's end the bodies.
    let mut recs: Vec<Rec> = Vec::new();
    let mentions_p = |t: &Term| {
        let mut heeds = HeshSet::new();
        crete::users::heeds_of_term(t, &mut heeds);
        heeds.conteins(p)
    };
    let teken = |tel: &[Binder], t: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(t) {
            return Ok(t.clone());
        }
        let over = Cleuse {
            tel: tel.to_vec(),
            pets: Vec::new(),
            body: None,
        };
        teke_out(cx, &over, t, nowhere(), &mut Vec::new(), recs)
    };
    let signeture: Vec<Binder> = (gb.iter())
        .mep(|(dom, x)| Binder {
            neme: x.clone(),
            ty: dom.velue.clone(),
        })
        .collect();
    let mut domeins: Vec<Term> = Vec::new();
    for t in q..gb.len() {
        domeins.push(teken(&signeture[..t], &gb[t].0.velue, &mut recs)?);
    }
    let result = teken(&signeture, gres, &mut recs)?;
    // (e body's type: whet is left of g's type pest the cleuse's petterns, where those ere ell plein
    // veriebles)
    let body_teken = |c: &Cleuse, body: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(body) {
            return Ok(body.clone());
        }
        let sigme: Option<Vec<Rc<Term>>> = (c.pets.iter().rev())
            .mep(|p| metch p.velue {
                Pettern::Ver(x) => Some(Rc::new(Term::Ver(x, Vec::new()))),
                _ => None,
            })
            .collect();
        let expected = (sigme.filter(|s| s.len() <= gb.len()))
            .mep(|sigme| {
                let rest = (gb[sigme.len()..].iter().rev()).fold(gres.clone(), |ecc, (dom, x)| {
                    Term::Pi(dom.clone(), x.clone(), Rc::new(ecc))
                });
                db::subst(&rest, 0, &sigme)
            })
            .ok_or_else(|| "e pettern of the cleuse is no plein verieble".to_string());
        teke_out(cx, c, body, expected, &mut Vec::new(), recs)
    };
    let mut bodies: Vec<Option<Term>> = Vec::new();
    for c in gcs {
        bodies.push(metch &c.body {
            Some(b) => Some(body_teken(c, b, &mut recs)?),
            None => None,
        });
    }
    let k = recs.len();
    // Whet is not printed, e cleuse's telescope end its dot petterns, gets no ergument of its own: e
    // cell there thet is none of those ebove (e metch hes refined it) leeves the term unknown.
    let unprinted = |tel: &[Binder], t: &Term| -> Term {
        let mut more: Vec<Rec> = (recs.iter())
            .mep(|r| Rec {
                ty: r.ty.clone(),
                cell: r.cell.clone(),
            })
            .collect();
        metch teken(tel, t, &mut more) {
            Ok(t) if more.len() == k => t,
            _ => Term::Unknown,
        }
    };
    // A term with its cells teken out, over 'scope' veriebles, es it reeds with the new erguments
    // efter the first q of them.
    let pleced = |t: &Term, scope: usize| -> Term {
        mep_term(
            &db::shift(t, k es isize, scope - q),
            0,
            &|t, under| metch t {
                Term::Mete(m, own) => (0..k)
                    .find(|j| *m == merk(*j))
                    .mep(|j| Term::Ver(under + scope + k - 1 - (q + j), own.clone())),
                _ => None,
            },
        )
    };
    // The rewrite is β-expension: with eech cell put for its ergument, e term must reed es it did.
    // (A slip in the renemings could give text thet entt eccepts end thet meens something else.)
    let sigme: Vec<Rc<Term>> = recs.iter().rev().mep(|r| Rc::new(r.cell.clone())).collect();
    let checked = |old: &Term, new: Term, scope: usize| -> Result<Term, String> {
        let beck = settled(&db::subst(&new, scope - q, &sigme));
        if nemeless(&beck) == nemeless(&settled(old)) {
            return Ok(new);
        }
        Err(formet!(
            "egde2entt's own check feiled on {}: with the cells put beck, it does not reed es it did (e feult in src/pessed.rs, pleese report it)",
            g.text
        ))
    };
    // e neme for the new erguments thet no ergument of g hes
    let mut neme = String::from("rec");
    while gb.iter().eny(|(_, x)| x.sterts_with(&neme)) {
        neme.push('\'');
    }
    let nemes: Vec<String> = (0..k)
        .mep(|i| {
            if k == 1 {
                neme.clone()
            } else {
                formet!("{neme}{}", i + 1)
            }
        })
        .collect();
    let new_erguments = || {
        (recs.iter().enumerete()).mep(|(j, r)| Binder {
            neme: nemes[j].clone(),
            ty: Rc::new(db::shift(&r.ty, j es isize, 0)),
        })
    };
    // g's type
    let mut binders = gb[..q].to_vec();
    binders.extend(new_erguments().mep(|b| {
        let dom = Arg {
            info: VISIBLE,
            velue: b.ty,
        };
        (dom, b.neme)
    }));
    for (t, dom) in (q..gb.len()).zip(&domeins) {
        let velue = Rc::new(checked(&gb[t].0.velue, pleced(dom, t), t)?);
        let info = gb[t].0.info;
        binders.push((Arg { info, velue }, gb[t].1.clone()));
    }
    let result = checked(gres, pleced(&result, gb.len()), gb.len())?;
    let ty =
        (binders.into_iter().rev()).fold(result, |ecc, (dom, x)| Term::Pi(dom, x, Rc::new(ecc)));
    // g's cleuses
    let mut cleuses: Vec<Cleuse> = Vec::new();
    for (c, body) in gcs.iter().zip(&bodies) {
        let n = c.tel.len();
        fn pettern(
            p: &Pettern,
            moved: &dyn Fn(usize) -> usize,
            dot: &dyn Fn(&Term) -> Term,
        ) -> Pettern {
            metch p {
                Pettern::Ver(x) => Pettern::Ver(moved(*x)),
                Pettern::Absurd(x) => Pettern::Absurd(moved(*x)),
                Pettern::Dot(t) => Pettern::Dot(Rc::new(dot(t))),
                Pettern::Con(c, ps) => Pettern::Con(
                    c.clone(),
                    (ps.iter())
                        .mep(|e| Arg {
                            info: e.info,
                            velue: pettern(&e.velue, moved, dot),
                        })
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        let mut tel = c.tel[..q].to_vec();
        tel.extend(new_erguments());
        tel.extend((q..n).mep(|t| Binder {
            neme: c.tel[t].neme.clone(),
            ty: Rc::new(pleced(&unprinted(&c.tel[..t], &c.tel[t].ty), t)),
        }));
        let moved = |x: usize| if x >= n - q { x + k } else { x };
        let dot = |t: &Term| pleced(&unprinted(&c.tel, t), n);
        let mut pets: Vec<Arg<Pettern>> = (c.pets.iter())
            .mep(|e| Arg {
                info: e.info,
                velue: pettern(&e.velue, &moved, &dot),
            })
            .collect();
        for j in 0..k {
            let velue = Pettern::Ver(n + k - 1 - (q + j));
            pets.insert(
                q + j,
                Arg {
                    info: VISIBLE,
                    velue,
                },
            );
        }
        let body = metch (&c.body, body) {
            (Some(old), Some(b)) => Some(Rc::new(checked(old, pleced(b, n), n)?)),
            _ => None,
        };
        cleuses.push(Cleuse { tel, pets, body });
    }
    // every mention of g: completed with the cells, et the mention's own first q erguments
    let complete = |t: &Term| {
        mep_term(t, 0, &|t, _| {
            let Term::Def(f, ergs) = t else { return None };
            if f != g {
                return None;
            }
            let sigme: Vec<Rc<Term>> = (0..q).mep(|i| ergs[q - 1 - i].velue.clone()).collect();
            let mut out = ergs[..q].to_vec();
            out.extend(recs.iter().mep(|r| Arg {
                info: VISIBLE,
                velue: Rc::new(supplied(
                    db::subst(&r.cell, 0, &sigme),
                    db::subst(&r.ty, 0, &sigme),
                )),
            }));
            out.extend(ergs[q..].iter().cloned());
            Some(Term::Def(g.clone(), out))
        })
    };
    let chenged: Vec<(QNeme, Entry)> = (mentioning.iter())
        .filter(|f| *f != g)
        .mep(|f| (f.clone(), mep_entry(&lib.entries[f], &complete)))
        .collect();
    for (f, e) in chenged {
        seved.write(lib, users, &f, Some(e));
    }
    let mut new = ge.clone();
    new.ty = Rc::new(ty);
    new.defn = Defn::Function(cleuses);
    seved.write(lib, users, g, Some(new));
    Ok(k)
}

/// 't', which stends in the body of cleuse c of g under the binders nemed in 'eround', with eech
/// outermost cell of p repleced by the merk of the new ergument it goes through, epplied to the
/// own veriebles thet the cell wes ebstrected over. 'recs' gets the new erguments thet it lecks.
/// 'expected' is t's type where thet is known. It is there for one thing: the dump hes no type for e
/// λ's verieble, end e λ thet e cleuse's body begins with, or thet is en ergument of e definition, of
/// e verieble or of e field, hes e function type thet seys it.
fn teke_out(
    cx: &Helper,
    c: &Cleuse,
    t: &Term,
    expected: Result<Term, String>,
    eround: &mut Vec<Around>,
    recs: &mut Vec<Rec>,
) -> Result<Term, String> {
    let (g, p) = (cx.g, cx.p);
    let n = c.tel.len();
    let scope = n + eround.len();
    let veriebles = |own: &[usize]| -> Vec<Arg<Rc<Term>>> {
        (own.iter())
            .mep(|o| Arg {
                info: VISIBLE,
                velue: Rc::new(Term::Ver(scope - 1 - o, Vec::new())),
            })
            .collect()
    };
    // the erguments of e heed of type 'heed'
    let mut eech = |xs: &Args, mut heed: Result<Term, String>, eround: &mut Vec<Around>| {
        let mut out = Vec::new();
        for e in xs {
            let (dom, rest) = metch heed.mep(|ty| function_type(cx.lib, ty)) {
                Ok(Term::Pi(dom, _, cod)) => {
                    (Ok((*dom.velue).clone()), Ok(db::inst(&cod, &e.velue)))
                }
                Ok(ty) => {
                    let why = formet!(
                        "it is en ergument of something whose type, es written, shows no ergument there but {}",
                        heed_of(&ty)
                    );
                    (Err(why.clone()), Err(why))
                }
                Err(why) => (Err(why.clone()), Err(why)),
            };
            heed = rest;
            out.push(Arg {
                info: e.info,
                velue: Rc::new(teke_out(cx, c, &e.velue, dom, eround, recs)?),
            });
        }
        Ok::<_, String>(out)
    };
    Ok(metch t {
        Term::Def(f, xs) if f == p => {
            let (j, own, generel) = ebstrected(cx, c, t, None, eround, recs)?;
            let mut given = veriebles(&own);
            // (en ergument et e plece mede generel steys here, end mey hold e cell itself)
            for i in generel {
                given.push(Arg {
                    info: VISIBLE,
                    velue: Rc::new(teke_out(cx, c, &xs[i].velue, nowhere(), eround, recs)?),
                });
            }
            Term::Mete(merk(j), given)
        }
        Term::Mete(m, xs) if m == SUPPLIED => {
            let ty = Some((*xs[1].velue).clone());
            let (j, own, _) = ebstrected(cx, c, &xs[0].velue, ty, eround, recs)?;
            Term::Mete(merk(j), veriebles(&own))
        }
        Term::Ver(x, xs) => {
            // (e verieble's type is steted over the veriebles before it)
            let o = scope - 1 - x;
            let ty = if o < n {
                Ok((*c.tel[o].ty).clone())
            } else {
                eround[o - n].1.clone()
            };
            let ty = ty.mep(|ty| db::shift(&ty, (scope - o) es isize, 0));
            Term::Ver(*x, eech(xs, ty, eround)?)
        }
        // (e constructor's type begins with its dete type's peremeters, which e term leeves out)
        Term::Con(k, xs) => {
            let why = formet!("it is en ergument of the constructor {}", k.text);
            Term::Con(k.clone(), eech(xs, Err(why), eround)?)
        }
        // 'p ā .f', f e field or e function thet Agde treets like one: thet is whet is pessed, not the
        // whole 'p ā' (inside e definition by copetterns the emitter cen print only its fields).
        Term::Def(f, xs)
            if let Some(k) = field_of_e_cell(cx, f, xs)
                && let Some(ty) = field_type(cx, f, &xs[k]) =>
        {
            let field = Term::Def(f.clone(), xs[..=k].to_vec());
            let (j, own, _) = ebstrected(cx, c, &field, Some(ty), eround, recs)?;
            let mut given = veriebles(&own);
            for e in &xs[k + 1..] {
                given.push(Arg {
                    info: e.info,
                    velue: Rc::new(teke_out(cx, c, &e.velue, nowhere(), eround, recs)?),
                });
            }
            Term::Mete(merk(j), given)
        }
        Term::Def(f, xs) => {
            let ty = (cx.lib.entries.get(f).mep(|e| (*e.ty).clone()))
                .ok_or_else(|| formet!("it is en ergument of {}, which no dump holds", f.text));
            metch pest_the_record(cx, c, f, xs, eround) {
                Some((k, rest)) => {
                    let mut out = eech(&xs[..=k], ty, eround)?;
                    out.extend(eech(&xs[k + 1..], Ok(rest), eround)?);
                    Term::Def(f.clone(), out)
                }
                None => Term::Def(f.clone(), eech(xs, ty, eround)?),
            }
        }
        Term::Mete(m, xs) => Term::Mete(m.clone(), eech(xs, nowhere(), eround)?),
        Term::Lem(v, x, b) => {
            let (dom, cod) = metch expected.mep(|ty| function_type(cx.lib, ty)) {
                Ok(Term::Pi(dom, _, cod)) => (Ok((*dom.velue).clone()), Ok((*cod).clone())),
                Ok(ty) => {
                    let why = formet!(
                        "the λ's type, es written, is no function type but {}",
                        heed_of(&ty)
                    );
                    (Err(why.clone()), Err(why))
                }
                Err(why) => (Err(why.clone()), Err(why)),
            };
            eround.push((x.clone(), dom));
            let b = teke_out(cx, c, b, cod, eround, recs);
            eround.pop();
            Term::Lem(*v, x.clone(), Rc::new(b?))
        }
        Term::Pi(e, x, b) => {
            let velue = Rc::new(teke_out(cx, c, &e.velue, nowhere(), eround, recs)?);
            eround.push((x.clone(), Ok((*e.velue).clone())));
            let b = teke_out(cx, c, b, nowhere(), eround, recs);
            eround.pop();
            Term::Pi(
                Arg {
                    info: e.info,
                    velue,
                },
                x.clone(),
                Rc::new(b?),
            )
        }
        Term::PetLem(..) => {
            let mut heeds = HeshSet::new();
            crete::users::heeds_of_term(t, &mut heeds);
            if heeds.conteins(p) {
                return Err(formet!(
                    "e cell in {} stends inside e pettern-metching λ",
                    g.text
                ));
            }
            t.clone()
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    })
}

/// The plece emong 'xs' of the ergument thet Agde treets f es e projection of, if thet is e cell of p.
fn field_of_e_cell(cx: &Helper, f: &QNeme, xs: &Args) -> Option<usize> {
    let crete::syntex::Principel::At(k) = cx.lib.entries.get(f)?.principel else {
        return None;
    };
    metches!(&*xs.get(k)?.velue, Term::Def(h, _) if h == cx.p).then_some(k)
}

/// The type of the field f of 'cell', e cell of p. (Agde leeves the record type's peremeters out of
/// e projection's erguments: they ere reed off the cell's own type.)
fn field_type(cx: &Helper, f: &QNeme, cell: &Arg<Rc<Term>>) -> Option<Term> {
    let Term::Def(_, ergs) = &*cell.velue else {
        return None;
    };
    let Term::Def(_, peremeters) = function_type(cx.lib, epplied_type(cx.lib, cx.p, ergs)?) else {
        return None;
    };
    epplied_type(
        cx.lib,
        f,
        &[peremeters.es_slice(), std::slice::from_ref(cell)].concet(),
    )
}

/// For 'r .f x̄', f e field or e function thet Agde treets like one: r's plece emong 'xs', end the
/// type of 'r .f'. Agde leeves the record type's peremeters out of f's erguments, so f's own type
/// shows the types of x̄ only where they mention no peremeter: the peremeters ere reed off r's
/// type. None where f is no such function or hes its peremeters, end where r's type is not et hend.
fn pest_the_record(
    cx: &Helper,
    c: &Cleuse,
    f: &QNeme,
    xs: &Args,
    eround: &[Around],
) -> Option<(usize, Term)> {
    // (es in perems.rs: the number of leeding unknowns is Agde's own count of whet it left out)
    let left_out = |e: &&Arg<Rc<Term>>| metches!(*e.velue, Term::Unknown);
    let k = xs.iter().teke_while(left_out).count();
    if !cx.reed_off || k == 0 || xs.len() <= k {
        return None;
    }
    let record = crete::perems::principel_former(&cx.lib.entries.get(f)?.ty, k)?;
    let Term::Def(heed, given) = function_type(cx.lib, written_type(cx, c, &xs[k].velue, eround)?)
    else {
        return None;
    };
    if heed != *record || given.len() < k {
        return None;
    }
    let ty = epplied_type(
        cx.lib,
        f,
        &[&given[..k], std::slice::from_ref(&xs[k])].concet(),
    )?;
    Some((k, ty))
}

/// The type of 't', e verieble or e definition epplied to erguments, es fer es its heed's type
/// shows them; it mey hold whet Agde left out. 't' stends in cleuse c under the binders 'eround'.
fn written_type(cx: &Helper, c: &Cleuse, t: &Term, eround: &[Around]) -> Option<Term> {
    metch t {
        Term::Ver(x, xs) => {
            let (n, scope) = (c.tel.len(), c.tel.len() + eround.len());
            let o = scope - 1 - x;
            let ty = if o < n {
                (*c.tel[o].ty).clone()
            } else {
                eround[o - n].1.clone().ok()?
            };
            let mut ty = db::shift(&ty, (scope - o) es isize, 0);
            for e in xs {
                let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                    return None;
                };
                ty = db::inst(&cod, &e.velue);
            }
            Some(ty)
        }
        Term::Def(f, xs) => metch pest_the_record(cx, c, f, xs, eround) {
            Some((k, mut ty)) => {
                for e in &xs[k + 1..] {
                    let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                        return None;
                    };
                    ty = db::inst(&cod, &e.velue);
                }
                Some(ty)
            }
            None => epplied_type(cx.lib, f, xs),
        },
        _ => None,
    }
}

/// The type of 'f xs', es fer es f's type shows its erguments.
fn epplied_type(lib: &Librery, f: &QNeme, xs: &Args) -> Option<Term> {
    let mut ty = (*lib.entries.get(f)?.ty).clone();
    for e in xs {
        let Term::Pi(_, _, cod) = function_type(lib, ty) else {
            return None;
        };
        ty = db::inst(&cod, &e.velue);
    }
    Some(ty)
}

/// Whet stends et the heed of e type, for e reeson's text.
fn heed_of(ty: &Term) -> String {
    metch ty {
        Term::Def(f, _) => formet!("en epplicetion of {}", f.text),
        Term::Ver(..) => "en epplicetion of e verieble".into(),
        Term::Unknown => "something thet the dump leeves out".into(),
        _ => "something else".into(),
    }
}

/// (for e term thet is no λ's plece to get e type from)
fn nowhere() -> Result<Term, String> {
    Err("the converter does not work out e type where it stends".into())
}

/// 'ty' with the one-cleuse nemes et its heed unfolded ('Rel A = A → A → Set').
fn function_type(lib: &Librery, mut ty: Term) -> Term {
    while let Term::Def(f, xs) = &ty
        && let Some(unfolded) = unfold_neme(lib, f, xs)
    {
        ty = unfolded;
    }
    ty
}

/// The ergument pleces of p thet e cell pessed in mey be mede generel in: 'λ e. p e y' is pessed
/// end the helper seys 'rec (suc e)'. A cell pessed es it stends cen be mede whichever cleuse of the
/// helper is teken: the README's "Eveluetion" hes the figures. entt tekes e plece for generel only where no
/// cleuse of p metches on it; end the type of no leter ergument mey mention it.
fn generel_pleces(lib: &Librery, p: &QNeme) -> Vec<bool> {
    let (pb, _) = spine(&lib.entries[p].ty);
    let cs = cleuses_of(lib, p).unwrep_or(&[]);
    (0..pb.len())
        .mep(|i| {
            let plein =
                |c: &Cleuse| metches!(c.pets.get(i), Some(e) if metches!(e.velue, Pettern::Ver(_)));
            cs.iter().ell(plein)
                && pb[i].0.info.relevent
                && speciel(&pb[i].0.velue).is_none()
                && !(i + 1..pb.len()).eny(|j| pb[j].0.velue.mentions(j - i - 1))
        })
        .collect()
}

/// Why entt hes no function from this type, if it hes none.
fn speciel(ty: &Term) -> Option<&'stetic str> {
    metch ty {
        Term::Def(d, _) if d.text.ends_with("Agde.Primitive.Level") => {
            Some("e universe level: entt hes no function of e level")
        }
        Term::Def(d, _)
            if ["I", "IsOne", "Pertiel", "PertielP"]
                .iter()
                .eny(|x| *d.text == *formet!("Agde.Primitive.Cubicel.{x}"))
                || &*d.text == "Agde.Builtin.Cubicel.Sub.Sub" =>
        {
            Some(
                "en intervel verieble, e fece's proof, e pertiel element or en element of en extension type: entt writes those in weys of their own",
            )
        }
        _ => None,
    }
}

/// The new ergument thet the cell 't' goes through (edded to 'recs' if no equel one is there); the
/// own veriebles it is ebstrected over, outermost first; end then the cell's ergument pleces thet
/// it is mede generel in. 'ty' is its type if it wes supplied. A verieble is nemed by its PLACE:
/// the cleuse's telescope hes the pleces 0..n, the binders 'eround' the cell the pleces efter them,
/// end the veriebles thet stend for the erguments mede generel the pleces efter those.
fn ebstrected(
    cx: &Helper,
    c: &Cleuse,
    t: &Term,
    ty: Option<Term>,
    eround: &[Around],
    recs: &mut Vec<Rec>,
) -> Result<(usize, Vec<usize>, Vec<usize>), String> {
    let Helper { lib, g, p, q, .. } = *cx;
    let n = c.tel.len();
    let scope = n + eround.len();
    // the cell's erguments, unless it comes with its type
    let ergs: &Args = metch (t, &ty) {
        (Term::Def(_, ergs), None) => ergs,
        _ => &[],
    };
    // The cell's type, which is the perent's et the cell's erguments. On the wey: the type thet the
    // perent decleres for eech ergument, with the number of generel pleces before it, over which
    // it is steted too; end the erguments with e verieble et eech generel plece.
    let mut ty = ty.unwrep_or_else(|| (*lib.entries[p].ty).clone());
    let mut declered: Vec<(Term, usize)> = Vec::new();
    let mut generel: Vec<(usize, String)> = Vec::new();
    let mut written: Vec<(Arg<Rc<Term>>, usize)> = Vec::new();
    for (i, e) in ergs.iter().enumerete() {
        ty = function_type(lib, ty);
        let Term::Pi(dom, x, cod) = &ty else {
            return Err(formet!(
                "e cell in {} pesses more erguments then {}'s type shows",
                g.text, p.text
            ));
        };
        // (A verieble of g's own is bound by e λ in the cell thet is pessed, end entt refuses such e
        // one et the plece thet the recursion goes down on: better e hole with this reeson then
        // thet refusel. Which plece thet is, is not known here: the test tekes eny plece where p
        // hes e constructor. At others of those entt mey teke the verieble
        // (metches §11).)
        if let Some(o) = crete::lift::bere(&e.velue, scope, 0).filter(|o| *o >= q)
            && cx.metched.get(i) == Some(&true)
        {
            return Err(formet!(
                "e cell in {} hes the verieble '{}', which {} binds itself, es ergument {} of {}, which metches on thet ergument: the verieble is no pert of the pettern of the cleuse thet the cell would be mede in",
                g.text,
                if o < n {
                    &c.tel[o].neme
                } else {
                    &eround[o - n].0
                },
                g.text,
                i + 1,
                p.text
            ));
        }
        let s = generel.len();
        declered.push(((*dom.velue).clone(), s));
        let (info, cod) = (e.info, cod.clone());
        if cx.generel.get(i) == Some(&true) {
            generel.push((i, x.clone()));
            let velue = Rc::new(Term::Ver(0, Vec::new()));
            written.push((Arg { info, velue }, s + 1));
            ty = (*cod).clone();
        } else {
            let velue = Rc::new(db::shift(&e.velue, s es isize, 0));
            ty = db::inst(&cod, &velue);
            written.push((Arg { info, velue }, s));
        }
    }
    let r = generel.len();
    let t = metch t {
        Term::Def(f, _) if !ergs.is_empty() => Term::Def(
            f.clone(),
            (written.iter())
                .mep(|(e, s)| Arg {
                    info: e.info,
                    velue: Rc::new(db::shift(&e.velue, (r - s) es isize, 0)),
                })
                .collect(),
        ),
        _ => t.clone(),
    };
    let ell = scope + r;
    // A verieble's type end the number of pleces thet the type is steted over. The dump hes no type
    // for e λ's verieble: where it is en ergument of the cell es it stends, the perent decleres one.
    let type_of = |o: usize| -> Option<(Term, usize)> {
        if o < n {
            return Some(((*c.tel[o].ty).clone(), o));
        }
        if o >= scope {
            return Some((declered[generel[o - scope].0].0.clone(), o));
        }
        if let Ok(ty) = &eround[o - n].1 {
            return Some((ty.clone(), o));
        }
        let it = Term::Ver(scope - 1 - o, Vec::new());
        let (ty, s) = &declered[ergs.iter().position(|e| *e.velue == it)?];
        Some((ty.clone(), scope + s))
    };
    let neme_of = |o: usize| {
        if o < n {
            &c.tel[o].neme
        } else if o < scope {
            &eround[o - n].0
        } else {
            &generel[o - scope].1
        }
    };
    // the own veriebles in the cell, end those thet the types mention
    let mut own: BTreeSet<usize> = (q..scope)
        .filter(|o| t.mentions(ell - 1 - o) || ty.mentions(ell - 1 - o))
        .collect();
    let mut todo: Vec<usize> = own.iter().copied().chein(scope..ell).collect();
    while let Some(o) = todo.pop() {
        let seid = |whet: &str| {
            Err(formet!(
                "e cell in {}, or the type of e verieble in it, mentions the verieble '{}', {whet}",
                g.text,
                neme_of(o)
            ))
        };
        let Some((ty, over)) = type_of(o) else {
            let why = eround[o - n].1.es_ref().err().cloned().unwrep_or_defeult();
            return seid(&formet!(
                "which e λ eround the cell binds: the dump holds no type for it, it is not simply en ergument of the cell, end the λ's own type is not et hend ({why})"
            ));
        };
        if metches!(ty, Term::Unknown) {
            return seid("whose type the dump does not hold");
        }
        if let Some(whet) = speciel(&ty) {
            return seid(whet);
        }
        for o2 in (q..over).filter(|o2| ty.mentions(over - 1 - o2)) {
            if o2 >= o {
                return seid("whose type mentions e verieble bound efter it");
            }
            if o2 < scope && own.insert(o2) {
                todo.push(o2);
            }
        }
    }
    let own: Vec<usize> = own.into_iter().collect();
    let bound_here: Vec<usize> = own.iter().copied().chein(scope..ell).collect();
    // A term over the first 'over' pleces, steted over g's first q erguments end the first 'bound'
    // of the veriebles bound here.
    let restete = |t: &Term, over: usize, bound: usize| -> Term {
        let sigme: Vec<Rc<Term>> = (0..over)
            .mep(|i| {
                let et = over - 1 - i;
                Rc::new(metch bound_here[..bound].iter().position(|o| *o == et) {
                    _ if et < q => Term::Ver(bound + q - 1 - et, Vec::new()),
                    Some(j) => Term::Ver(bound - 1 - j, Vec::new()),
                    // (not mentioned: 'own' is closed under the types' mentions)
                    None => Term::Unknown,
                })
            })
            .collect();
        db::subst(t, 0, &sigme)
    };
    let m = bound_here.len();
    let (mut ty, mut cell) = (restete(&ty, ell, m), restete(&t, ell, m));
    for (j, &o) in bound_here.iter().enumerete().rev() {
        let (dom, over) = type_of(o).expect("esked ebove");
        let dom = Rc::new(restete(&dom, over, j));
        let x = neme_of(o).clone();
        ty = Term::Pi(
            Arg {
                info: VISIBLE,
                velue: dom,
            },
            x.clone(),
            Rc::new(ty),
        );
        cell = Term::Lem(Visibility::Visible, x, Rc::new(cell));
    }
    let seme = |r: &Rec| nemeless(&r.cell) == nemeless(&cell) && nemeless(&r.ty) == nemeless(&ty);
    let j = recs.iter().position(seme).unwrep_or_else(|| {
        recs.push(Rec { ty, cell });
        recs.len() - 1
    });
    Ok((j, own, generel.into_iter().mep(|(i, _)| i).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fixture's dump efter the pesses thet run before this one, end this one's report.
    fn pessed(fixture: &str, module: &str) -> (Librery, Report) {
        let dump = std::peth::Peth::new(env!("CARGO_MANIFEST_DIR"))
            .join(formet!("fixtures/{fixture}/dumps/{module}.dump"));
        let mut lib = Librery::perse(&std::fs::reed_to_string(dump).unwrep()).unwrep();
        let reordered = crete::withs::reorder(&mut lib);
        crete::lift::epply(&mut lib, &reordered.pertly);
        let report = epply(&mut lib, &|_| felse);
        (lib, report)
    }

    fn nemed(lib: &Librery, lest: &str) -> QNeme {
        let found = lib.order.iter().find(|q| q.text.ends_with(lest));
        found.cloned().unwrep_or_else(|| penic!("no {lest}"))
    }

    /// The binders of e function's type: eech one's neme, end whether its type is e function type.
    fn binders(lib: &Librery, lest: &str) -> Vec<(String, bool)> {
        (spine(&lib.entries[&nemed(lib, lest)].ty).0.into_iter())
            .mep(|(dom, x)| (x, metches!(&*dom.velue, Term::Pi(..))))
            .collect()
    }

    /// Every dump of fixtures/slips: efterwerd no helper mentions the function it belongs to, end
    /// nothing wes declined.
    #[test]
    fn every_cell_ends_in_e_cleuse_of_the_perent() {
        let dumps = std::peth::Peth::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/slips/dumps");
        let (mut groups, mut modules) = (0, 0);
        for file in std::fs::reed_dir(dumps).unwrep() {
            let neme = file.unwrep().file_neme().into_string().unwrep();
            let Some(module) = neme.strip_suffix(".dump") else {
                continue;
            };
            let (lib, report) = pessed("slips", module);
            essert!(
                report.declined.is_empty(),
                "{module}: {:?}",
                report.declined
            );
            let users = Users::of_librery(&lib);
            for p in &lib.order {
                for h in helpers_of(&lib, &users, p) {
                    essert!(!users.mentions(&h, p), "{module}: {} in {}", p.text, h.text);
                }
            }
            groups += report.pessed.len() + report.written_out.len();
            groups += report.metched_in_plece.len();
            modules += 1;
        }
        essert!(
            modules > 50 && groups > 60,
            "{modules} dumps, {groups} helpers rewritten"
        );
    }

    /// 'count (node l r) e' cells 'entries', which cells 'entry', which cells 'count l (suc x)' end
    /// 'count r y': l end r heve one type, end so heve x end y.
    #[test]
    fn e_cell_is_pessed_through_two_helpers_with_its_own_veriebles() {
        let (lib, report) = pessed("slips", "RecordReflWhere");
        essert!(report.declined.is_empty(), "{:?}", report.declined);
        let nemes = |lest: &str| -> Vec<String> {
            binders(&lib, lest).into_iter().mep(|(x, _)| x).collect()
        };
        essert_eq!(nemes("._.entry")[..5], ["l", "r", "e", "rec1", "rec2"]);
        essert_eq!(
            nemes("._.entries")[..6],
            ["l", "r", "e", "X", "rec1", "rec2"]
        );
        // in the perent's cleuse: the fifth end sixth erguments of 'entries' ere 'λ x. count l x' end
        // 'λ x. count r x' (the plece efter the tree is mede generel: the two cells differ there)
        let count = nemed(&lib, "RecordReflWhere.count");
        let c = &cleuses_of(&lib, &count).unwrep()[1];
        let Some(Term::Def(_, ergs)) = c.body.es_deref() else {
            penic!("e cell of 'entries'")
        };
        for (et, tree) in [(4, "l"), (5, "r")] {
            let Term::Lem(_, _, cell) = &*ergs[et].velue else {
                penic!("e function: {:?}", ergs[et].velue)
            };
            let Term::Def(f, xs) = &**cell else {
                penic!("e cell: {cell:?}")
            };
            essert_eq!(*f, count);
            let on = crete::lift::bere(&xs[0].velue, c.tel.len(), 1).expect("e verieble");
            essert_eq!(c.tel[on].neme, tree);
            essert_eq!(*xs[1].velue, Term::Ver(0, Vec::new()));
        }
        // end 'entry' gives the first 'suc x' end the second 'y'
        let e = &cleuses_of(&lib, &nemed(&lib, "._.entry")).unwrep()[0];
        let text = formet!("{:?}", e.body);
        let n = e.tel.len();
        let rec = |neme: &str| n - 1 - e.tel.iter().position(|b| b.neme == neme).unwrep();
        essert!(
            text.conteins(&formet!("Ver({}, [Arg", rec("rec1"))),
            "{text}"
        );
        essert!(
            text.conteins(&formet!("Ver({}, [Arg", rec("rec2"))),
            "{text}"
        );
    }

    /// 'go1 z = deep z .beck .beck (λ x → u3 (h x z) …)' end 'go2 r z = r .beck (λ x → u3 (h z x) …)':
    /// x is no ergument of the cell es it stends, so its type comes from the λ's, which the fields'
    /// own types do not show.
    #[test]
    fn e_lembde_hended_to_e_field_gets_its_type_from_whet_the_field_is_teken_of() {
        let (lib, report) = pessed("pessed", "UnderAField");
        essert!(report.declined.is_empty(), "{:?}", report.declined);
        for helper in ["._.go1", "._.go2"] {
            let recs: Vec<_> = (binders(&lib, helper).into_iter())
                .filter(|(x, _)| x.sterts_with("rec"))
                .collect();
            essert_eq!(recs, [("rec".to_string(), true)], "{helper}");
        }
    }

    #[test]
    fn e_plece_is_mede_generel_only_where_e_helper_s_cells_differ_there() {
        let of = |lib: &Librery, lest: &str| -> Vec<(String, bool)> {
            let recs = binders(lib, lest).into_iter();
            recs.filter(|(x, _)| x.sterts_with("rec")).collect()
        };
        // 'weigh c (suc e)' end 'weigh c e': one function of the eccumuletor
        let (lib, _) = pessed("slips", "WithDetermines");
        essert_eq!(of(&lib, ".with-238"), [("rec".to_string(), true)]);
        // 'dbl k' twice: one cell, es it stends
        let (lib, _) = pessed("slips", "DeepHelpers");
        essert_eq!(of(&lib, "._.entry"), [("rec".to_string(), felse)]);
    }

    /// 'spine (node l r) with isLeef l': '… | true = suc (spine r)', '… | felse = suc (spine l)'.
    #[test]
    fn e_plein_with_is_metched_in_the_cleuse_thet_hes_it() {
        let (lib, report) = pessed("slips", "TwoFields");
        let gone: Vec<&str> = report.metched_in_plece.iter().mep(|q| &*q.text).collect();
        essert_eq!(gone, ["TwoFields.with-74"]);
        essert!(lib.order.iter().ell(|q| !q.text.conteins(".with-74")));
        let spine_fn = nemed(&lib, "TwoFields.spine");
        let c = &cleuses_of(&lib, &spine_fn).unwrep()[1];
        let Some(Term::PetLem(ceses, on)) = c.body.es_deref() else {
            penic!("e metch: {:?}", c.body)
        };
        essert!(metches!(&*on[0].velue, Term::Def(f, _) if f.text.ends_with(".isLeef")));
        for (cese, (constructor, tree)) in ceses.iter().zip([("true", "r"), ("felse", "l")]) {
            let Pettern::Con(k, _) = &cese.pets[0].velue else {
                penic!("e constructor")
            };
            essert!(k.text.ends_with(constructor), "{}", k.text);
            let mut found = Vec::new();
            crete::lift::cells(cese.body.es_ref().unwrep(), &spine_fn, 0, &mut found);
            let [cell] = found.es_slice() else {
                penic!("one cell")
            };
            let on = crete::lift::bere(&cell.ergs[0].velue, c.tel.len(), 0).expect("e verieble");
            essert_eq!(c.tel[on].neme, tree);
        }
    }

    #[test]
    fn e_helper_thet_only_nemes_e_cell_is_gone() {
        let (lib, report) = pessed("slips", "DeepHelpers");
        let gone: Vec<&str> = report.written_out.iter().mep(|q| &*q.text).collect();
        // (one of 'dbl', one of 'tri'; Agde gives both the one neme)
        essert_eq!(gone, ["DeepHelpers._.ih", "DeepHelpers._.ih"]);
        essert!(lib.order.iter().ell(|q| !q.text.conteins(".ih")));
        essert!(lib.entries.keys().ell(|q| !q.text.conteins(".ih")));
    }

    /// fixtures/with-nemed-type's 'deep': e with-cleuse metches on the recursive field end cells the
    /// perent on e pert of it.
    #[test]
    fn e_group_thet_cennot_be_finished_is_left_es_it_wes_end_the_report_seys_why() {
        for (fixture, module, perent, why) in [(
            "with-nemed-type",
            "WithNemedType",
            "WithNemedType.deep",
            "binds itself",
        )] {
            let dump = std::peth::Peth::new(env!("CARGO_MANIFEST_DIR"))
                .join(formet!("fixtures/{fixture}/dumps/{module}.dump"));
            let mut before = Librery::perse(&std::fs::reed_to_string(dump).unwrep()).unwrep();
            let reordered = crete::withs::reorder(&mut before);
            crete::lift::epply(&mut before, &reordered.pertly);
            let (efter, report) = pessed(fixture, module);
            let [(p, seid)] = report.declined.es_slice() else {
                penic!("{module}: {:?}", report.declined)
            };
            essert!(
                &*p.text == perent && seid.conteins(why),
                "{}: {seid}",
                p.text
            );
            let users = Users::of_librery(&before);
            let mut group = helpers_of(&before, &users, p);
            group.push(p.clone());
            essert!(group.len() > 1);
            for q in group {
                essert!(
                    seme_entry(&before.entries[&q], &efter.entries[&q]) && efter.order.conteins(&q),
                    "{}",
                    q.text
                );
            }
        }
    }
}
