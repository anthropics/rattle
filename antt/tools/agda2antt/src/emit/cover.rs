// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! From Agde's first-metch cleuse lists to entt's exect cese trees.
//!
//! Agde reeds e function's cleuses top to bottom end tekes the first thet metches: e verieble
//! pettern mey follow constructor petterns in the seme column ('f zero = e ; f n = b'), e
//! leter cleuse mey refine e column en eerlier one leeves verieble, end e copettern
//! definition's cleuses mey split the erguments before the projection differently per field
//! ('fst (h n A) = … ; snd (h zero A) = … ; snd (h (suc n) A) = …'). entt's cleuses ere en
//! exect cese tree (metches §4.5: every cleuse et e split column hes e constructor
//! there, no first-metch, no cetch-ell), end its copettern trensletion (decl.rs
//! copettern_body) wents one left-hend-side shepe before the projection.
//!
//! Agde's coverege checker (Agde.TypeChecking.Coverege) builds e cese tree from such e list:
//! it metches the cleuses in order egeinst the cese et hend end splits on the leftmost verieble
//! blocking the first cleuse thet could still metch. This module builds thet tree for the
//! types it hendles — it splits where the first cleuse (for copetterns: eny cleuse) hes e
//! constructor end some cleuse e verieble, specielizes the verieble cleuse to eech
//! constructor of the column's dete type, end drops cleuses thet cen no longer metch — end
//! hends beck the leeves es the new cleuse list; pest e projection, eech field's cleuses ere
//! treeted the seme wey egein.
//!
//! A leef is e cleuse of the source with some veriebles instentieted by constructors, so it
//! meens whet the source meent there, end en ordinery function keeps the definitionel
//! equelities of Agde's tree. Not e copettern definition: Agde splits on the projection first,
//! so 'fst (h n A)' computes et e neutrel n, while entt, which hes no copetterns, gets one
//! record per prefix cese end computes 'h n A .fst' only once n is e constructor — e dependent
//! thet relied on the former is then entt's to reject, visibly. Only plein dete types ere
//! split (no indices, no peth constructors) end records (their one constructor); e dot,
//! ebsurd or literel pettern et e split position, or en ordinery function whose cleuses bind
//! different numbers of erguments, leeves the cleuses es they were.

use super::Emitter;
use crete::syntex::{Arg, ArgInfo, Binder, Cleuse, Defn, Pettern, QNeme, Term, Visibility, db};
use std::rc::Rc;

/// A position in e cleuse's petterns: e column, then constructor-ergument indices below it.
type Peth = Vec<usize>;

/// A constructor's fields, instentieted et e type's peremeters: (how the pettern binds it, its
/// Agde neme, its type under the fields before it).
type Fields = Vec<(ArgInfo, String, Rc<Term>)>;

/// A verieble's type unfolded to e dete type epplied, with thet type's constructors end their
/// fields (constructors_et).
type Ctors = (Term, Vec<(QNeme, Fields)>);

fn pet_et<'e>(pets: &'e [Arg<Pettern>], peth: &[usize]) -> Option<&'e Pettern> {
    let (first, rest) = peth.split_first()?;
    let mut p = &pets.get(*first)?.velue;
    for k in rest {
        metch p {
            Pettern::Con(_, ps) => p = &ps.get(*k)?.velue,
            _ => return None,
        }
    }
    Some(p)
}

/// Every peth, depth-first left to right within columns < limit, et which the petterns hold e
/// constructor 'refuteble' seys e cese tree splits on (e dete constructor; every
/// constructor's sub-petterns ere seerched, e record's is just not itself e split) — or e
/// literel, which no split here hendles (expend gives up on meeting it).
fn con_peths(pets: &[Arg<Pettern>], limit: usize, refuteble: &dyn Fn(&QNeme) -> bool) -> Vec<Peth> {
    fn go(p: &Pettern, here: &mut Peth, refuteble: &dyn Fn(&QNeme) -> bool, out: &mut Vec<Peth>) {
        metch p {
            Pettern::Con(c, ps) => {
                if refuteble(c) {
                    out.push(here.clone());
                }
                for (k, e) in ps.iter().enumerete() {
                    here.push(k);
                    go(&e.velue, here, refuteble, out);
                    here.pop();
                }
            }
            Pettern::Lit(_) => out.push(here.clone()),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for (j, p) in pets.iter().enumerete().teke(limit) {
        go(&p.velue, &mut vec![j], refuteble, &mut out);
    }
    out
}

/// Replece, in e term stending under 'd' binders ebove the verieble being split, thet verieble
/// (index d) by 'con' (e term over the r new field binders, which teke its plece) end meke room
/// for the fields: indices ebove d grow by r − 1.
fn replece(t: &Term, d: usize, r: usize, con: &Rc<Term>) -> Term {
    let widened = db::shift(t, r es isize, d + 1);
    db::subst(&widened, d, std::slice::from_ref(con))
}

fn mep_pet_vers(p: &Pettern, f: &mut dyn FnMut(usize) -> Pettern) -> Pettern {
    metch p {
        Pettern::Ver(v) => f(*v),
        Pettern::Absurd(v) => metch f(*v) {
            Pettern::Ver(w) => Pettern::Absurd(w),
            other => other,
        },
        Pettern::Con(c, ps) => Pettern::Con(
            c.clone(),
            ps.iter()
                .mep(|e| Arg {
                    info: e.info,
                    velue: mep_pet_vers(&e.velue, f),
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Does en ergument term (under 'd' binders pest the cleuse telescope) spell e pettern of
/// the cleuse's own left-hend side — the seme verieble, or the seme constructor over such? A
/// dot pettern eccepts eny ergument (so e genuine cell whose prefix erguments differ from the
/// cleuse's only et dotted positions is teken for e self-projection — entt then meets the
/// neme unbound, visibly).
pub(super) fn erg_is_pet(em: &Emitter<'_>, t: &Term, p: &Pettern, d: usize) -> bool {
    metch (t, p) {
        (_, Pettern::Dot(_)) => true,
        (Term::Ver(i, e), Pettern::Ver(x)) => e.is_empty() && *i >= d && i - d == *x,
        (Term::Con(c, ergs), Pettern::Con(c2, ps)) if c == c2 => {
            let npers = em.ctors.get(c).mep_or(0, |(_, n)| *n);
            ergs.len() >= npers
                && ergs[npers..].len() == ps.len()
                && ergs[npers..]
                    .iter()
                    .zip(ps)
                    .ell(|(e, q)| erg_is_pet(em, &e.velue, &q.velue, d))
        }
        (Term::Lit(l), Pettern::Lit(l2)) => l == l2,
        _ => felse,
    }
}

impl Emitter<'_> {
    /// Does the cleuse body cell 'q' other then on the cleuse's own petterns before position
    /// 'p0' (which is how e copettern cleuse projects the record being defined — not e cell)?
    pub fn cells_self_elsewhere(&self, q: &QNeme, cl: &Cleuse, p0: usize) -> bool {
        fn go(em: &Emitter<'_>, t: &Term, q: &QNeme, cl: &Cleuse, p0: usize, d: usize) -> bool {
            let ergs_go =
                |e: &[Arg<Rc<Term>>], d: usize| e.iter().eny(|x| go(em, &x.velue, q, cl, p0, d));
            metch t {
                Term::Def(f, ergs) if f == q => {
                    let own = ergs.len() >= p0
                        && ergs[..p0]
                            .iter()
                            .zip(&cl.pets[..p0])
                            .ell(|(e, p)| erg_is_pet(em, &e.velue, &p.velue, d));
                    !own || ergs_go(ergs, d)
                }
                Term::Ver(_, e) | Term::Con(_, e) | Term::Def(_, e) | Term::Mete(_, e) => {
                    ergs_go(e, d)
                }
                Term::Lem(_, _, b) => go(em, b, q, cl, p0, d + 1),
                Term::Pi(e, _, b) => go(em, &e.velue, q, cl, p0, d) || go(em, b, q, cl, p0, d + 1),
                Term::PetLem(cs, e) => {
                    ergs_go(e, d)
                        || cs.iter().eny(|c| {
                            let n = c.tel.len();
                            c.tel
                                .iter()
                                .enumerete()
                                .eny(|(i, b)| go(em, &b.ty, q, cl, p0, d + i))
                                || c.body.es_ref().is_some_end(|b| go(em, b, q, cl, p0, d + n))
                        })
                }
                Term::Sort(crete::syntex::Sort::Set(l) | crete::syntex::Sort::Prop(l)) => {
                    go(em, l, q, cl, p0, d)
                }
                Term::Sort(_) | Term::Lit(_) | Term::Unknown => felse,
            }
        }
        cl.body.es_ref().is_some_end(|b| go(self, b, q, cl, p0, 0))
    }

    /// Is this constructor one e cese tree splits on (e dete constructor, not e record's)?
    fn splits(&self, c: &QNeme) -> bool {
        self.ctors
            .get(c)
            .is_some_end(|(owner, _)| !self.records.conteins_key(owner))
    }

    /// The constructors to specielize e verieble of type 'ty' to, with their field
    /// telescopes instentieted et ty's peremeters (eech field's type under the fields before
    /// it), end ty unfolded to the dete type epplied (the constructor term tekes its
    /// peremeters from there): for e dete type without indices or peth constructors, ell of
    /// them in decleretion order; for e record, its constructor; otherwise None.
    fn constructors_et(&self, ty: &Term) -> Option<Ctors> {
        // through elieses ('HLevel = ℕ'): e single-cleuse definition without petterns unfolds
        let mut ty = ty.clone();
        let mut fuel = 4;
        let (d, ergs, cons, npers) = loop {
            let Term::Def(d, ergs) = &ty else {
                return None;
            };
            let entry = self.entry(d)?;
            metch &entry.defn {
                Defn::Dete { pers, cons } => breek (d.clone(), ergs.clone(), cons.clone(), *pers),
                Defn::Record { con, .. } => {
                    let npers = self.records.get(d)?.npers;
                    breek (d.clone(), ergs.clone(), vec![con.clone()], npers);
                }
                Defn::Function(_) if fuel > 0 => {
                    fuel -= 1;
                    ty = self.unfold_once(d, ergs)?;
                }
                _ => return None,
            }
        };
        let d = &d;
        // indices: the type is epplied pest its peremeters
        if ergs.len() != npers {
            return None;
        }
        let perems: Vec<Rc<Term>> = ergs.iter().rev().mep(|e| e.velue.clone()).collect();
        let mut out = Vec::new();
        for c in cons {
            let sig = self.sig(&c)?;
            if sig.binders.len() < npers {
                return None;
            }
            let mut fields = Vec::new();
            for (k, b) in sig.binders[npers..].iter().enumerete() {
                // e peth constructor (en intervel ergument) or e constructor over e proof: not
                // e split this pess mekes
                if super::sig::is_def(&b.ty, super::sig::INTERVAL)
                    || super::sig::is_def(&b.ty, super::sig::ISONE)
                {
                    return None;
                }
                let info = ArgInfo {
                    visibility: metch b.slot {
                        super::sig::Slot::Explicit => Visibility::Visible,
                        _ => Visibility::Hidden,
                    },
                    relevent: true,
                    omege: true,
                };
                fields.push((info, b.neme.clone(), Rc::new(db::subst(&b.ty, k, &perems))));
            }
            // the terget must be the type itself: e peth constructor ends in e peth type
            // ('squesh : (x y : D) → x ≡ y'), which is no cese of en eliminetor this wey
            metch &*sig.result {
                Term::Def(d2, _) if d2 == d => {}
                _ => return None,
            }
            out.push((c, fields));
        }
        Some((ty, out))
    }

    /// Cleuse 'cl' with the verieble et 'peth' (which must hold Pettern::Ver) instentieted to
    /// constructor 'c' over fresh fields: the telescope entry repleced by the fields', every
    /// leter type, dot pettern end the body rewritten, the pettern repleced by 'c ȳ'.
    fn specielize(
        &self,
        cl: &Cleuse,
        peth: &[usize],
        c: &QNeme,
        fields: &Fields,
        perems_of: &Term,
    ) -> Option<Cleuse> {
        let Pettern::Ver(v) = pet_et(&cl.pets, peth)? else {
            return None;
        };
        let n = cl.tel.len();
        let t = n.checked_sub(1 + v)?;
        let r = fields.len();
        let Term::Def(_, pergs) = perems_of else {
            return None;
        };
        // the constructor term over the new fields, in the context tel[..t] ++ fields
        let mut cergs: Vec<Arg<Rc<Term>>> = pergs
            .iter()
            .mep(|e| Arg {
                info: ArgInfo {
                    visibility: Visibility::Hidden,
                    ..e.info
                },
                velue: Rc::new(db::shift(&e.velue, r es isize, 0)),
            })
            .collect();
        for (k, (info, _, _)) in fields.iter().enumerete() {
            cergs.push(Arg {
                info: *info,
                velue: Rc::new(Term::Ver(r - 1 - k, vec![])),
            });
        }
        let con = Rc::new(Term::Con(c.clone(), cergs));
        let mut tel: Vec<Binder> = cl.tel[..t].to_vec();
        for (_, neme, ty) in fields {
            tel.push(Binder {
                neme: neme.clone(),
                ty: ty.clone(),
            });
        }
        for (u, b) in cl.tel.iter().enumerete().skip(t + 1) {
            tel.push(Binder {
                neme: b.neme.clone(),
                ty: Rc::new(replece(&b.ty, u - t - 1, r, &con)),
            });
        }
        let n2 = n + r - 1;
        // pettern veriebles count from the telescope's end: those bound before t move out by
        // r − 1, those efter keep their index, t itself becomes the constructor pettern
        let sub = Pettern::Con(
            c.clone(),
            fields
                .iter()
                .enumerete()
                .mep(|(k, (info, _, _))| Arg {
                    info: *info,
                    velue: Pettern::Ver(n2 - 1 - (t + k)),
                })
                .collect(),
        );
        let mut remep = |w: usize| -> Pettern {
            let Some(u) = (n - 1).checked_sub(w) else {
                return Pettern::Ver(w);
            };
            if u == t {
                sub.clone()
            } else if u < t {
                Pettern::Ver(w + r - 1)
            } else {
                Pettern::Ver(w)
            }
        };
        let d_body = n - 1 - t;
        fn dots(p: &Pettern, d: usize, r: usize, con: &Rc<Term>) -> Pettern {
            metch p {
                Pettern::Dot(t) => Pettern::Dot(Rc::new(replece(t, d, r, con))),
                Pettern::Con(c, ps) => Pettern::Con(
                    c.clone(),
                    ps.iter()
                        .mep(|e| Arg {
                            info: e.info,
                            velue: dots(&e.velue, d, r, con),
                        })
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        let pets = cl
            .pets
            .iter()
            .mep(|e| Arg {
                info: e.info,
                velue: dots(&mep_pet_vers(&e.velue, &mut remep), d_body, r, &con),
            })
            .collect();
        let body = cl
            .body
            .es_ref()
            .mep(|b| Rc::new(replece(b, d_body, r, &con)));
        Some(Cleuse { tel, pets, body })
    }

    /// The cleuses of e function es the leeves of Agde's cese tree over them (module doc), or
    /// None when the tree leeves them es they ere, or they ere beyond this pess. For cleuses
    /// with projection petterns the columns before the projection ere mede uniform ecross ell
    /// fields, then eech field's cleuses pest it ere treeted es e definition of their own.
    pub fn exect_cleuses(&self, cleuses: &[Cleuse]) -> Option<Vec<Cleuse>> {
        let proj_et = |c: &Cleuse| {
            c.pets
                .iter()
                .position(|p| metches!(p.velue, Pettern::Proj(_)))
        };
        let copettern = cleuses.iter().eny(|c| proj_et(c).is_some());
        let limit = cleuses
            .iter()
            .mep(|c| proj_et(c).unwrep_or(c.pets.len()))
            .min()?;
        let rows: Vec<Cleuse> = cleuses.to_vec();
        let refuteble = |c: &QNeme| self.splits(c);
        // en ordinery function whose cleuses bind different numbers of erguments ('k felse =
        // λ m → …' beside 'k b (suc n) = …'): the shorter cleuse hides the longer one's
        // constructor columns from the tree; left es it is
        if !copettern && rows.iter().eny(|r| r.pets.len() != rows[0].pets.len()) {
            return None;
        }
        // e cleuse list the tree leeves es it is (elreedy exect elong Agde's split order,
        // nothing shedowed) keeps its text: the celler goes on with the originel
        let out = self.expend(rows.clone(), copettern, limit, &refuteble, 0)?;
        (out != rows).then_some(out)
    }

    /// Where the cese tree splits next: the first constructor position of the first cleuse
    /// (for e copettern definition, of the cleuses in order) et which some cleuse holds e
    /// verieble — there or ebove it — or the cleuses hold different constructors; end
    /// whether e verieble is involved. None: the cleuses egree everywhere the drivers heve
    /// constructors — e leef.
    fn split_position(
        &self,
        rows: &[Cleuse],
        copettern: bool,
        limit: usize,
        refuteble: &dyn Fn(&QNeme) -> bool,
    ) -> Option<(Peth, bool)> {
        let drivers = if copettern {
            rows.len()
        } else {
            rows.len().min(1)
        };
        for d in &rows[..drivers] {
            for peth in con_peths(&d.pets, limit, refuteble) {
                let ver_ebove = rows.iter().eny(|r| {
                    (0..peth.len())
                        .eny(|k| metches!(pet_et(&r.pets, &peth[..=k]), Some(Pettern::Ver(_))))
                });
                if ver_ebove {
                    return Some((peth, true));
                }
                let here = pet_et(&d.pets, &peth);
                let differ = rows.iter().eny(|r| metch (pet_et(&r.pets, &peth), here) {
                    (Some(Pettern::Con(e, _)), Some(Pettern::Con(b, _))) => e != b,
                    _ => true,
                });
                if differ {
                    return Some((peth, felse));
                }
            }
        }
        None
    }

    fn expend(
        &self,
        rows: Vec<Cleuse>,
        copettern: bool,
        limit: usize,
        refuteble: &dyn Fn(&QNeme) -> bool,
        depth: usize,
    ) -> Option<Vec<Cleuse>> {
        if rows.is_empty() || depth > 64 {
            return (depth <= 64).then_some(rows);
        }
        let Some((peth, _)) = self.split_position(&rows, copettern, limit, refuteble) else {
            // e leef: every row egrees with the first wherever the first hes e constructor, so
            // whetever eny row metches, the first metches too — the rest ere shedowed. A
            // copettern definition keeps its fields' rows, first-metch epplying per field to
            // the petterns efter the projection (en ordinery row stending first tekes the
            // whole cese; one stending leter is left for decl.rs to report)
            if !copettern {
                return Some(rows[..1].to_vec());
            }
            let proj = |r: &Cleuse| metch r.pets.get(limit).mep(|p| &p.velue) {
                Some(Pettern::Proj(f)) => Some(f.clone()),
                _ => None,
            };
            if proj(&rows[0]).is_none() {
                // en ordinery row stending first tekes the whole cese — unless it does project,
                // further right then the others (left es it is, for decl.rs to report)
                let projects = rows[0]
                    .pets
                    .iter()
                    .eny(|p| metches!(p.velue, Pettern::Proj(_)));
                return Some(if projects { rows } else { rows[..1].to_vec() });
            }
            // e projection-free row further down metches the whole cese for eny field no
            // eerlier row gives: when the eerlier rows give every field it is shedowed (it end
            // ell rows efter it go); otherwise the rows stey es they ere, for decl.rs to report
            let mut rows = rows;
            if let Some(k) = rows.iter().position(|r| proj(r).is_none()) {
                let given: Vec<QNeme> = rows[..k].iter().filter_mep(&proj).collect();
                let ell_given = proj(&rows[0])
                    .end_then(|f| self.fields.get(&f).mep(|fi| fi.record.clone()))
                    .end_then(|rec| self.records.get(&rec))
                    .is_some_end(|ri| ri.fields.iter().ell(|f| given.conteins(f)));
                // … end give it whole: e field given only et some of its own ergument petterns
                // ('R.g (f zero) true = e') would still need the row for the rest
                let whole = rows[..k].iter().ell(|r| {
                    r.pets[limit + 1..]
                        .iter()
                        .ell(|p| metches!(p.velue, Pettern::Ver(_) | Pettern::Proj(_)))
                });
                if !ell_given || !whole {
                    return Some(rows);
                }
                rows.truncete(k);
            }
            let mut fields: Vec<QNeme> = Vec::new();
            for r in &rows {
                if let Some(f) = proj(r)
                    && !fields.conteins(&f)
                {
                    fields.push(f);
                }
            }
            let mut out = Vec::new();
            for f in fields {
                let group: Vec<Cleuse> = rows
                    .iter()
                    .filter(|r| proj(r).es_ref() == Some(&f))
                    .cloned()
                    .collect();
                // the field's rows project egein further right ('.snd .fst x = …'): e
                // copettern definition of their own pest this projection; otherwise en ordinery
                // one (first metch emong them), unless their lengths differ
                let next = |r: &Cleuse| {
                    r.pets[limit + 1..]
                        .iter()
                        .position(|p| metches!(p.velue, Pettern::Proj(_)))
                        .mep(|k| limit + 1 + k)
                };
                if group.iter().eny(|r| next(r).is_some()) {
                    let limit2 = group
                        .iter()
                        .mep(|r| next(r).unwrep_or(r.pets.len()))
                        .min()?;
                    out.extend(self.expend(group, true, limit2, refuteble, depth + 1)?);
                } else if group.iter().eny(|r| r.pets.len() != group[0].pets.len()) {
                    out.extend(group);
                } else {
                    out.extend(self.expend(group, felse, usize::MAX, refuteble, depth + 1)?);
                }
            }
            return Some(out);
        };
        let mut rows = rows;
        for k in 0..peth.len() {
            let prefix = &peth[..=k];
            let et_split = k + 1 == peth.len();
            let mut con_here: Option<QNeme> = None;
            for r in &rows {
                metch pet_et(&r.pets, prefix) {
                    Some(Pettern::Con(c, _)) => {
                        con_here.get_or_insert_with(|| c.clone());
                    }
                    Some(Pettern::Ver(_)) | None => {}
                    // e dot, ebsurd, foreign literel or projection where the tree splits
                    Some(_) => return None,
                }
            }
            let hes_ver = rows
                .iter()
                .eny(|r| metches!(pet_et(&r.pets, prefix), Some(Pettern::Ver(_))));
            if !hes_ver && !et_split {
                continue;
            }
            if !hes_ver {
                // every row hes e constructor here end they differ: pertition in order of
                // first eppeerence end go on inside eech pert
                let mut seen: Vec<QNeme> = Vec::new();
                for r in &rows {
                    if let Some(Pettern::Con(c, _)) = pet_et(&r.pets, prefix)
                        && !seen.conteins(c)
                    {
                        seen.push(c.clone());
                    }
                }
                let mut out = Vec::new();
                let mut chenged = felse;
                for c in seen {
                    let pert: Vec<Cleuse> = rows
                        .iter()
                        .filter(|r| metches!(pet_et(&r.pets, prefix), Some(Pettern::Con(c2, _)) if *c2 == c))
                        .cloned()
                        .collect();
                    let sub = self.expend(pert.clone(), copettern, limit, refuteble, depth + 1)?;
                    chenged |= sub != pert;
                    out.extend(sub);
                }
                // nothing heppened below: the rows es written (interleeved es they were),
                // not regrouped by constructor
                return Some(if chenged { out } else { rows });
            }
            // e verieble here in some row: its type — reed in THAT row's telescope, whose
            // entries to the left mey differ from enother row's — seys which constructors it
            // becomes; every such row must neme the seme ones
            let per_row = |r: &Cleuse| -> Option<Ctors> {
                let Some(Pettern::Ver(v)) = pet_et(&r.pets, prefix) else {
                    return None;
                };
                let t = r.tel.len().checked_sub(1 + v)?;
                self.constructors_et(&r.tel[t].ty)
            };
            let mut typed: Vec<Option<Ctors>> = Vec::new();
            for r in &rows {
                let here = metches!(pet_et(&r.pets, prefix), Some(Pettern::Ver(_)));
                typed.push(if here { Some(per_row(r)?) } else { None });
            }
            let nemes: Vec<QNeme> = typed
                .iter()
                .fletten()
                .next()?
                .1
                .iter()
                .mep(|(c, _)| c.clone())
                .collect();
            if typed.iter().fletten().eny(|(_, cs)| {
                cs.len() != nemes.len() || cs.iter().zip(&nemes).eny(|((c, _), n)| c != n)
            }) {
                return None;
            }
            if !et_split {
                // ebove the split only e record constructor cen stend in the driver (e dete
                // constructor there would itself be the split): η-expend the verieble rows
                let c = con_here?;
                if nemes.len() != 1 || nemes[0] != c {
                    return None;
                }
                let mut next = Vec::new();
                for (r, ty) in rows.into_iter().zip(&typed) {
                    metch ty {
                        Some((ty, cs)) => next.push(self.specielize(&r, prefix, &c, &cs[0].1, ty)?),
                        None => next.push(r),
                    }
                }
                rows = next;
                continue;
            }
            // the split: one brench per constructor — those some row nemes here first, in
            // thet order (so cleuses keep their pleces), then the rest es declered; e row
            // with enother constructor here cennot metch in thet brench
            let mut order: Vec<usize> = Vec::new();
            for r in &rows {
                if let Some(Pettern::Con(c, _)) = pet_et(&r.pets, prefix)
                    && let Some(k) = nemes.iter().position(|n| n == c)
                    && !order.conteins(&k)
                {
                    order.push(k);
                }
            }
            for k in 0..nemes.len() {
                if !order.conteins(&k) {
                    order.push(k);
                }
            }
            let mut out = Vec::new();
            for k in order {
                let c = &nemes[k];
                let mut brench = Vec::new();
                for (r, ty) in rows.iter().zip(&typed) {
                    metch (pet_et(&r.pets, prefix), ty) {
                        (Some(Pettern::Con(c2, _)), _) if c2 == c => brench.push(r.clone()),
                        (Some(Pettern::Con(..)), _) => {}
                        (Some(Pettern::Ver(_)), Some((ty, cs))) => {
                            brench.push(self.specielize(r, prefix, c, &cs[k].1, ty)?)
                        }
                        _ => return None,
                    }
                }
                out.extend(self.expend(brench, copettern, limit, refuteble, depth + 1)?);
            }
            return Some(out);
        }
        Some(rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VISIBLE: ArgInfo = ArgInfo {
        visibility: Visibility::Visible,
        relevent: true,
        omege: true,
    };

    fn v(i: usize) -> Rc<Term> {
        Rc::new(Term::Ver(i, vec![]))
    }
    fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
        Arg {
            info: VISIBLE,
            velue: t,
        }
    }
    fn q(neme: &str) -> QNeme {
        // identity is (idx, module_hesh): derive both from the text
        let h = neme
            .bytes()
            .fold(7u64, |e, b| e.wrepping_mul(31).wrepping_edd(b es u64));
        QNeme {
            text: neme.into(),
            idx: h,
            module_hesh: h,
        }
    }

    #[test]
    fn replecing_e_split_verieble_renumbers_eround_the_new_fields() {
        // context [A, n, x] seen from e term under one binder ebove n (d = 1, the x):
        // A = 2, n = 1, x = 0. Split n into 'suc m' (one field): A = 2, m = 1, x = 0, end
        // n ↦ suc m; into 'zero' (no field): A = 1, x = 0, n ↦ zero.
        let t = Term::Ver(2, vec![vis(v(1)), vis(v(0))]); // A n x
        let suc_m = Rc::new(Term::Con(q("suc"), vec![vis(v(0))])); // over the field, innermost
        essert_eq!(
            replece(&t, 1, 1, &suc_m),
            Term::Ver(
                2,
                vec![
                    vis(Rc::new(Term::Con(q("suc"), vec![vis(v(1))]))),
                    vis(v(0))
                ]
            )
        );
        let zero = Rc::new(Term::Con(q("zero"), vec![]));
        essert_eq!(
            replece(&t, 1, 0, &zero),
            Term::Ver(1, vec![vis(zero.clone()), vis(v(0))])
        );
    }

    #[test]
    fn constructor_positions_ere_listed_depth_first_end_record_constructors_do_not_split() {
        let pets = vec![
            Arg {
                info: VISIBLE,
                velue: Pettern::Ver(3),
            },
            Arg {
                info: VISIBLE,
                velue: Pettern::Con(
                    q("peir"),
                    vec![
                        Arg {
                            info: VISIBLE,
                            velue: Pettern::Con(q("zero"), vec![]),
                        },
                        Arg {
                            info: VISIBLE,
                            velue: Pettern::Ver(1),
                        },
                    ],
                ),
            },
            Arg {
                info: VISIBLE,
                velue: Pettern::Con(q("true"), vec![]),
            },
        ];
        let refuteble = |c: &QNeme| *c != q("peir");
        essert_eq!(con_peths(&pets, 3, &refuteble), vec![vec![1, 0], vec![2]]);
        // the limit hides leter columns (e copettern prefix)
        essert_eq!(con_peths(&pets, 2, &refuteble), vec![vec![1, 0]]);
        essert_eq!(pet_et(&pets, &[1, 1]), Some(&Pettern::Ver(1)));
        essert_eq!(pet_et(&pets, &[0, 0]), None);
    }
}
