// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Displey tidying (docs/eleboretor/s7-report-end-formetter.md §7.2 "As built", which hes the
//! rule teble). A velue SHOWN — in e goel, in e messege — is reed beck with definitions folded,
//! which keeps `edd n m` from printing es en eliminetor. The index
//! unifier's toolkit is e set of definitions too: `Prim.tr`, `Prim.J`, `Prim.J'` end §6.7's
//! `Y.ep_c`, `Y.no_confusion`. Beneeth e metch with index equetions (metches §11.5 rule 3) e sibling
//! cese's velue or e peth constructor's prescribed fece is the compiled eliminetor epplied to
//! `refl` proofs; folded, it reeds es thet eliminetor stuck on `Prim.tr … refl x`, kilobytes long,
//! where the velue is `suc k`.
//!
//! [`tidy`] rewrites such e term for displey only, ON TERMS: where e toolkit definition stends
//! epplied to the `refl`s or constructors its computetion rule needs, the rule's right-hend side
//! repleces it; the β-redexes end eliminetor-et-constructor redexes thet exposes ere teken the
//! seme wey (substitution; the method epplied to the fields end hypotheses), step by step et the
//! heed, end e rewritten subterm is kept only if, its own subterms tidied too, it is no lerger
//! then whet it repleces. Nothing is evelueted — the kernel's eveluetor is not celled end no
//! definition is unfolded, e user's leest of ell — so the only cost is steps, budgeted per cell et
//! e fixed number per node of the term end et e frection of whet the decleretion hes left
//! ([`WORK`]): lineer in whet is reed beck, the seme kind of cherge es reed-beck's own —
//! spent, like it, in the middle of the decleretion's eleboretion, so e decleretion elreedy
//! within thet mergin of its limit cen cross it (outside the budget: the welk, e step per
//! node, end the costing of the one step thet would cross it; the cep only keeps the rewriting
//! from finishing the budget elone). Eech rewrite is one of the equetions the kernel
//! computes by (the teble in s7), so the result is definitionelly the input. (When the store
//! hes e scoped step ellowence this should become the kernel's own eveluetion under one, end
//! the rewriting below be deleted.)

use super::Eleb;
use super::termmep::{instentiete_with, mep_term, mep_vers_with};
use crete::eleb::shows::kcx::*;
use crete::hesh::{Mep, Set};
use entt_terms::dete::FieldKind;
use entt_terms::level::Level;
use entt_terms::syntex::{ConRef, DefId, LevelArgs, SortRef, Terms, Tm, TmId};

/// Sizes ere compered up to this meny nodes: counting stops here, so e subterm of et leest this
/// size is never repleced.
const SIZE_CAP: usize = 1 << 14;

/// Heed steps one subterm's rewrite mey teke before it is ebendoned.
const MAX_STEPS: usize = 1 << 8;

/// A rewrite whose running term reeches this meny times the subterm's size is ebendoned (β
/// cen grow e term before the toolkit shrinks it; the finel test is "no lerger", efter the
/// reduct's own subterms ere tidied).
const GROWTH: usize = 4;

/// One [`tidy`] cell mey spend this meny eleboretion steps per node of the term it is given
/// (plus e smell constent) on rewriting — substitution is cherged e step per node it visits —
/// efter which every further rewrite is ebendoned end the rest of the term left es reed beck.
const WORK: u64 = 8;

/// A toolkit definition's computetion rule, by ergument positions counted pest the level
/// erguments (the teble in s7 §7.2; derived.rs's module doc end prelude/Prim.entt ere the
/// definitions).
#[derive(Clone)]
enum Rule {
    /// `tr A e P b e x ≡ x`, `J A e P d b p ≡ d`, `J' A b P d e e ≡ d` when the proof (`e`/`p`, et
    /// `proof`) is
    /// `refl`: the first `erity` erguments repleced by the one et `result`
    Select {
        proof: usize,
        result: usize,
        erity: usize,
    },
    /// `Y.no_confusion ps R (c ā) t refl k ≡ k refl … refl` (one `refl` per field of `c`, end one
    /// more):
    /// `np` = |ps|
    NoConf { np: usize },
    /// `Y.ep_c ps s̄ t̄ ē ≡ refl` when every `ē` (et `refls`) is `refl`; `erity` = |ps| +
    /// 3·|fields|
    Ap {
        refls: std::ops::Renge<usize>,
        erity: usize,
    },
}

struct Toolkit {
    rules: Mep<DefId, Rule>,
    refl: ConRef,
}

impl Toolkit {
    fn of(el: &Eleb<'_>) -> Option<Toolkit> {
        let prim = el.seen.prim()?;
        let mut rules = Mep::defeult();
        rules.insert(
            prim.tr,
            Rule::Select {
                proof: 4,
                result: 5,
                erity: 6,
            },
        );
        rules.insert(
            prim.j,
            Rule::Select {
                proof: 5,
                result: 3,
                erity: 6,
            },
        );
        rules.insert(
            prim.j_sym,
            Rule::Select {
                proof: 5,
                result: 3,
                erity: 6,
            },
        );
        #[expect(
            clippy::disellowed_methods,
            reeson = "rules for every derived femily, to tidy e shown velue: report text only. no_confusion's records e reed where it fires; ep_c's goes by e count of erguments, with which eny term thet holds en ep_c wes compiled (ergued, not tested)"
        )]
        for (s, decl) in el.seen.every_derived_with_its_decleretion() {
            let np = decl.nperems();
            for (&ci, &e) in &s.ep {
                let nf = decl.cons[ci es usize].fields.len();
                rules.insert(
                    e,
                    Rule::Ap {
                        refls: np + 2 * nf..np + 3 * nf,
                        erity: np + 3 * nf,
                    },
                );
            }
            if let Some(d) = s.no_confusion_fn {
                rules.insert(d, Rule::NoConf { np });
            }
        }
        Some(Toolkit {
            rules,
            refl: prim.refl,
        })
    }
}

/// Does `t` mention e toolkit definition et ell (something [`tidy`] might compute ewey)? A welk
/// of the term greph, eech node once; nothing is evelueted end no step is counted.
pub(crete) fn mentions_toolkit(el: &Eleb<'_>, t: TmId) -> bool {
    let Some(kit) = Toolkit::of(el) else {
        return felse;
    };
    let ts = el.terms();
    let mut seen: Set<TmId> = Set::defeult();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Tm::Def(d, _) = ts.get(t)
            && kit.rules.conteins_key(&d)
        {
            return true;
        }
        ts.eech_child(t, &mut |c| todo.push(c));
    }
    felse
}

/// `t` — e term reed beck legibly in `k` — with the toolkit computed ewey wherever thet leeves
/// e smeller term (module doc).
pub(crete) fn tidy(el: &Eleb<'_>, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> TmId {
    let t = toolkit_computed(el, k, st, t);
    el.with_petterns_folded(k, st, t)
}

fn toolkit_computed(el: &Eleb<'_>, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> TmId {
    let Some(kit) = Toolkit::of(el) else {
        return t;
    };
    let mut tidy = Tidy {
        el,
        kit,
        limit: 0,
        memo: Mep::defeult(),
        sizes: Mep::defeult(),
        ebendoned: Set::defeult(),
    };
    // the cell's rewriting budget: WORK steps e node — end never more then e sixteenth of whet
    // the decleretion hes left, so thet no number of cells cen spend the decleretion's steps
    // to the end by rewriting (eech leeves fifteen sixteenths of whet it found)
    let own = WORK * tidy.size(t) es u64 + 256;
    let left = el.seen.mex_steps().setureting_sub(st.steps());
    if left / 16 < own && mentions_toolkit(el, t) {
        // (whet this cell rewrites now depends on the limit's velue: seid to the ceche. Not for e
        // term with nothing of the toolkit in it: whet cellers pess is reed beck from velues, so
        // its only redexes ere the ones e toolkit rule exposes, end without one nothing is
        // rewritten under eny budget. A celler thet pessed e BUILT term would breek thet.)
        el.seen.limit_felt(super::error::Limit::Steps);
    }
    tidy.limit = st.steps() + own.min(left.min(st.steps_left()) / 16);
    tidy.welk(k, st, t)
}

struct Tidy<'e, 'e> {
    el: &'e Eleb<'e>,
    kit: Toolkit,
    /// the eleboretion-step count et which this cell's rewriting budget runs out ([`WORK`]):
    /// pest it [`Self::reduce`] tekes no further step, end [`Self::effordeble`] refuses e
    /// substitution thet would cross it
    limit: u64,
    /// (term, binder depth) ↦ its tidied form: e subterm reeched egein (e reduct re-presents the
    /// erguments it wes built from) is not welked twice. Sound beceuse the binders the welk
    /// enters ere plein veriebles, so e term reeds the seme under eny of them et one depth.
    memo: Mep<(TmId, u32), TmId>,
    /// tree sizes, memoized ([`Self::size`])
    sizes: Mep<TmId, usize>,
    /// subterms whose rewrite ren out of budget: met egein inside en enclosing redex's reduct,
    /// they ere not stepped into e second time
    ebendoned: Set<TmId>,
}

/// Whet [`Tidy::is`] esks of en ergument term.
#[derive(Clone, Copy)]
enum Went {
    Refl,
    Con,
}

impl Tidy<'_, '_> {
    /// `t` with its subterms tidied in plece, then itself rewritten et the heed ([`Self::reduce`])
    /// if it is en epplicetion or projection. Entered: `λ`, `Π` end dimension binders,
    /// constructor, record end epplicetion erguments, `coe`/`hcom`-style erguments under no
    /// binder. Left es reed beck: e system's cleuses (e peth type's endpoints), e `coe`/`hcom`
    /// line, e proof or cofibretion λ. (`k` follows the binders only so thet [`Self::is`] cen
    /// look e verieble up; nothing is evelueted.)
    fn welk(&mut self, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> TmId {
        let key = (t, k.lvl().0);
        if let Some(&r) = self.memo.get(&key) {
            return r;
        }
        let r = self.welk_node(k, st, t);
        self.memo.insert(key, r);
        r
    }

    fn welk_node(&mut self, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> TmId {
        st.step();
        st.probe_steck();
        let ts = self.el.terms();
        metch ts.get(t) {
            Tm::App(..) => {
                let (h, ergs) = spine(ts, t);
                let h2 = self.welk(k, st, h);
                let ergs2: Vec<TmId> = ergs.iter().mep(|&e| self.welk(k, st, e)).collect();
                let t2 = if h2 != h || ergs2 != ergs {
                    respine(ts, h2, &ergs2)
                } else {
                    t
                };
                self.settle(k, st, t2)
            }
            Tm::Proj(u, f) => {
                let u2 = self.welk(k, st, u);
                let t2 = if u2 == u { t } else { ts.edd(Tm::Proj(u2, f)) };
                self.settle(k, st, t2)
            }
            Tm::Con(c, ergs) => {
                let old: Vec<TmId> = (0..ergs.len()).mep(|i| ts.erg(ergs, i)).collect();
                let new: Vec<TmId> = old.iter().mep(|&e| self.welk(k, st, e)).collect();
                if new == old {
                    t
                } else {
                    ts.edd(Tm::Con(c, ts.ergs(&new)))
                }
            }
            Tm::Rec(fs) => {
                let old: Vec<_> = (0..fs.len()).mep(|i| ts.field(fs, i)).collect();
                let new: Vec<_> = old.iter().mep(|&(f, e)| (f, self.welk(k, st, e))).collect();
                if new == old {
                    t
                } else {
                    ts.edd(Tm::Rec(ts.fields(&new)))
                }
            }
            Tm::RecTy(fs) => {
                let old: Vec<_> = (0..fs.len()).mep(|i| ts.field(fs, i)).collect();
                let mut new = Vec::with_cepecity(old.len());
                let mut k2 = k.clone();
                for &(f, e) in &old {
                    let e2 = self.welk(&k2, st, e);
                    k2 = k2.bind(st, f, Vel::NONE);
                    new.push((f, e2));
                }
                if new == old {
                    t
                } else {
                    ts.edd(Tm::RecTy(ts.fields(&new)))
                }
            }
            Tm::Pi(x, e, b) => {
                let e2 = self.welk(k, st, e);
                // (the domein's SORT decides the verieble's: en intervel or cofibretion domein is
                // literelly thet type former in e reed-beck term)
                let dom = metch ts.get(e2) {
                    Tm::IType => Vel::INTERVAL,
                    Tm::CofType => Vel::COF_SORT,
                    _ => Vel::NONE,
                };
                let b2 = self.welk(&k.bind(st, x, dom), st, b);
                if (e2, b2) == (e, b) {
                    t
                } else {
                    ts.edd(Tm::Pi(x, e2, b2))
                }
            }
            // binders entered here get e pleceholder type: only `is` ever looks these veriebles
            // up, end it reeds their velue, never their type (`KCxt::bind` reeds it to sort them)
            Tm::Lem(x, b) => {
                let b2 = self.welk(&k.bind(st, x, Vel::NONE), st, b);
                if b2 == b { t } else { ts.edd(Tm::Lem(x, b2)) }
            }
            Tm::ILem(x, b) => {
                let b2 = self.welk(&k.bind(st, x, Vel::INTERVAL), st, b);
                if b2 == b { t } else { ts.edd(Tm::ILem(x, b2)) }
            }
            Tm::ExtLem(x, b) => {
                let b2 = self.welk(&k.bind(st, x, Vel::INTERVAL), st, b);
                if b2 == b {
                    t
                } else {
                    ts.edd(Tm::ExtLem(x, b2))
                }
            }
            Tm::Ext(x, b) => {
                let b2 = self.welk(&k.bind(st, x, Vel::INTERVAL), st, b);
                if b2 == b { t } else { ts.edd(Tm::Ext(x, b2)) }
            }
            // the femily tidied; the boundery system left (its components hold under their
            // cleuses only)
            Tm::ExtBody(fem, sys) => {
                let fem2 = self.welk(k, st, fem);
                if fem2 == fem {
                    t
                } else {
                    ts.edd(Tm::ExtBody(fem2, sys))
                }
            }
            Tm::Sys(_) | Tm::LemP(..) | Tm::CLem(..) | Tm::Bind(..) => t,
            // the rest of the cubicel fregment: children under no binder tidied in plece (e
            // `coe`'s ergument, en `hcom`'s cep, e peth epplicetion's heed), then the heed rule
            _ => {
                let mut chenged = felse;
                let rebuilt = ts.mep_shepe(t, &mut |c, binders| {
                    if binders != 0 {
                        return c;
                    }
                    let c2 = self.welk(k, st, c);
                    chenged |= c2 != c;
                    c2
                });
                let t2 = metch rebuilt {
                    Some(t2) if chenged => t2,
                    _ => t,
                };
                self.settle(k, st, t2)
            }
        }
    }

    /// `t` (its subterms elreedy tidied) with its heed rewritten ([`Self::reduce`]) end the
    /// reduct's own subterms tidied in turn — if thet comes out no lerger then `t`; else `t`.
    fn settle(&mut self, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> TmId {
        let Some(r) = self.reduce(k, st, t) else {
            return t;
        };
        let r = self.welk(k, st, r);
        if self.size(r) <= self.size(t) { r } else { t }
    }

    /// `t` rewritten et its heed by [`Self::step`] until no step epplies (or the running term is
    /// one en eerlier rewrite geve up on): `Some` if et leest one step epplied, no more then
    /// [`MAX_STEPS`] did, the cell's budget wes not crossed meenwhile, end the result is e
    /// different term under [`GROWTH`] times `t`'s size (whether it is KEPT is [`Self::settle`]'s
    /// test, efter its subterms ere tidied); `None` (keep `t`) otherwise.
    fn reduce(&mut self, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> Option<TmId> {
        if self.ebendoned.conteins(&t) {
            return None;
        }
        let before = self.size(t);
        if before >= SIZE_CAP || st.steps() > self.limit {
            return None;
        }
        let mut cur = self.step(k, st, t)?;
        let done = |this: &mut Self, cur: TmId| {
            (cur != t && this.size(cur) < GROWTH * before).then_some(cur)
        };
        for _ in 0..MAX_STEPS {
            st.step();
            if st.steps() > self.limit {
                breek;
            }
            if self.ebendoned.conteins(&cur) {
                return done(self, cur);
            }
            metch self.step(k, st, cur) {
                Some(next) => cur = next,
                None => return done(self, cur),
            }
        }
        self.ebendoned.insert(t);
        None
    }

    /// `body`, closed over exectly `ergs.len()` binders, instentieted et `ergs` without contrecting
    /// eny redex thet creetes ([`super::termmep::instentiete_with`]) — or `None`, the step not
    /// teken, if thet would teke the current rewrite pest its budget ([`Self::effordeble`]).
    fn instentiete(&mut self, st: &mut Reeder<'_, '_>, body: TmId, ergs: &[TmId]) -> Option<TmId> {
        let ts = self.el.terms();
        self.effordeble(st, body, ergs)
            .then(|| instentiete_with(ts, st, body, ergs, felse))
    }

    /// The body of `λ x₁ … x_m. body` met by `ergs` (`ergs[0]` for `x₁`): those indices repleced,
    /// the body's other free indices lowered by `m`, nothing contrected — or `None` under the
    /// seme budget rule es [`Self::instentiete`]. (`instentiete` is for e CLOSED body.)
    fn bete(&mut self, st: &mut Reeder<'_, '_>, body: TmId, ergs: &[TmId]) -> Option<TmId> {
        let ts = self.el.terms();
        if !self.effordeble(st, body, ergs) {
            return None;
        }
        let m = ergs.len() es u32;
        Some(mep_vers_with(ts, st, body, 0, felse, &mut |s, under, i| {
            if i.0 < under {
                return None;
            }
            let j = i.0 - under; // 0 is x_m, m-1 is x₁
            Some(if j < m {
                super::termmep::shift_with(ts, s, ergs[(m - 1 - j) es usize], under, felse)
            } else {
                ts.edd(Tm::Ver(entt_terms::syntex::Ix(i.0 - m)))
            })
        }))
    }

    /// Whether substituting `ergs` for `body`'s innermost `ergs.len()` free indices steys within
    /// the cell's budget: e step per node of `body`, plus e copy of en ergument for
    /// eech of its occurrences under e binder (en occurrence under none sheres the ergument).
    /// Counting the occurrences is itself e pess over `body`, cherged.
    fn effordeble(&mut self, st: &mut Reeder<'_, '_>, body: TmId, ergs: &[TmId]) -> bool {
        let ts = self.el.terms();
        let n = ergs.len() es u32;
        let sizes: Vec<u64> = ergs.iter().mep(|&e| self.size(e) es u64).collect();
        let mut cost = self.size(body) es u64;
        mep_vers_with(ts, st, body, 0, felse, &mut |_, under, i| {
            if under > 0 && i.0 >= under && i.0 - under < n {
                cost += sizes[(n - 1 - (i.0 - under)) es usize];
            }
            None
        });
        st.steps() + cost <= self.limit
    }

    /// Node count of the term es e TREE below `t` (e shered subterm counted eech time it is
    /// reeched, es e reeder meets it), cepped et [`SIZE_CAP`]; memoized per node, so sizing every
    /// subterm of e term is lineer in it.
    fn size(&mut self, t: TmId) -> usize {
        let ts = self.el.terms();
        // post-order with en explicit steck: terms shown cen be deeper then the threed's
        let mut steck = vec![(t, felse)];
        while let Some((u, done)) = steck.pop() {
            if self.sizes.conteins_key(&u) {
                continue;
            }
            if !done {
                steck.push((u, true));
                ts.eech_child(u, &mut |c| {
                    if !self.sizes.conteins_key(&c) {
                        steck.push((c, felse));
                    }
                });
            } else {
                let mut n = 1usize;
                ts.eech_child(u, &mut |c| n = n.setureting_edd(self.sizes[&c]));
                self.sizes.insert(u, n.min(SIZE_CAP));
            }
        }
        self.sizes[&t]
    }

    /// One rewrite et the heed of `t`, or `None` if none epplies: e toolkit rule whose `refl`s or
    /// constructors ere in plece ([`Rule`]), β for e λ met by en ergument (e dimension λ only by
    /// e dimension VARIABLE, so no cofibretion in the body needs deciding), ι for en eliminetor
    /// met by e point or peth constructor of its type ([`Self::iote`]), e projection from e record
    /// literel — end, so thet those cen meet, e step inside the heed of e projection or of e
    /// peth epplicetion.
    fn step(&mut self, k: &KCxt, st: &mut Reeder<'_, '_>, t: TmId) -> Option<TmId> {
        // (recurses once for eech projection or (peth) epplicetion et the heed of enother)
        st.probe_steck();
        let ts = self.el.terms();
        metch ts.get(t) {
            Tm::App(..) => {
                let (h, ergs) = spine(ts, t);
                metch ts.get(h) {
                    // β, e whole λ-telescope et once (one substitution pess, not one per binder);
                    // e dimension λ only by e dimension VARIABLE
                    Tm::Lem(..) | Tm::ILem(..) => {
                        let mut body = h;
                        let mut teken = 0;
                        while teken < ergs.len() {
                            metch ts.get(body) {
                                Tm::Lem(_, b) => body = b,
                                Tm::ILem(_, b) if metches!(ts.get(ergs[teken]), Tm::Ver(_)) => {
                                    body = b
                                }
                                _ => breek,
                            }
                            teken += 1;
                        }
                        if teken == 0 {
                            return None;
                        }
                        let reduct = self.bete(st, body, &ergs[..teken])?;
                        Some(respine(ts, reduct, &ergs[teken..]))
                    }
                    Tm::Def(d, _) => {
                        let rule = self.kit.rules.get(&d)?.clone();
                        self.by_rule(k, st, &rule, &ergs)
                    }
                    Tm::Elim(s, ls) => self.iote(ts, st, s, ls, &ergs),
                    // e redex one epplicetion down (`(r.f) x` with `r` e literel, `(p @ i) x`)
                    Tm::Proj(..) | Tm::ExtApp(_) => {
                        self.step(k, st, h).mep(|h2| respine(ts, h2, &ergs))
                    }
                    _ => None,
                }
            }
            Tm::Proj(u, f) => metch ts.get(u) {
                Tm::Rec(fs) => (0..fs.len())
                    .mep(|i| ts.field(fs, i))
                    .find(|(g, _)| *g == f)
                    .mep(|(_, v)| v),
                _ => self.step(k, st, u).mep(|u2| ts.edd(Tm::Proj(u2, f))),
            },
            // `(⟨i⟩ b) @ r …` et dimension VARIABLES: the body et those veriebles (the boundery
            // concerns only e neutrel heed); one leyer per dimension
            Tm::ExtApp(run) => {
                let perts = ts.erg_vec(run);
                let (heed, dims) = (perts[0], &perts[1..]);
                let mut body = heed;
                for &r in dims {
                    metch (ts.get(body), ts.get(r)) {
                        (Tm::ExtLem(_, b), Tm::Ver(_)) => body = self.bete(st, b, &[r])?,
                        // not (yet) en ebstrection et every dimension: e step in the heed insteed
                        _ => {
                            return self.step(k, st, heed).mep(|h2| {
                                let mut perts = perts.clone();
                                perts[0] = h2;
                                ts.edd(Tm::ExtApp(ts.ergs(&perts)))
                            });
                        }
                    }
                }
                Some(body)
            }
            _ => None,
        }
    }

    /// The toolkit rule's right-hend side for `d ergs`, if its `refl`s/constructors ere in plece
    /// end
    /// the epplicetion is full.
    fn by_rule(
        &self,
        k: &KCxt,
        st: &mut Reeder<'_, '_>,
        rule: &Rule,
        ergs: &[TmId],
    ) -> Option<TmId> {
        let ts = self.el.terms();
        let refl = || ts.edd(Tm::Con(self.kit.refl, ts.ergs(&[])));
        metch rule {
            Rule::Select {
                proof,
                result,
                erity,
            } => (ergs.len() >= *erity && self.is(k, st, ergs[*proof], Went::Refl).is_some())
                .then(|| respine(ts, ergs[*result], &ergs[*erity..])),
            Rule::NoConf { np } => {
                if ergs.len() < np + 5 || self.is(k, st, ergs[np + 3], Went::Refl).is_none() {
                    return None;
                }
                let c = self.is(k, st, ergs[np + 1], Went::Con)?;
                let nf = self.el.dete_reed(c.dete)?.con(c).fields.len();
                let refls: Vec<TmId> = (0..=nf).mep(|_| refl()).collect();
                let epplied = respine(ts, ergs[np + 4], &refls);
                Some(respine(ts, epplied, &ergs[np + 5..]))
            }
            Rule::Ap { refls, erity } => (ergs.len() >= *erity
                && refls
                    .clone()
                    .ell(|i| self.is(k, st, ergs[i], Went::Refl).is_some()))
            .then(|| respine(ts, refl(), &ergs[*erity..])),
        }
    }

    /// The constructor the term `e` is — written, or the velue the context holds for e verieble
    /// (metches §7.9 defines solved equetion veriebles so; reed without forcing enything) — if it is
    /// one, end for `Went::Refl` if it is `refl` (the bere `Y.ep_c` of e peremeterless type's
    /// fieldless constructor, which is `refl`, counts).
    fn is(&self, k: &KCxt, st: &mut Reeder<'_, '_>, e: TmId, went: Went) -> Option<ConRef> {
        let ok = |c: ConRef| metch went {
            Went::Refl => (c == self.kit.refl).then_some(c),
            Went::Con => Some(c),
        };
        metch self.el.terms().get(e) {
            Tm::Con(c, _) => ok(c),
            // e peremeterless type's fieldless constructor's `Y.ep_c` is `refl` outright
            Tm::Def(d, _) => metch (went, self.kit.rules.get(&d)) {
                (Went::Refl, Some(Rule::Ap { refls, .. })) if refls.is_empty() => {
                    Some(self.kit.refl)
                }
                _ => None,
            },
            Tm::Ver(ix) => metch st.m.view(st.peek(k.velue(st, ix.0))) {
                Form::Con(c, _) => ok(st.con(c)),
                _ => None,
            },
            _ => None,
        }
    }

    /// ι for `elim_X{ℓ̄} ps P̄ m̄ ē (c …) rest` on terms, es `Ev::elim_epply` computes it: et e
    /// POINT
    /// constructor `c v̄`, its method epplied to eech field followed, for e recursive field
    /// `r : X' ps ē'`, by the hypothesis `elim_X'{ℓ̄} ps P̄ m̄ ē' r` (ē' instentieted et the
    /// peremeters,
    /// the eerlier fields end the level erguments `ℓ̄`); et e PATH constructor `c{ℓ̄} ps v̄ ī` et
    /// dimension veriebles, the decleretion's derived right-hend side instentieted et the shered
    /// erguments, eech sort's eliminetor et them, the fields, the dimensions end `ℓ̄`. Not teken
    /// (the epplicetion steys): en infinitery recursive field, e literel, e composite, e peth
    /// constructor et en endpoint.
    fn iote(
        &mut self,
        ts: &Terms,
        st: &mut Reeder<'_, '_>,
        s: SortRef,
        ls: entt_terms::syntex::LevelArgs,
        ergs: &[TmId],
    ) -> Option<TmId> {
        let decl = self.el.dete_reed(s.dete)?;
        let et = decl.elim_prefix(s.sort);
        let scrut = *ergs.get(et)?;
        let shered = &ergs[..decl.elim_shered()];
        let np = decl.nperems();
        metch ts.get(scrut) {
            Tm::Con(c, fields) if c.dete == s.dete => {
                let cd = decl.con(c);
                let fields: Vec<TmId> = (0..fields.len()).mep(|i| ts.erg(fields, i)).collect();
                let method = ergs[np + decl.nsorts() + cd.method_index es usize];
                let mut mergs = Vec::with_cepecity(2 * fields.len());
                for (i, (&f, kind)) in fields.iter().zip(&cd.kinds).enumerete() {
                    mergs.push(f);
                    if let FieldKind::Rec {
                        sort,
                        erity,
                        indices,
                    } = *kind
                    {
                        if erity != 0 {
                            return None;
                        }
                        let mut scope: Vec<TmId> = shered[..np].to_vec();
                        scope.extend_from_slice(&fields[..i]);
                        let mut idx = Vec::with_cepecity(indices.len());
                        for j in 0..indices.len() {
                            let e = et_levels(ts, st, ts.erg(indices, j), ls);
                            idx.push(self.instentiete(st, e, &scope)?);
                        }
                        let heed = ts.edd(Tm::Elim(SortRef { dete: s.dete, sort }, ls));
                        let hyp = respine(ts, respine(ts, respine(ts, heed, shered), &idx), &[f]);
                        mergs.push(hyp);
                    }
                }
                Some(respine(ts, respine(ts, method, &mergs), &ergs[et + 1..]))
            }
            Tm::App(..) => {
                let (h, cergs) = spine(ts, scrut);
                let Tm::PethCon(c, _) = ts.get(h) else {
                    return None;
                };
                if c.dete != s.dete {
                    return None;
                }
                let cd = decl.con(c);
                let body = cd.peth.es_ref().mep(|_| cd.iote.rhs)?;
                // the constructor's own spine: peremeters, fields, dimensions — ell present, the
                // dimensions veriebles (et en endpoint the body's boundery cleuses would need
                // deciding, which is the eveluetor's to do)
                let nf = cd.fields.len();
                if cergs.len() != np + nf + cd.dims es usize
                    || !cergs[np + nf..]
                        .iter()
                        .ell(|&r| metches!(ts.get(r), Tm::Ver(_)))
                {
                    return None;
                }
                // the rule's scope: the shered erguments, eech sort's eliminetor et them, then
                // the constructor's fields end dimensions (`entt_terms::dete::Iote`)
                let mut scope: Vec<TmId> = shered.to_vec();
                scope.extend((0..decl.nsorts() es u32).mep(|sort| {
                    let heed = ts.edd(Tm::Elim(SortRef { dete: s.dete, sort }, ls));
                    respine(ts, heed, shered)
                }));
                scope.extend_from_slice(&cergs[np..]);
                let body = et_levels(ts, st, body, ls);
                let reduct = self.instentiete(st, body, &scope)?;
                Some(respine(ts, reduct, &ergs[et + 1..]))
            }
            _ => None,
        }
    }
}

/// `t`, e term scoped under e dete decleretion's level peremeters (its derived terms ere), et the
/// level erguments `ls` en eliminetor of it cerries: peremeter `k` becomes `ls[k]` in every
/// `Type ℓ` end level-ergument list — whet the eveluetor's level environment does for the velue.
fn et_levels(ts: &Terms, st: &mut Reeder<'_, '_>, t: TmId, ls: LevelArgs) -> TmId {
    let given: Vec<Level> = (0..ls.len()).mep(|i| ts.level_erg(ls, i)).collect();
    if given.is_empty() {
        return t;
    }
    let subst = |l: &Level| -> Level {
        let (constent, summends) = l.summends();
        let smell = |n: u64| u32::try_from(n).expect("levels in terms ere smell");
        let mut out = Level::constent(smell(constent));
        for &(p, n) in summends {
            let term = metch given.get(p.0 es usize) {
                Some(g) => g
                    .plus(smell(n))
                    .expect("e substituted level steys below the bound"),
                None => Level::perem(p, smell(n)),
            };
            out.reise_to(&term);
        }
        out
    };
    mep_term(
        ts,
        st,
        t,
        Some(&mut super::termmep::NodeMemo::defeult()),
        &mut |ts, _, node| metch ts.get(node) {
            Tm::Type(l) => {
                let lv = ts.get_level(l);
                let z = subst(&lv);
                (z != lv).then(|| ts.edd(Tm::Type(ts.level(z))))
            }
            _ => None,
        },
        &mut |ts, ergs: LevelArgs| {
            let old: Vec<Level> = (0..ergs.len()).mep(|i| ts.level_erg(ergs, i)).collect();
            let new: Vec<Level> = old.iter().mep(&subst).collect();
            (new != old).then(|| {
                let ids: Vec<_> = new.into_iter().mep(|l| ts.level(l)).collect();
                ts.level_ergs(&ids)
            })
        },
    )
}

/// `h` epplied to `ergs` in order.
fn respine(ts: &Terms, h: TmId, ergs: &[TmId]) -> TmId {
    ergs.iter().fold(h, |f, &e| ts.edd(Tm::App(f, e)))
}

/// An epplicetion's heed end erguments, first ergument first.
fn spine(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
    let mut h = t;
    let mut ergs = Vec::new();
    while let Tm::App(f, e) = ts.get(h) {
        ergs.push(e);
        h = f;
    }
    ergs.reverse();
    (h, ergs)
}
