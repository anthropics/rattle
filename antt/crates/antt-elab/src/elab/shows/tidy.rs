// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Display tidying (docs/elaborator/s7-report-and-formatter.md §7.2 "As built", which has the
//! rule table). A value SHOWN — in a goal, in a message — is read back with definitions folded,
//! which keeps `add n m` from printing as an eliminator. The index
//! unifier's toolkit is a set of definitions too: `Prim.tr`, `Prim.J`, `Prim.J'` and §6.7's
//! `Y.ap_c`, `Y.no_confusion`. Beneath a match with index equations (matches §11.5 rule 3) a sibling
//! case's value or a path constructor's prescribed face is the compiled eliminator applied to
//! `refl` proofs; folded, it reads as that eliminator stuck on `Prim.tr … refl x`, kilobytes long,
//! where the value is `suc k`.
//!
//! [`tidy`] rewrites such a term for display only, ON TERMS: where a toolkit definition stands
//! applied to the `refl`s or constructors its computation rule needs, the rule's right-hand side
//! replaces it; the β-redexes and eliminator-at-constructor redexes that exposes are taken the
//! same way (substitution; the method applied to the fields and hypotheses), step by step at the
//! head, and a rewritten subterm is kept only if, its own subterms tidied too, it is no larger
//! than what it replaces. Nothing is evaluated — the kernel's evaluator is not called and no
//! definition is unfolded, a user's least of all — so the only cost is steps, budgeted per call at
//! a fixed number per node of the term and at a fraction of what the declaration has left
//! ([`WORK`]): linear in what is read back, the same kind of charge as read-back's own —
//! spent, like it, in the middle of the declaration's elaboration, so a declaration already
//! within that margin of its limit can cross it (outside the budget: the walk, a step per
//! node, and the costing of the one step that would cross it; the cap only keeps the rewriting
//! from finishing the budget alone). Each rewrite is one of the equations the kernel
//! computes by (the table in s7), so the result is definitionally the input. (When the store
//! has a scoped step allowance this should become the kernel's own evaluation under one, and
//! the rewriting below be deleted.)

use super::Elab;
use super::termmap::{instantiate_with, map_term, map_vars_with};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use antt_terms::data::FieldKind;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, SortRef, Terms, Tm, TmId};

/// Sizes are compared up to this many nodes: counting stops here, so a subterm of at least this
/// size is never replaced.
const SIZE_CAP: usize = 1 << 14;

/// Head steps one subterm's rewrite may take before it is abandoned.
const MAX_STEPS: usize = 1 << 8;

/// A rewrite whose running term reaches this many times the subterm's size is abandoned (β
/// can grow a term before the toolkit shrinks it; the final test is "no larger", after the
/// reduct's own subterms are tidied).
const GROWTH: usize = 4;

/// One [`tidy`] call may spend this many elaboration steps per node of the term it is given
/// (plus a small constant) on rewriting — substitution is charged a step per node it visits —
/// after which every further rewrite is abandoned and the rest of the term left as read back.
const WORK: u64 = 8;

/// A toolkit definition's computation rule, by argument positions counted past the level
/// arguments (the table in s7 §7.2; derived.rs's module doc and prelude/Prim.antt are the
/// definitions).
#[derive(Clone)]
enum Rule {
    /// `tr A a P b e x ≡ x`, `J A a P d b p ≡ d`, `J' A b P d a e ≡ d` when the proof (`e`/`p`, at
    /// `proof`) is
    /// `refl`: the first `arity` arguments replaced by the one at `result`
    Select {
        proof: usize,
        result: usize,
        arity: usize,
    },
    /// `Y.no_confusion ps R (c ā) t refl k ≡ k refl … refl` (one `refl` per field of `c`, and one
    /// more):
    /// `np` = |ps|
    NoConf { np: usize },
    /// `Y.ap_c ps s̄ t̄ ē ≡ refl` when every `ē` (at `refls`) is `refl`; `arity` = |ps| +
    /// 3·|fields|
    Ap {
        refls: std::ops::Range<usize>,
        arity: usize,
    },
}

struct Toolkit {
    rules: Map<DefId, Rule>,
    refl: ConRef,
}

impl Toolkit {
    fn of(el: &Elab<'_>) -> Option<Toolkit> {
        let prim = el.seen.prim()?;
        let mut rules = Map::default();
        rules.insert(
            prim.tr,
            Rule::Select {
                proof: 4,
                result: 5,
                arity: 6,
            },
        );
        rules.insert(
            prim.j,
            Rule::Select {
                proof: 5,
                result: 3,
                arity: 6,
            },
        );
        rules.insert(
            prim.j_sym,
            Rule::Select {
                proof: 5,
                result: 3,
                arity: 6,
            },
        );
        #[expect(
            clippy::disallowed_methods,
            reason = "rules for every derived family, to tidy a shown value: report text only. no_confusion's records a read where it fires; ap_c's goes by a count of arguments, with which any term that holds an ap_c was compiled (argued, not tested)"
        )]
        for (s, decl) in el.seen.every_derived_with_its_declaration() {
            let np = decl.nparams();
            for (&ci, &a) in &s.ap {
                let nf = decl.cons[ci as usize].fields.len();
                rules.insert(
                    a,
                    Rule::Ap {
                        refls: np + 2 * nf..np + 3 * nf,
                        arity: np + 3 * nf,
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

/// Does `t` mention a toolkit definition at all (something [`tidy`] might compute away)? A walk
/// of the term graph, each node once; nothing is evaluated and no step is counted.
pub(crate) fn mentions_toolkit(el: &Elab<'_>, t: TmId) -> bool {
    let Some(kit) = Toolkit::of(el) else {
        return false;
    };
    let ts = el.terms();
    let mut seen: Set<TmId> = Set::default();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Tm::Def(d, _) = ts.get(t)
            && kit.rules.contains_key(&d)
        {
            return true;
        }
        ts.each_child(t, &mut |c| todo.push(c));
    }
    false
}

/// `t` — a term read back legibly in `k` — with the toolkit computed away wherever that leaves
/// a smaller term (module doc).
pub(crate) fn tidy(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    let t = toolkit_computed(el, k, st, t);
    el.with_patterns_folded(k, st, t)
}

fn toolkit_computed(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    let Some(kit) = Toolkit::of(el) else {
        return t;
    };
    let mut tidy = Tidy {
        el,
        kit,
        limit: 0,
        memo: Map::default(),
        sizes: Map::default(),
        abandoned: Set::default(),
    };
    // the call's rewriting budget: WORK steps a node — and never more than a sixteenth of what
    // the declaration has left, so that no number of calls can spend the declaration's steps
    // to the end by rewriting (each leaves fifteen sixteenths of what it found)
    let own = WORK * tidy.size(t) as u64 + 256;
    let left = el.seen.max_steps().saturating_sub(st.steps());
    if left / 16 < own && mentions_toolkit(el, t) {
        // (what this call rewrites now depends on the limit's value: said to the cache. Not for a
        // term with nothing of the toolkit in it: what callers pass is read back from values, so
        // its only redexes are the ones a toolkit rule exposes, and without one nothing is
        // rewritten under any budget. A caller that passed a BUILT term would break that.)
        el.seen.limit_felt(super::error::Limit::Steps);
    }
    tidy.limit = st.steps() + own.min(left.min(st.steps_left()) / 16);
    tidy.walk(k, st, t)
}

struct Tidy<'e, 'a> {
    el: &'e Elab<'a>,
    kit: Toolkit,
    /// the elaboration-step count at which this call's rewriting budget runs out ([`WORK`]):
    /// past it [`Self::reduce`] takes no further step, and [`Self::affordable`] refuses a
    /// substitution that would cross it
    limit: u64,
    /// (term, binder depth) ↦ its tidied form: a subterm reached again (a reduct re-presents the
    /// arguments it was built from) is not walked twice. Sound because the binders the walk
    /// enters are plain variables, so a term reads the same under any of them at one depth.
    memo: Map<(TmId, u32), TmId>,
    /// tree sizes, memoized ([`Self::size`])
    sizes: Map<TmId, usize>,
    /// subterms whose rewrite ran out of budget: met again inside an enclosing redex's reduct,
    /// they are not stepped into a second time
    abandoned: Set<TmId>,
}

/// What [`Tidy::is`] asks of an argument term.
#[derive(Clone, Copy)]
enum Want {
    Refl,
    Con,
}

impl Tidy<'_, '_> {
    /// `t` with its subterms tidied in place, then itself rewritten at the head ([`Self::reduce`])
    /// if it is an application or projection. Entered: `λ`, `Π` and dimension binders,
    /// constructor, record and application arguments, `coe`/`hcom`-style arguments under no
    /// binder. Left as read back: a system's clauses (a path type's endpoints), a `coe`/`hcom`
    /// line, a proof or cofibration λ. (`k` follows the binders only so that [`Self::is`] can
    /// look a variable up; nothing is evaluated.)
    fn walk(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let key = (t, k.lvl().0);
        if let Some(&r) = self.memo.get(&key) {
            return r;
        }
        let r = self.walk_node(k, st, t);
        self.memo.insert(key, r);
        r
    }

    fn walk_node(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        st.step();
        st.probe_stack();
        let ts = self.el.terms();
        match ts.get(t) {
            Tm::App(..) => {
                let (h, args) = spine(ts, t);
                let h2 = self.walk(k, st, h);
                let args2: Vec<TmId> = args.iter().map(|&a| self.walk(k, st, a)).collect();
                let t2 = if h2 != h || args2 != args {
                    respine(ts, h2, &args2)
                } else {
                    t
                };
                self.settle(k, st, t2)
            }
            Tm::Proj(u, f) => {
                let u2 = self.walk(k, st, u);
                let t2 = if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) };
                self.settle(k, st, t2)
            }
            Tm::Con(c, args) => {
                let old: Vec<TmId> = (0..args.len()).map(|i| ts.arg(args, i)).collect();
                let new: Vec<TmId> = old.iter().map(|&a| self.walk(k, st, a)).collect();
                if new == old {
                    t
                } else {
                    ts.add(Tm::Con(c, ts.args(&new)))
                }
            }
            Tm::Rec(fs) => {
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let new: Vec<_> = old.iter().map(|&(f, a)| (f, self.walk(k, st, a))).collect();
                if new == old {
                    t
                } else {
                    ts.add(Tm::Rec(ts.fields(&new)))
                }
            }
            Tm::RecTy(fs) => {
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let mut new = Vec::with_capacity(old.len());
                let mut k2 = k.clone();
                for &(f, a) in &old {
                    let a2 = self.walk(&k2, st, a);
                    k2 = k2.bind(st, f, Val::NONE);
                    new.push((f, a2));
                }
                if new == old {
                    t
                } else {
                    ts.add(Tm::RecTy(ts.fields(&new)))
                }
            }
            Tm::Pi(x, a, b) => {
                let a2 = self.walk(k, st, a);
                // (the domain's SORT decides the variable's: an interval or cofibration domain is
                // literally that type former in a read-back term)
                let dom = match ts.get(a2) {
                    Tm::IType => Val::INTERVAL,
                    Tm::CofType => Val::COF_SORT,
                    _ => Val::NONE,
                };
                let b2 = self.walk(&k.bind(st, x, dom), st, b);
                if (a2, b2) == (a, b) {
                    t
                } else {
                    ts.add(Tm::Pi(x, a2, b2))
                }
            }
            // binders entered here get a placeholder type: only `is` ever looks these variables
            // up, and it reads their value, never their type (`KCxt::bind` reads it to sort them)
            Tm::Lam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::NONE), st, b);
                if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
            }
            Tm::ILam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b { t } else { ts.add(Tm::ILam(x, b2)) }
            }
            Tm::ExtLam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b {
                    t
                } else {
                    ts.add(Tm::ExtLam(x, b2))
                }
            }
            Tm::Ext(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b { t } else { ts.add(Tm::Ext(x, b2)) }
            }
            // the family tidied; the boundary system left (its components hold under their
            // clauses only)
            Tm::ExtBody(fam, sys) => {
                let fam2 = self.walk(k, st, fam);
                if fam2 == fam {
                    t
                } else {
                    ts.add(Tm::ExtBody(fam2, sys))
                }
            }
            Tm::Sys(_) | Tm::LamP(..) | Tm::CLam(..) | Tm::Bind(..) => t,
            // the rest of the cubical fragment: children under no binder tidied in place (a
            // `coe`'s argument, an `hcom`'s cap, a path application's head), then the head rule
            _ => {
                let mut changed = false;
                let rebuilt = ts.map_shape(t, &mut |c, binders| {
                    if binders != 0 {
                        return c;
                    }
                    let c2 = self.walk(k, st, c);
                    changed |= c2 != c;
                    c2
                });
                let t2 = match rebuilt {
                    Some(t2) if changed => t2,
                    _ => t,
                };
                self.settle(k, st, t2)
            }
        }
    }

    /// `t` (its subterms already tidied) with its head rewritten ([`Self::reduce`]) and the
    /// reduct's own subterms tidied in turn — if that comes out no larger than `t`; else `t`.
    fn settle(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let Some(r) = self.reduce(k, st, t) else {
            return t;
        };
        let r = self.walk(k, st, r);
        if self.size(r) <= self.size(t) { r } else { t }
    }

    /// `t` rewritten at its head by [`Self::step`] until no step applies (or the running term is
    /// one an earlier rewrite gave up on): `Some` if at least one step applied, no more than
    /// [`MAX_STEPS`] did, the call's budget was not crossed meanwhile, and the result is a
    /// different term under [`GROWTH`] times `t`'s size (whether it is KEPT is [`Self::settle`]'s
    /// test, after its subterms are tidied); `None` (keep `t`) otherwise.
    fn reduce(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> Option<TmId> {
        if self.abandoned.contains(&t) {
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
