// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From Agda's first-match clause lists to antt's exact case trees.
//!
//! Agda reads a function's clauses top to bottom and takes the first that matches: a variable
//! pattern may follow constructor patterns in the same column ('f zero = a ; f n = b'), a
//! later clause may refine a column an earlier one leaves variable, and a copattern
//! definition's clauses may split the arguments before the projection differently per field
//! ('fst (h n A) = … ; snd (h zero A) = … ; snd (h (suc n) A) = …'). antt's clauses are an
//! exact case tree (matches §4.5: every clause at a split column has a constructor
//! there, no first-match, no catch-all), and its copattern translation (decl.rs
//! copattern_body) wants one left-hand-side shape before the projection.
//!
//! Agda's coverage checker (Agda.TypeChecking.Coverage) builds a case tree from such a list:
//! it matches the clauses in order against the case at hand and splits on the leftmost variable
//! blocking the first clause that could still match. This module builds that tree for the
//! types it handles — it splits where the first clause (for copatterns: any clause) has a
//! constructor and some clause a variable, specializes the variable clause to each
//! constructor of the column's data type, and drops clauses that can no longer match — and
//! hands back the leaves as the new clause list; past a projection, each field's clauses are
//! treated the same way again.
//!
//! A leaf is a clause of the source with some variables instantiated by constructors, so it
//! means what the source meant there, and an ordinary function keeps the definitional
//! equalities of Agda's tree. Not a copattern definition: Agda splits on the projection first,
//! so 'fst (h n A)' computes at a neutral n, while antt, which has no copatterns, gets one
//! record per prefix case and computes 'h n A .fst' only once n is a constructor — a dependent
//! that relied on the former is then antt's to reject, visibly. Only plain data types are
//! split (no indices, no path constructors) and records (their one constructor); a dot,
//! absurd or literal pattern at a split position, or an ordinary function whose clauses bind
//! different numbers of arguments, leaves the clauses as they were.

use super::Emitter;
use crate::syntax::{Arg, ArgInfo, Binder, Clause, Defn, Pattern, QName, Term, Visibility, db};
use std::rc::Rc;

/// A position in a clause's patterns: a column, then constructor-argument indices below it.
type Path = Vec<usize>;

/// A constructor's fields, instantiated at a type's parameters: (how the pattern binds it, its
/// Agda name, its type under the fields before it).
type Fields = Vec<(ArgInfo, String, Rc<Term>)>;

/// A variable's type unfolded to a data type applied, with that type's constructors and their
/// fields (constructors_at).
type Ctors = (Term, Vec<(QName, Fields)>);

fn pat_at<'a>(pats: &'a [Arg<Pattern>], path: &[usize]) -> Option<&'a Pattern> {
    let (first, rest) = path.split_first()?;
    let mut p = &pats.get(*first)?.value;
    for k in rest {
        match p {
            Pattern::Con(_, ps) => p = &ps.get(*k)?.value,
            _ => return None,
        }
    }
    Some(p)
}

/// Every path, depth-first left to right within columns < limit, at which the patterns hold a
/// constructor 'refutable' says a case tree splits on (a data constructor; every
/// constructor's sub-patterns are searched, a record's is just not itself a split) — or a
/// literal, which no split here handles (expand gives up on meeting it).
fn con_paths(pats: &[Arg<Pattern>], limit: usize, refutable: &dyn Fn(&QName) -> bool) -> Vec<Path> {
    fn go(p: &Pattern, here: &mut Path, refutable: &dyn Fn(&QName) -> bool, out: &mut Vec<Path>) {
        match p {
            Pattern::Con(c, ps) => {
                if refutable(c) {
                    out.push(here.clone());
                }
                for (k, a) in ps.iter().enumerate() {
                    here.push(k);
                    go(&a.value, here, refutable, out);
                    here.pop();
                }
            }
            Pattern::Lit(_) => out.push(here.clone()),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for (j, p) in pats.iter().enumerate().take(limit) {
        go(&p.value, &mut vec![j], refutable, &mut out);
    }
    out
}

/// Replace, in a term standing under 'd' binders above the variable being split, that variable
/// (index d) by 'con' (a term over the r new field binders, which take its place) and make room
/// for the fields: indices above d grow by r − 1.
fn replace(t: &Term, d: usize, r: usize, con: &Rc<Term>) -> Term {
    let widened = db::shift(t, r as isize, d + 1);
    db::subst(&widened, d, std::slice::from_ref(con))
}

fn map_pat_vars(p: &Pattern, f: &mut dyn FnMut(usize) -> Pattern) -> Pattern {
    match p {
        Pattern::Var(v) => f(*v),
        Pattern::Absurd(v) => match f(*v) {
            Pattern::Var(w) => Pattern::Absurd(w),
            other => other,
        },
        Pattern::Con(c, ps) => Pattern::Con(
            c.clone(),
            ps.iter()
                .map(|a| Arg {
                    info: a.info,
                    value: map_pat_vars(&a.value, f),
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Does an argument term (under 'd' binders past the clause telescope) spell a pattern of
/// the clause's own left-hand side — the same variable, or the same constructor over such? A
/// dot pattern accepts any argument (so a genuine call whose prefix arguments differ from the
/// clause's only at dotted positions is taken for a self-projection — antt then meets the
/// name unbound, visibly).
pub(super) fn arg_is_pat(em: &Emitter<'_>, t: &Term, p: &Pattern, d: usize) -> bool {
    match (t, p) {
        (_, Pattern::Dot(_)) => true,
        (Term::Var(i, a), Pattern::Var(x)) => a.is_empty() && *i >= d && i - d == *x,
        (Term::Con(c, args), Pattern::Con(c2, ps)) if c == c2 => {
            let npars = em.ctors.get(c).map_or(0, |(_, n)| *n);
            args.len() >= npars
                && args[npars..].len() == ps.len()
                && args[npars..]
                    .iter()
                    .zip(ps)
                    .all(|(a, q)| arg_is_pat(em, &a.value, &q.value, d))
        }
        (Term::Lit(l), Pattern::Lit(l2)) => l == l2,
        _ => false,
    }
}

impl Emitter<'_> {
    /// Does the clause body call 'q' other than on the clause's own patterns before position
    /// 'p0' (which is how a copattern clause projects the record being defined — not a call)?
    pub fn calls_self_elsewhere(&self, q: &QName, cl: &Clause, p0: usize) -> bool {
        fn go(em: &Emitter<'_>, t: &Term, q: &QName, cl: &Clause, p0: usize, d: usize) -> bool {
            let args_go =
                |a: &[Arg<Rc<Term>>], d: usize| a.iter().any(|x| go(em, &x.value, q, cl, p0, d));
            match t {
                Term::Def(f, args) if f == q => {
                    let own = args.len() >= p0
                        && args[..p0]
                            .iter()
                            .zip(&cl.pats[..p0])
                            .all(|(a, p)| arg_is_pat(em, &a.value, &p.value, d));
                    !own || args_go(args, d)
                }
                Term::Var(_, a) | Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => {
                    args_go(a, d)
                }
                Term::Lam(_, _, b) => go(em, b, q, cl, p0, d + 1),
                Term::Pi(a, _, b) => go(em, &a.value, q, cl, p0, d) || go(em, b, q, cl, p0, d + 1),
                Term::PatLam(cs, a) => {
                    args_go(a, d)
                        || cs.iter().any(|c| {
                            let n = c.tel.len();
                            c.tel
                                .iter()
                                .enumerate()
                                .any(|(i, b)| go(em, &b.ty, q, cl, p0, d + i))
                                || c.body.as_ref().is_some_and(|b| go(em, b, q, cl, p0, d + n))
                        })
                }
                Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
                    go(em, l, q, cl, p0, d)
                }
                Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
            }
        }
        cl.body.as_ref().is_some_and(|b| go(self, b, q, cl, p0, 0))
    }

    /// Is this constructor one a case tree splits on (a data constructor, not a record's)?
    fn splits(&self, c: &QName) -> bool {
        self.ctors
            .get(c)
            .is_some_and(|(owner, _)| !self.records.contains_key(owner))
    }

    /// The constructors to specialize a variable of type 'ty' to, with their field
    /// telescopes instantiated at ty's parameters (each field's type under the fields before
    /// it), and ty unfolded to the data type applied (the constructor term takes its
    /// parameters from there): for a data type without indices or path constructors, all of
    /// them in declaration order; for a record, its constructor; otherwise None.
    fn constructors_at(&self, ty: &Term) -> Option<Ctors> {
        // through aliases ('HLevel = ℕ'): a single-clause definition without patterns unfolds
        let mut ty = ty.clone();
        let mut fuel = 4;
        let (d, args, cons, npars) = loop {
            let Term::Def(d, args) = &ty else {
                return None;
            };
            let entry = self.entry(d)?;
            match &entry.defn {
                Defn::Data { pars, cons } => break (d.clone(), args.clone(), cons.clone(), *pars),
                Defn::Record { con, .. } => {
                    let npars = self.records.get(d)?.npars;
                    break (d.clone(), args.clone(), vec![con.clone()], npars);
                }
                Defn::Function(_) if fuel > 0 => {
                    fuel -= 1;
                    ty = self.unfold_once(d, args)?;
                }
                _ => return None,
            }
        };
        let d = &d;
        // indices: the type is applied past its parameters
        if args.len() != npars {
            return None;
        }
        let params: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
        let mut out = Vec::new();
        for c in cons {
            let sig = self.sig(&c)?;
            if sig.binders.len() < npars {
                return None;
            }
            let mut fields = Vec::new();
            for (k, b) in sig.binders[npars..].iter().enumerate() {
                // a path constructor (an interval argument) or a constructor over a proof: not
                // a split this pass makes
                if super::sig::is_def(&b.ty, super::sig::INTERVAL)
                    || super::sig::is_def(&b.ty, super::sig::ISONE)
                {
                    return None;
                }
                let info = ArgInfo {
                    visibility: match b.slot {
                        super::sig::Slot::Explicit => Visibility::Visible,
                        _ => Visibility::Hidden,
                    },
                    relevant: true,
                    omega: true,
                };
                fields.push((info, b.name.clone(), Rc::new(db::subst(&b.ty, k, &params))));
            }
            // the target must be the type itself: a path constructor ends in a path type
            // ('squash : (x y : D) → x ≡ y'), which is no case of an eliminator this way
            match &*sig.result {
                Term::Def(d2, _) if d2 == d => {}
                _ => return None,
            }
            out.push((c, fields));
        }
        Some((ty, out))
    }

    /// Clause 'cl' with the variable at 'path' (which must hold Pattern::Var) instantiated to
    /// constructor 'c' over fresh fields: the telescope entry replaced by the fields', every
    /// later type, dot pattern and the body rewritten, the pattern replaced by 'c ȳ'.
    fn specialize(
        &self,
        cl: &Clause,
        path: &[usize],
        c: &QName,
        fields: &Fields,
        params_of: &Term,
    ) -> Option<Clause> {
        let Pattern::Var(v) = pat_at(&cl.pats, path)? else {
            return None;
        };
        let n = cl.tel.len();
        let t = n.checked_sub(1 + v)?;
        let r = fields.len();
        let Term::Def(_, pargs) = params_of else {
            return None;
        };
        // the constructor term over the new fields, in the context tel[..t] ++ fields
        let mut cargs: Vec<Arg<Rc<Term>>> = pargs
            .iter()
            .map(|a| Arg {
                info: ArgInfo {
                    visibility: Visibility::Hidden,
                    ..a.info
                },
                value: Rc::new(db::shift(&a.value, r as isize, 0)),
            })
            .collect();
        for (k, (info, _, _)) in fields.iter().enumerate() {
            cargs.push(Arg {
                info: *info,
                value: Rc::new(Term::Var(r - 1 - k, vec![])),
            });
        }
        let con = Rc::new(Term::Con(c.clone(), cargs));
        let mut tel: Vec<Binder> = cl.tel[..t].to_vec();
        for (_, name, ty) in fields {
            tel.push(Binder {
                name: name.clone(),
                ty: ty.clone(),
            });
        }
        for (u, b) in cl.tel.iter().enumerate().skip(t + 1) {
            tel.push(Binder {
                name: b.name.clone(),
                ty: Rc::new(replace(&b.ty, u - t - 1, r, &con)),
            });
        }
        let n2 = n + r - 1;
        // pattern variables count from the telescope's end: those bound before t move out by
        // r − 1, those after keep their index, t itself becomes the constructor pattern
        let sub = Pattern::Con(
            c.clone(),
            fields
                .iter()
                .enumerate()
                .map(|(k, (info, _, _))| Arg {
                    info: *info,
                    value: Pattern::Var(n2 - 1 - (t + k)),
                })
                .collect(),
        );
        let mut remap = |w: usize| -> Pattern {
            let Some(u) = (n - 1).checked_sub(w) else {
                return Pattern::Var(w);
            };
            if u == t {
                sub.clone()
            } else if u < t {
                Pattern::Var(w + r - 1)
            } else {
                Pattern::Var(w)
            }
        };
        let d_body = n - 1 - t;
        fn dots(p: &Pattern, d: usize, r: usize, con: &Rc<Term>) -> Pattern {
            match p {
                Pattern::Dot(t) => Pattern::Dot(Rc::new(replace(t, d, r, con))),
                Pattern::Con(c, ps) => Pattern::Con(
                    c.clone(),
                    ps.iter()
                        .map(|a| Arg {
                            info: a.info,
                            value: dots(&a.value, d, r, con),
                        })
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        let pats = cl
            .pats
            .iter()
            .map(|a| Arg {
                info: a.info,
                value: dots(&map_pat_vars(&a.value, &mut remap), d_body, r, &con),
            })
            .collect();
        let body = cl
            .body
            .as_ref()
            .map(|b| Rc::new(replace(b, d_body, r, &con)));
        Some(Clause { tel, pats, body })
    }

    /// The clauses of a function as the leaves of Agda's case tree over them (module doc), or
    /// None when the tree leaves them as they are, or they are beyond this pass. For clauses
    /// with projection patterns the columns before the projection are made uniform across all
    /// fields, then each field's clauses past it are treated as a definition of their own.
    pub fn exact_clauses(&self, clauses: &[Clause]) -> Option<Vec<Clause>> {
        let proj_at = |c: &Clause| {
            c.pats
                .iter()
                .position(|p| matches!(p.value, Pattern::Proj(_)))
        };
