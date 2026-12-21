// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arguments Agda drops from calls, read off the types the dump has.
//!
//! Agda may treat a function as projection-like when one of its arguments, the principal one,
//! has a data, record or postulated type applied to exactly the arguments before it and no
//! clause uses those (there are further conditions). It then drops those arguments from every
//! call of the function ('unknown' in the dump) and rebuilds them, when it needs them, from the
//! type of the principal argument. This pass writes them back where the dump still has that
//! type. A record's fields are left alone: they are printed as projections, without their
//! parameters.
//!
//! It runs BEFORE the copies pass, because inside a module with parameters a record opened from
//! another module is a copy that takes all of the module's parameters, and the copy's type is
//! the only place where a parameter that the original does not take is still written; and AGAIN
//! after it, because a value declared through another application of the module has another
//! copy of the record in its type, and only after the copies pass do that type and the
//! function's type name the same record.
//!
//! It gives them back where the principal argument is a bare variable with a binder type, a
//! closed definition, or a constructor term whose declared type shows the dropped arguments as
//! closed terms (for example the copy of a constructor that a module application makes: 'snd
//! (one zero)' of an applied module). Anything else stays '_' for antt to determine or refuse; so
//! does a call of a function on another module's copy of the record (Agda's term then has the
//! parameter nowhere). An argument it does give back is printed like any other: where its own translation
//! has no antt spelling, a '?' stands where '_' stood.

use crate::emit::Library;
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, QName, Sort, Term, db};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Args = Vec<Arg<Rc<Term>>>;

/// The type of each variable in scope, innermost last, as its binder has it (standing under
/// the binders before it); None where the dump has none (a λ's variable).
type Context = Vec<Option<Rc<Term>>>;

/// What a run did, over calls of functions that are not record fields.
pub struct Report {
    /// calls whose leading unknown arguments were written back
    pub written: usize,
    /// calls that still begin with an unknown argument
    pub left: usize,
}

/// Rewrites every entry's type and clauses in place.
pub fn recover(lib: &mut Library) -> Report {
    let pass = Pass {
        declared: lib
            .order
            .iter()
            .map(|q| (q.clone(), lib.entries[q].ty.clone()))
            .collect(),
        formers: lib
            .order
            .iter()
            .filter(|q| {
                matches!(
                    lib.entries[*q].defn,
                    Defn::Data { .. } | Defn::Record { .. } | Defn::Axiom
                )
            })
            .cloned()
            .collect(),
        functions: {
            // (a record's fields are functions in the dump; they are printed as projections,
            // without their parameters, and the pass leaves them alone)
            let fields: HashSet<&QName> = lib
                .order
                .iter()
                .filter_map(|q| match &lib.entries[q].defn {
                    Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
                    _ => None,
                })
                .flatten()
                .collect();
            lib.order
                .iter()
                .filter(|q| {
                    matches!(lib.entries[*q].defn, Defn::Function(_)) && !fields.contains(q)
                })
                .cloned()
                .collect()
        },
        written: Cell::new(0),
        left: Cell::new(0),
    };
    for q in lib.order.clone() {
        let e = lib
            .entries
            .get_mut(&q)
            .expect("every name of the order has its entry");
        e.ty = Rc::new(pass.term(&e.ty, &mut Vec::new()));
        if let Defn::Function(cs) = &mut e.defn {
            *cs = cs.iter().map(|c| pass.clause(c, &mut Vec::new())).collect();
        }
    }
    Report {
        written: pass.written.get(),
        left: pass.left.get(),
    }
}

/// The type former R of binder k of 'ty', if that binder's type is 'R x̄ …' with x̄ exactly the k
/// binders before it, in order.
pub(crate) fn principal_former(ty: &Term, k: usize) -> Option<&QName> {
    let mut t = ty;
    for _ in 0..k {
        let Term::Pi(_, _, cod) = t else { return None };
        t = cod;
    }
    let Term::Pi(dom, _, _) = t else { return None };
    let Term::Def(r, over) = &*dom.value else {
        return None;
    };
    (over.len() >= k
        && (0..k).all(
            |j| matches!(&*over[j].value, Term::Var(v, vs) if vs.is_empty() && *v == k - 1 - j),
        ))
    .then_some(r)
}

struct Pass {
    declared: HashMap<QName, Rc<Term>>,
    /// data types, record types and postulates: what Agda takes for a principal argument's
    /// type former (a module-application copy of one is such an entry too)
    formers: HashSet<QName>,
    /// the functions that are not record fields
    functions: HashSet<QName>,
    written: Cell<usize>,
    left: Cell<usize>,
}

impl Pass {
    /// The call's arguments with its dropped ones written out, where the types give them. The
    /// number k of leading unknowns is Agda's own count of what it dropped; binder k of f must
    /// then be the principal one.
    fn recovered(&self, f: &QName, args: &Args, cx: &Context) -> Option<Args> {
        let k = args
            .iter()
            .take_while(|a| matches!(&*a.value, Term::Unknown))
            .count();
        if k == 0 || args.len() <= k || !self.functions.contains(f) {
            return None;
        }
        let r = principal_former(self.declared.get(f)?, k)?;
        if !self.formers.contains(r) {
            return None;
        }
        let ty = match &*args[k].value {
            Term::Var(x, xs) if xs.is_empty() => {
                let at = cx.len().checked_sub(1 + x)?;
                db::shift(cx[at].as_ref()?, (*x + 1) as isize, 0)
            }
            Term::Def(d, ds) if ds.is_empty() => (**self.declared.get(d)?).clone(),
            // A constructor term: the type its declared type ends in, where ALL the dropped
            // arguments stand there as closed terms (they mention none of the constructor's own
            // arguments, so whatever the term applies the constructor to, that is its type). That
            // is so for a module application's COPY of a constructor ('one : ℕ → T (suc (suc
            // zero))', the module's argument written in): 'snd (one zero)' of an applied module
            // is 'PV.snd _ (one zero)' in Agda's term, and the '_' is that argument; and for any
            // constructor whose type has closed leading arguments ('ez : Even zero'). The
            // original's constructor of a parameterized type has the parameter as a binder of its
            // own, and its term shows that argument only as 'unknown': nothing to read there.
            Term::Con(c, _) => {
                let mut t: &Term = self.declared.get(c)?;
                let mut own = 0;
                while let Term::Pi(_, _, cod) = t {
                    t = cod;
                    own += 1;
                }
                let Term::Def(head, given) = t else {
                    return None;
                };
                if given.len() < k
                    || given[..k]
                        .iter()
                        .any(|a| (0..own).any(|j| a.value.mentions(j)))
                {
                    return None;
                }
                Term::Def(
                    head.clone(),
                    given
                        .iter()
                        .take(k)
                        // (closed, so the shift out of the constructor's binders changes nothing)
                        .map(|a| Arg {
                            info: a.info,
                            value: Rc::new(db::shift(&a.value, -(own as isize), 0)),
                        })
                        .collect(),
                )
            }
            _ => return None,
        };
        let Term::Def(head, given) = ty else {
            return None;
        };
        if head != *r || given.len() < k {
            return None;
        }
        let mut out: Args = (0..k)
            .map(|j| Arg {
                info: args[j].info,
                value: given[j].value.clone(),
            })
            .collect();
        out.extend(args[k..].iter().cloned());
        Some(out)
    }

    fn args(&self, xs: &Args, cx: &mut Context) -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(self.term(&a.value, cx)),
            })
            .collect()
    }

    fn term(&self, t: &Term, cx: &mut Context) -> Term {
        match t {
            Term::Def(f, xs) => {
                let xs = self.args(xs, cx);
                let xs = match self.recovered(f, &xs, cx) {
                    Some(written) => {
                        self.written.set(self.written.get() + 1);
                        written
                    }
                    None => {
                        if self.functions.contains(f)
                            && xs
                                .first()
                                .is_some_and(|a| matches!(&*a.value, Term::Unknown))
                        {
                            self.left.set(self.left.get() + 1);
                        }
                        xs
                    }
                };
                Term::Def(f.clone(), xs)
            }
            Term::Var(x, xs) => Term::Var(*x, self.args(xs, cx)),
            Term::Con(c, xs) => Term::Con(c.clone(), self.args(xs, cx)),
            Term::Meta(m, xs) => Term::Meta(m.clone(), self.args(xs, cx)),
            Term::Lam(v, x, b) => {
                cx.push(None);
                let b = self.term(b, cx);
                cx.pop();
                Term::Lam(*v, x.clone(), Rc::new(b))
            }
            Term::Pi(a, x, b) => {
                let dom = Rc::new(self.term(&a.value, cx));
                cx.push(Some(dom.clone()));
                let b = self.term(b, cx);
                cx.pop();
                Term::Pi(
                    Arg {
                        info: a.info,
                        value: dom,
                    },
                    x.clone(),
                    Rc::new(b),
                )
            }
            Term::PatLam(clauses, xs) => {
                let clauses = clauses.iter().map(|c| self.clause(c, cx)).collect();
                Term::PatLam(clauses, self.args(xs, cx))
            }
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(self.term(l, cx)))),
