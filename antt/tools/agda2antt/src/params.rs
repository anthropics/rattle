























                                .first()
                                .is_some_and(|a| matches!(&*a.value, Term::Unknown))
                            && xs
                            info: a.info,
                            info: a.info,
                            self.left.set(self.left.get() + 1);
                            value: pattern(pass, &a.value, cx),
                            value: Rc::new(db::shift(&a.value, -(own as isize), 0)),
                        .any(|a| (0..own).any(|j| a.value.mentions(j)))
                        .collect(),
                        .collect(),
                        .iter()
                        .iter()
                        .map(|a| Arg {
                        .map(|a| Arg {
                        .take(k)
                        // (closed, so the shift out of the constructor's binders changes nothing)
                        if self.functions.contains(f)
                        info: a.info,
                        self.written.set(self.written.get() + 1);
                        value: dom,
                        written
                        xs
                        {
                        }
                        })
                        })
                    _ => None,
                    Arg {
                    Defn::Data { .. } | Defn::Record { .. } | Defn::Axiom
                    Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
                    given
                    head.clone(),
                    k.clone(),
                    lib.entries[*q].defn,
                    matches!(lib.entries[*q].defn, Defn::Function(_)) && !fields.contains(q)
                    n("A₀", 1),
                    name: b.name.clone(),
                    None => {
                    own += 1;
                    p.clone()
                    ps.iter()
                    Rc::new(b),
                    return None;
                    return None;
                    Some(written) => {
                    t = cod;
                    Term::Def(q("R", 7), vec![arg(n("A₀", 1)), var(1)]),
                    Term::Def(q("R", 7), vec![var(0), var(1)]),
                    Term::Def(q("R", 7), vec![var(1), var(0)]),
                    Term::Def(q("R", 7), vec![var(1), var(0)]),
                    Term::Def(q("R", 7), vec![var(2), var(1)]),
                    Term::Var(1, Vec::new()),
                    Term::Var(2, Vec::new()),
                    Term::Var(2, Vec::new()),
                    Term::Var(2, Vec::new()),
                    ty,
                    x.clone(),
                    || given[..k]
                    }
                    }
                    },
                &q("f", 9),
                &vec![unknown(), unknown(), arg(Term::Con(c, cargs))],
                &Vec::new(),
                )
                )
                )
                ),
                ),
                ),
                ),
                ),
                ),
                .cloned()
                .collect()
                .collect();
                .filter(|q| {
                .filter_map(|q| match &lib.entries[q].defn {
                .flatten()
                .is_none()
                .is_none()
                .is_none()
                .is_none()
                .iter()
                .iter()
                .order
                .recovered(&q("f", 9), &vec![unknown(), unknown(), var(1)], &cx)
                Binder {
                cx.pop();
                cx.pop();
                cx.push(None);
                cx.push(Some(dom.clone()));
                cx.push(Some(ty.clone()));
                db::shift(cx[at].as_ref()?, (*x + 1) as isize, 0)
                if given.len() < k
                info: a.info,
                info: a.info,
                info: args[j].info,
                info: VISIBLE,
                let at = cx.len().checked_sub(1 + x)?;
                let b = self.term(b, cx);
                let b = self.term(b, cx);
                let clauses = clauses.iter().map(|c| self.clause(c, cx)).collect();
                let dom = Rc::new(self.term(&a.value, cx));
                let mut own = 0;
                let mut t: &Term = self.declared.get(c)?;
                let Term::Def(head, given) = t else {
                let ty = Rc::new(self.term(&b.ty, cx));
                let xs = match self.recovered(f, &xs, cx) {
                let xs = self.args(xs, cx);
                matches!(
                Pattern::Con(k, ps) => Pattern::Con(
                Pattern::Dot(t) => Pattern::Dot(Rc::new(pass.term(t, cx))),
                Pattern::Var(_) | Pattern::Absurd(_) | Pattern::Lit(_) | Pattern::Proj(_) => {
                pi(
                pi(
                pi(
                pi(
                pi(
                set(),
                set(),
                set(),
                set(),
                set(),
                Term::Def(
                Term::Def(f.clone(), xs)
                Term::Lam(*v, x.clone(), Rc::new(b))
                Term::PatLam(clauses, self.args(xs, cx))
                Term::Pi(
                value: given[j].value.clone(),
                value: pattern(self, &a.value, cx),
                value: Rc::new(dom),
                value: Rc::new(self.term(&a.value, cx)),
                while let Term::Pi(_, _, cod) = t {
                {
                }
                }
                }
                }
                })
                })
                };
                };
            "x".into(),
            )
            )),
            ),
            ),
            ),
            ),
            *cs = cs.iter().map(|c| pass.clause(c, &mut Vec::new())).collect();
            .cloned()
            .collect()
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .count();
            .entries
            .expect("every name of the order has its entry");
            .filter(|q| {
            .get_mut(&q)
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|b| {
            .map(|j| Arg {
            .map(|q| (q.clone(), lib.entries[q].ty.clone()))
            .order
            .order
            .pats
            .recovered(&q("f", 9), &vec![unknown(), unknown(), var(1)], &cx)
            .take_while(|a| matches!(&*a.value, Term::Unknown))
            .tel
            .unwrap();
            // (a record's fields are functions in the dump; they are printed as projections,
            // A constructor term: the type its declared type ends in, where ALL the dropped
            // arguments stand there as closed terms (they mention none of the constructor's own
            // arguments, so whatever the term applies the constructor to, that is its type). That
            // constructor whose type has closed leading arguments ('ez : Even zero'). The
            // is 'PV.snd _ (one zero)' in Agda's term, and the '_' is that argument; and for any
            // is so for a module application's COPY of a constructor ('one : ℕ → T (suc (suc
            // original's constructor of a parameterized type has the parameter as a binder of its
            // own, and its term shows that argument only as 'unknown': nothing to read there.
            // without their parameters, and the pass leaves them alone)
            // zero))', the module's argument written in): 'snd (one zero)' of an applied module
            _ => return None,
            Arg {
            declared: HashMap::from([(q("f", 9), Rc::new(f_ty))]),
            formers: known.iter().cloned().collect(),
            functions: HashSet::from([q("f", 9)]),
            idx,
            info: VISIBLE,
            info: VISIBLE,
            info: VISIBLE,
            left: Cell::new(0),
            let fields: HashSet<&QName> = lib
            lib.order
            match p {
            module_hash: 1,
            n("A₀", 1),
            n("A₀", 1),
            None,
            pass.recovered(
            pass.recovered(&q("f", 9), &vec![unknown(), unknown(), var(0)], &cx)
            pass.recovered(&q("f", 9), &vec![unknown(), unknown()], &cx)
            pass.recovered(&q("f", 9), &vec![unknown(), var(2), var(1)], &cx)
            pass_over(&[])
            pi(
            pi(
            pi(
            pi(
            q("mk″", 10),
            Rc::new(cod),
            Rc::new(pi(
            return None;
            return None;
            return None;
            return None;
            set(),
            set(),
            set(),
            set(),
            Some(Rc::new(set())),
            Some(Rc::new(set())),
            Some(Rc::new(set())),
            Some(Rc::new(set())),
            Some(Rc::new(Term::Def(q("R", 7), vec![var(0), var(1)]))),
            Some(Rc::new(Term::Def(q("R", 7), vec![var(1), var(0)]))),
            Term::Con(c, _) => {
            Term::Con(c, xs) => Term::Con(c.clone(), self.args(xs, cx)),
            Term::Def(d, ds) if ds.is_empty() => (**self.declared.get(d)?).clone(),
            Term::Def(f, xs) => {
            Term::Def(q("R", 7), vec![arg(n("A₀", 1)), arg(n("B₀", 2))]),
            Term::Def(q("S", 8), vec![arg(n("A₀", 1)), arg(n("B₀", 2))]),
            Term::Lam(v, x, b) => {
            Term::Meta(m, xs) => Term::Meta(m.clone(), self.args(xs, cx)),
            Term::PatLam(clauses, xs) => {
            Term::Pi(a, x, b) => {
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(self.term(l, cx)))),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(self.term(l, cx)))),
            Term::Var(x, xs) => Term::Var(*x, self.args(xs, cx)),
            Term::Var(x, xs) if xs.is_empty() => {
            text: s.into(),
            value: Rc::new(t),
            value: Rc::new(Term::Unknown),
            value: Rc::new(Term::Var(x, Vec::new())),
            written: Cell::new(0),
            |j| matches!(&*over[j].value, Term::Var(v, vs) if vs.is_empty() && *v == k - 1 - j),
            }
            }
            }
            }
            }
            }
            }
            })
            })
            })
            })
            })
            },
        && (0..k).all(
        )
        ))
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // 'f _ _ r' under all four: r is variable 1; its type, shifted by two, is R (Y) (X) with
        // (A : Set) (B : Set) (r : R A B) → A
        // (A : Set) (B : Set) (r : R B A) → …: not in order
        // a copy's constructor: mk' : (x : A₀) → R A₀ B₀, with A₀ and B₀ closed
        // ALL the dropped arguments must be closed: mk″ : (B : Set) (x : A₀) → R A₀ B has the
        // and with f a function, the same call is rewritten and counted once
        // argument after the unknowns is missing; R is not known to be a type former
        // binder 1 is no such binder, and binder 3 does not exist
        // context: X : Set, Y : Set, r : R Y X (stored under X and Y), then a λ's variable
        // f is not among the functions (recover leaves a record's fields out of them)
        // first closed and the second its own binder: nothing is written, not half
        // one whose type ends in another former
        // the original's: mk : (A : Set) (B : Set) (x : A) → R A B
        // untouched: the λ's variable has no type; only one of the two arguments is unknown; the
        // Y = variable 2 and X = variable 3
        ];
        ];
        Arg {
        Arg {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(call(q("mk", 4), vec![unknown(), unknown(), arg(n("a", 6))]).is_none());
        assert!(call(q("mkS", 5), vec![arg(n("a", 6))]).is_none());
        assert!(call(q("mk″", 10), vec![unknown(), arg(n("a", 6))]).is_none());
        assert!(matches!(&*got[2].value, Term::Con(c, _) if *c == q("mk'", 3)));
        assert_eq!((pass.written.get(), pass.left.get()), (0, 0));
        assert_eq!((pass.written.get(), pass.left.get()), (1, 0));
        assert_eq!(*got[0].value, n("A₀", 1));
        assert_eq!(*got[0].value, Term::Var(2, Vec::new()));
        assert_eq!(*got[1].value, n("B₀", 2));
        assert_eq!(*got[1].value, Term::Var(3, Vec::new()));
        assert_eq!(*got[2].value, Term::Var(1, Vec::new()));
        assert_eq!(out, call);
        assert_eq!(principal_former(&swapped, 2), None);
        assert_eq!(principal_former(&ty, 1), None);
        assert_eq!(principal_former(&ty, 2), Some(&q("R", 7)));
        assert_eq!(principal_former(&ty, 3), None);
        assert_ne!(pass.term(&call, &mut cx.clone()), call);
        Clause { tel, pats, body }
        cx.truncate(outer);
        declared: lib
        e.ty = Rc::new(pass.term(&e.ty, &mut Vec::new()));
        fn pattern(pass: &Pass, p: &Pattern, cx: &mut Context) -> Pattern {
        formers: lib
        functions: {
        if !self.formers.contains(r) {
        if head != *r || given.len() < k {
        if k == 0 || args.len() <= k || !self.functions.contains(f) {
        if let Defn::Function(cs) = &mut e.defn {
        left: Cell::new(0),
        left: pass.left.get(),
        let arg = |t: Term| Arg {
        let body = c.body.as_ref().map(|b| Rc::new(self.term(b, cx)));
        let call = Term::Def(q("f", 9), vec![unknown(), unknown(), var(0)]);
        let call = |c: QName, cargs: Vec<Arg<Rc<Term>>>| {
        let copied = pi(
        let cx: Context = vec![
        let cx: Context = vec![
        let e = lib
        let f_ty = pi(
        let got = call(q("mk'", 3), vec![arg(n("a", 6))]).unwrap();
        let got = pass
        let k = args
        let mut out: Args = (0..k)
        let mut pass = pass_over(&[q("R", 7)]);
        let mut pass = pass_over(&[q("R", 7)]);
        let n = |s: &str, i: u64| Term::Def(q(s, i), Vec::new());
        let original = pi(
        let other = pi(
        let out = pass.term(&call, &mut cx.clone());
        let outer = cx.len();
        let pass = pass_over(&[q("R", 7)]);
        let pass = pass_over(&[q("R", 7)]);
        let pats = c
        let r = principal_former(self.declared.get(f)?, k)?;
        let swapped = pi(
        let tel: Vec<Binder> = c
        let Term::Def(head, given) = ty else {
        let Term::Pi(_, _, cod) = t else { return None };
        let ty = match &*args[k].value {
        let ty = pi(
        match t {
        omega: true,
        out.extend(args[k..].iter().cloned());
        Pass {
        pass.declared.insert(
        pass.declared.insert(q("mk", 4), Rc::new(original));
        pass.declared.insert(q("mk'", 3), Rc::new(copied));
        pass.declared.insert(q("mkS", 5), Rc::new(other));
        pass.functions.clear();
        QName {
        relevant: true,
        return None;
        Some(out)
        t = cod;
        Term::Pi(
        Term::Sort(Sort::Set(Rc::new(Term::Unknown)))
        visibility: crate::syntax::Visibility::Visible,
        written: Cell::new(0),
        written: pass.written.get(),
        xs.iter()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        },
        };
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    (over.len() >= k
    .then_some(r)
    /// A clause, standing under 'cx': its telescope's entries come into scope one by one.
    /// calls that still begin with an unknown argument
    /// calls whose leading unknown arguments were written back
    /// data types, record types and postulates: what Agda takes for a principal argument's
    /// end of the constructor's declared type where they mention none of its own arguments (a
    /// f : (A : Set) (B : Set) (r : R A B) → A, with R a record; 'known' are the type formers.
    /// module application's copy of a constructor has the module's argument written there); the
    /// number k of leading unknowns is Agda's own count of what it dropped; binder k of f must
    /// original's constructor, whose type's parameter is a binder of its own, gives nothing.
    /// The call's arguments with its dropped ones written out, where the types give them. The
    /// the functions that are not record fields
    /// The principal argument is a constructor applied: the dropped arguments are read off the
    /// then be the principal one.
    /// type former (a module-application copy of one is such an entry too)
    const VISIBLE: crate::syntax::ArgInfo = crate::syntax::ArgInfo {
    declared: HashMap<QName, Rc<Term>>,
    fn a_call_of_a_name_that_is_no_function_is_neither_rewritten_nor_counted() {
    fn args(&self, xs: &Args, cx: &mut Context) -> Args {
    fn clause(&self, c: &Clause, cx: &mut Context) -> Clause {
    fn dropped_arguments_come_from_an_applied_constructor_s_declared_type() {
    fn dropped_arguments_come_from_the_variable_s_type_in_the_current_frame() {
    fn pass_over(known: &[QName]) -> Pass {
    fn pi(dom: Term, cod: Term) -> Term {
    fn q(s: &str, idx: u64) -> QName {
    fn recovered(&self, f: &QName, args: &Args, cx: &Context) -> Option<Args> {
    fn set() -> Term {
    fn term(&self, t: &Term, cx: &mut Context) -> Term {
    fn the_principal_binder_stands_over_exactly_the_binders_before_it() {
    fn unknown() -> Arg<Rc<Term>> {
    fn var(x: usize) -> Arg<Rc<Term>> {
    for _ in 0..k {
    for q in lib.order.clone() {
    formers: HashSet<QName>,
    functions: HashSet<QName>,
    left: Cell<usize>,
    let mut t = ty;
    let pass = Pass {
    let Term::Def(r, over) = &*dom.value else {
    let Term::Pi(dom, _, _) = t else { return None };
    pub left: usize,
    pub written: usize,
    Report {
    use super::*;
    written: Cell<usize>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (one zero)' of an applied module). Anything else stays '_' for antt to determine or refuse; so
//! after it, because a value declared through another application of the module has another
//! Agda may treat a function as projection-like when one of its arguments, the principal one,
//! another module is a copy that takes all of the module's parameters, and the copy's type is
//! call of the function ('unknown' in the dump) and rebuilds them, when it needs them, from the
//! clause uses those (there are further conditions). It then drops those arguments from every
//! closed definition, or a constructor term whose declared type shows the dropped arguments as
//! closed terms (for example the copy of a constructor that a module application makes: 'snd
//! copy of the record in its type, and only after the copies pass do that type and the
//! does a call of a function on another module's copy of the record (Agda's term then has the
//! function's type name the same record.
//! has a data, record or postulated type applied to exactly the arguments before it and no
//! has no antt spelling, a '?' stands where '_' stood.
//! It gives them back where the principal argument is a bare variable with a binder type, a
//! It runs BEFORE the copies pass, because inside a module with parameters a record opened from
//! parameter nowhere). An argument it does give back is printed like any other: where its own translation
//! parameters.
//! The arguments Agda drops from calls, read off the types the dump has.
//! the only place where a parameter that the original does not take is still written; and AGAIN
//! type of the principal argument. This pass writes them back where the dump still has that
//! type. A record's fields are left alone: they are printed as projections, without their
/// binders before it, in order.
/// Rewrites every entry's type and clauses in place.
/// the binders before it); None where the dump has none (a λ's variable).
/// The type former R of binder k of 'ty', if that binder's type is 'R x̄ …' with x̄ exactly the k
/// The type of each variable in scope, innermost last, as its binder has it (standing under
/// What a run did, over calls of functions that are not record fields.
impl Pass {
mod tests {
pub fn recover(lib: &mut Library) -> Report {
pub struct Report {
pub(crate) fn principal_former(ty: &Term, k: usize) -> Option<&QName> {
struct Pass {
type Args = Vec<Arg<Rc<Term>>>;
type Context = Vec<Option<Rc<Term>>>;
use crate::emit::Library;
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, QName, Sort, Term, db};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
}
}
}
}
}
}
