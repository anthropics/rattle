

















                "definitions given as a λ with hidden arguments ('f = λ {{x}} y → …'): nothing to do. antt brings in a definition's hidden arguments by itself, so a plain 'λ x y. …' would bind the wrong ones; each is printed with its arguments up to the last hidden one moved to the left of '=' ('f {{x = x}} = λ y. …'), which is the same function. In parentheses, how many arguments moved: {}",
                "{f}: as Agda stores it"
                ("FunCopy.I.S2.semOf".to_string(), 3),
                ("FunCopy.I.S2.twice".to_string(), 3),
                ("FunCopy.User._.Sem.semOf".to_string(), 3),
                ("FunCopy.User._.Sem.twice".to_string(), 3),
                (p, hiding),
                (was.pats.len(), &*lams),
                .collect();
                .find(|q| &*q.text == last)
                .iter()
                .iter()
                .map(|(f, n)| format!("{} ({n})", f.text))
                .order
                .unwrap_or_else(|| panic!("{last} is not in the fixture's dump"));
                assert_eq!(a.info, sf[k].0.info, "{f}: the hiding of pattern {k}");
                assert_eq!(b.ty, sf[k].0.value, "{f}: the type of telescope entry {k}");
                body: Some(Rc::new(Term::Def(o.clone(), call))),
                info: dom.info,
                info: dom.info,
                info: x.info,
                info: x.info,
                name: if x == "_" { "x".into() } else { x.clone() },
                names(&self.bound)
                panic!("{last} is not a function")
                pats,
                tel,
                ty: dom.value.clone(),
                unreachable!()
                unreachable!()
                unreachable!()
                unreachable!()
                value: Pattern::Var(p + r - 1 - j),
                value: Pattern::Var(r - 1 - i),
                value: Rc::new(db::shift(&x.value, r as isize, 0)),
                value: Rc::new(Term::Var(r - 1 - i, Vec::new())),
                Visibility::Hidden => 'h',
                Visibility::Instance => 'i',
                Visibility::Visible => 'v',
            !bound_after(f, true, |_| {}),
            "a clause that dropped.rs refused"
            "definitions that Agda defines as another definition applied to only some of its arguments (mostly module-application copies): each clause now also takes the remaining arguments and passes them on, because the converter writes one of them hidden in one of the two signatures and explicit in the other, which antt can refuse. Types and calls are unchanged; nothing to do. In parentheses, the number of arguments added: {names}"
            "patterns that are not the type's first binders in order"
            "{f}: changed, and not reported"
            && let Some((clause, n)) = lambdas_bound(e, c, &lib.entries, force_explicit)
            ("HiddenLambda.M.allLoose", 2, "hhv", 0),
            ("HiddenLambda.M.applied", 2, "hvhvv", 3),
            ("HiddenLambda.M.between", 2, "hvhv", 3),
            ("HiddenLambda.M.first", 2, "hhvvv", 2),
            ("HiddenLambda.M.inst", 2, "ihv", 2),
            ("HiddenLambda.M.late", 2, "vhvv", 2),
            ("HiddenLambda.M.loose", 2, "hhv", 2),
            ("HiddenLambda.M.noName", 2, "hhv", 2),
            ("HiddenLambda.M.passes", 2, "hvv", 1),
            ("HiddenLambda.M.shadow", 2, "hv", 0),
            ("HiddenLambda.M.shadowMoved", 2, "hhv", 2),
            ("HiddenLambda.M.shared", 2, "hvv", 1),
            ("HiddenLambda.M.short", 2, "", 0),
            ("HiddenLambda.M.shortOf", 2, "h", 1),
            ("HiddenLambda.M.trailing", 2, "hvhv", 1),
            ("HiddenLambda.M.whole", 2, "h", 1),
            ("HiddenLambda.top", 0, "hhvv", 2),
            (0..r).all(|i| slots_f.binders[p + i].slot == slots_o.binders[a + i].slot)
            ));
            );
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .enumerate()
            .expanded
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(f, n)| (f.text.to_string(), *n))
            .map(|(j, x)| Arg {
            .map(|a| a.info.visibility != crate::syntax::Visibility::Visible)
            .map(|d| (d.0, d.3))
            .map(|x| Arg {
            .pats
            .rposition(|i| (slots.binders.get(p + i)).is_some_and(|b| b.slot != Slot::Explicit))?;
            .unwrap_or_else(|| panic!("{f} is not in the fixture's dump"));
            // (Agda stores 'λ {h} → late q {h}' as 'late q')
            // every λ moves
            // u is written explicit and moves with the h after it
            // u, written explicit, comes after the last that is kept hidden, and stays a λ
            // written explicit, all: for want of anything that determines them; for its name
            [
            ]
            _ => None,
            assert!(got.binds_leading_binders(), "{f}: the patterns");
            assert!(stays, "{principal:?}");
            assert_eq!(
            assert_eq!(got.body.as_ref(), Some(&unders[n]), "{f}: the body");
            assert_eq!(got.pats.len(), p + n, "{f}: how many patterns");
            bound || format!("{:?}", lib.entries[&q].defn) == before,
            bound.push((f.clone(), clause, n));
            call.push(Arg {
            Clause {
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            cs[0].body = Some(Rc::new(Term::Lam(v, x, second)));
            cs[0].clone()
            cs[0].pats.swap(0, 1);
            Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
            e.defn = Defn::Function(vec![clause]);
            e.defn = Defn::Function(vec![clause]);
            expanded,
            f.clone(),
            for (k, (a, b)) in got.pats.iter().zip(&got.tel).enumerate() {
            HashSet::from([q.clone()])
            HashSet::new()
            hiding.push(match v {
            info: dom.info,
            info: x.info,
            let (_, _, got) = entry_of(&lib, f);
            let (_, e, was) = entry_of(&stored, f);
            let (lams, unders) = lambdas(was);
            let Defn::Function(cs) = &lib.entries[q].defn else {
            let Defn::Function(cs) = &mut e.defn else {
            let Defn::Function(cs) = &mut e.defn else {
            let names: Vec<String> = of
            let q = lib
            let second = Rc::new(Term::Lam(Visibility::Visible, y.clone(), inner.clone()));
            let sf = spine(&e.ty);
            let Some(Term::Lam(v, x, under)) = cs[0].body.as_deref().cloned() else {
            let stays = !bound_after(f, false, |e| e.principal = principal);
            let Term::Lam(_, y, inner) = &*under else {
            name: (*x).clone(),
            names.join(", ")
            out.push(format!(
            panic!("the written-out clause's body is not a call of a definition")
            panic!("{f} is not a function")
            pats.push(Arg {
            r,
            report.bound.iter().map(|(f, n)| (&*f.text, *n)).collect();
            report.bound.push((f, n));
            report.expanded.push((f, r));
            return out;
            slots_f.binders[p].slot != Slot::Implicit
            stays,
            tel.push(Binder {
            ty: dom.value.clone(),
            unders.push(inner.clone());
            value: Pattern::Var(n - 1 - i),
            value: Pattern::Var(p + n - 1 - j),
            }
            })
            })
            });
            });
            });
            });
            },
            };
            };
            };
            };
            };
        (hiding, unders)
        (q, &lib.entries[q], &cs[0])
        ));
        ));
        );
        );
        );
        );
        + (0..lams.len())
        .collect();
        .collect();
        .entries
        .filter_map(|e| match &e.defn {
        .flatten()
        .map(|(j, x)| Arg {
        .values()
        // (a moved variable whose type mentions the one before it: Box h)
        // (the definition; its patterns and its λs as Agda stores it; how many λs are to move)
        // a projection
        // a record's field is declared with every binder of its own type explicit (antt has no
        // Agda has not said that it is no projection: an older dump; a name that Agda would not elaborate;
        // applied to them with its own decorations
        // binder it leaves out is hidden in f's signature, which antt would introduce itself
        // hidden binder nested in a field's type): the clause is written out where the FIRST
        // instance 'I' (hidden okS against 'User''s explicit okS'); the copies in 'Defs', whose
        // left as Agda has it
        // signatures agree with the originals', and 'User.S2', which agrees with 'User.Sem', stay
        // the clause's own patterns, renumbered past the r new variables, then one for each new one
        // the copies in 'User' (explicit okS' against the original's hidden okS) and those of the
        // the left-out arguments: one more telescope entry and pattern each, and the original
        // the second λ visible, where the type's binder is hidden
        // written out: N okS M okS' M' x; the original takes okS' as its hidden second argument
        ];
        assert!(
        assert!(
        assert!(
        assert!(between.tel[3].ty.mentions(0), "{:?}", between.tel[3].ty);
        assert!(bound_after(f, false, |_| {}), "the twin");
        assert!(stays, "a λ that is not hidden as the type's binder is");
        assert_eq!(
        assert_eq!(&*o.text, "FunCopy.Defs._.Sem.twice");
        assert_eq!(apply(&mut lib, true, &HashSet::new()).bound, []);
        assert_eq!(bound, moved, "what the report says was bound");
        assert_eq!(c.pats.len(), 6);
        assert_eq!(clause_of("FunCopy.Defs._.Sem.twice").pats.len(), 1);
        assert_eq!(hidden, [false, true, false, false]);
        assert_eq!(report.expanded, [], "no call is written out");
        binders.push((dom.clone(), x.clone()));
        bound
        bound.sort();
        change(lib.entries.get_mut(&q).unwrap());
        changed.push((
        debug_assert_eq!(slots_f.binders.len(), sf.len());
        debug_assert_eq!(slots_o.binders.len(), so.len());
        expanded.sort();
        for (dom, x) in &sf[p..] {
        for (f, p, hiding, n) in due {
        for (i, (dom, _)) in sf[p..].iter().enumerate() {
        for (i, (dom, _)) in so[a..].iter().enumerate() {
        for principal in [Principal::NotSaid, Principal::Unknown, Principal::At(2)] {
        if !c.binds_leading_binders() {
        if !refused.contains(f)
        if !self.bound.is_empty() {
        if agree {
        if let Some(e) = lib.entries.get_mut(&f) {
        if let Some(e) = lib.entries.get_mut(&f) {
        if self.expanded.is_empty() {
        if sf.len() <= p || so.len() < a || sf.len() - p != so.len() - a {
        lams.push((*v, x));
        let (_, _, between) = entry_of(&lib, "HiddenLambda.M.between");
        let [c] = cs.as_slice() else { continue };
        let a = args.len();
        let agree = if fields.contains(o) {
        let before = format!("{:?}", lib.entries[&q].defn);
        let bound = report.bound.iter().any(|(g, _)| *g == q);
        let c = clause_of("FunCopy.User._.Sem.twice");
        let clause_of = |last: &str| -> Clause {
        let Defn::Function(cs) = &e.defn else {
        let Defn::Function(cs) = &lib.entries[q].defn else {
        let due = [
        let e = &lib.entries[f];
        let f = "HiddenLambda.M.first";
        let hidden: Vec<bool> = args
        let mut bound: Vec<(&str, usize)> =
        let mut call: Vec<Arg<Rc<Term>>> = args
        let mut expanded: Vec<(String, usize)> = report
        let mut hiding = String::new();
        let mut lib = Library::parse(FUN_COPY).unwrap();
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        let mut moved: Vec<(&str, usize)> = (due.iter().filter(|d| d.3 > 0))
        let mut out = Vec::new();
        let mut pats: Vec<Arg<Pattern>> = c
        let mut tel = c.tel.clone();
        let mut unders = vec![c.body.clone().unwrap()];
        let names = names(&self.expanded);
        let names = |of: &[(QName, usize)]| -> String {
        let p = c.pats.len();
        let q = (lib.order.iter().find(|q| &*q.text == f))
        let q = entry_of(&lib, f).0.clone();
        let r = sf.len() - p;
        let refused = if refused {
        let report = apply(&mut lib, false, &HashSet::new());
        let report = apply(&mut lib, false, &HashSet::new());
        let report = apply(&mut lib, false, &refused);
        let sf = spine(&e.ty);
        let slots_f = sig::compute(&e.ty, &lib.entries, force_explicit);
        let slots_o = sig::compute(&oe.ty, &lib.entries, force_explicit);
        let so = spine(&oe.ty);
        let Some(body) = &c.body else { continue };
        let Some(oe) = lib.entries.get(o) else {
        let Some(Term::Def(o, args)) = c.body.as_deref() else {
        let stays = !bound_after(f, false, |e| {
        let stays = !bound_after(f, false, |e| {
        let stored = Library::parse(HIDDEN_LAMBDA).unwrap();
        let Term::Def(o, args) = &**body else {
        moved.sort();
        out
        out.push(format!(
        pats.push(Arg {
        return None;
        return None;
        t = cod;
        tel.push(Binder {
        unders.push(inner);
        while let Term::Lam(v, _, inner) = &*unders.last().unwrap().clone() {
        {
        || !c.binds_leading_binders()
        || e.principal != Principal::None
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
        } else {
        } else {
        })
        })
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    // Under the n λs, variable 0 is the last λ's and variable n-1 the first's, as if the λs' variables
    // were n more telescope entries. So the body under them needs no renumbering.
    /// bodies under 0, 1, … of them.
    /// each function whose body's leading λs were bound on the left, with how many
    /// each function whose clause was written out, with how many more arguments the clause binds
    /// fixtures/copies: FunCopy, whose module 'User' has a parameter okS of its own beside the
    /// fixtures/slips: HiddenLambda, definitions without a signature given as λs with hidden binders.
    /// hidden okS of the module it opens.
    /// The body's leading λs, 'h' for a hidden one, 'i' for an instance, 'v' for a visible one, and the
    /// The definition 'f' of HiddenLambda after 'change' and the pass: was it bound?
    Arg, Binder, Clause, Defn, Entry, Pattern, Principal, QName, Term, Visibility, db,
    binders
    c: &Clause,
    const FUN_COPY: &str = include_str!("../fixtures/copies/dumps/FunCopy.dump");
    const HIDDEN_LAMBDA: &str = include_str!("../fixtures/slips/dumps/HiddenLambda.dump");
    e: &Entry,
    entries: &HashMap<QName, Entry>,
    fn a_copy_is_written_out_only_where_its_signature_and_the_original_s_differ() {
    fn a_definition_given_as_a_lambda_binds_its_arguments_down_to_the_last_hidden_one() {
    fn a_lambda_stays_where_it_may_not_be_the_type_s_next_binder() {
    fn bound_after(f: &str, refused: bool, change: impl Fn(&mut Entry)) -> bool {
    fn entry_of<'a>(lib: &'a Library, f: &str) -> (&'a QName, &'a Entry, &'a Clause) {
    fn lambdas(c: &Clause) -> (String, Vec<Rc<Term>>) {
    fn with_every_hidden_argument_written_explicit_no_lambda_moves() {
    for (f, clause, n) in bound {
    for (f, clause, r) in changed {
    for (i, ((_, x), (dom, _))) in lams.iter().zip(rest).enumerate() {
    for f in &lib.order {
    force_explicit: bool,
    if !(lams.iter().zip(rest)).all(|((v, _), (dom, _))| *v == dom.info.visibility) {
    if lams.iter().all(|(v, _)| *v == Visibility::Visible)
    let body = Some(unders[n].clone());
    let fields: HashSet<&QName> = lib
    let mut binders = Vec::new();
    let mut bound: Vec<(QName, Clause, usize)> = Vec::new();
    let mut changed: Vec<(QName, Clause, usize)> = Vec::new();
    let mut lams = Vec::new();
    let mut pats: Vec<Arg<Pattern>> = (c.pats.iter().enumerate())
    let mut report = Report::default();
    let mut t = ty;
    let mut tel = c.tel.clone();
    let mut unders = vec![c.body.as_ref()?];
    let n = 1
    let p = c.pats.len();
    let rest = sf.get(p..p + n)?;
    let sf = spine(&e.ty);
    let slots = sig::compute(&e.ty, entries, force_explicit);
    pub bound: Vec<(QName, usize)>,
    pub expanded: Vec<(QName, usize)>,
    pub fn lines(&self) -> Vec<String> {
    report
    Some((Clause { tel, pats, body }, n))
    use super::*;
    while let Term::Lam(v, x, inner) = &***unders.last()? {
    while let Term::Pi(dom, x, cod) = t {
    {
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
#[cfg(test)]
#[derive(Debug, Default)]
) -> Option<(Clause, usize)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! 'twice N okS M okS' M' x = Defs.twice N {okS = okS'} M' x'. A clause whose two sides leave out
//! a hidden argument explicit when another argument of that signature has its name, so the copy
//! A second case: a definition WITHOUT a type signature, given as a λ with hidden binders, which Agda
//! Agda makes such clauses when a module application ('open import M a', 'module X = M a') copies
//! and passes each as the ORIGINAL declares it, which is the same function:
//! argument is one that differs.
//! brings in a signature's hidden binders by itself, so in 'λ h k x y. e' the names h and k would bind
//! can get '(okS' : …)' where the original keeps '{okS}'. The pass binds every left-out argument
//! different NUMBERS of arguments (the module's argument is itself a function type) stays as it is.
//! does not write explicit: 'rule p q {h = h} {k = k} = λ x y. e'.
//! M's functions, postulates and type families: 'twice N okS M = Defs.twice N'. emit/sig.rs writes
//! signatures and explicit in the other. antt refuses such a clause when the FIRST left-out
//! stores as written: 'rule p q = λ {h} {k} x y → e' (p, q the enclosing module's parameters). antt
//! than it takes, where the converter writes one of the left-out arguments hidden in one of the two
//! Writes out a one-clause definition whose body is another definition applied to fewer arguments
//! x and y. The pass binds the λs on the left, down to the last one that the converter's signature
///   one and alike in hiding, the binders that follow them;
///   parameters out (dropped.rs), so that its λ is not the type's next binder.
/// 'f p̄ = λ x̄ → e' as 'f p̄ x₁ … xₙ = λ xₙ₊₁ … → e', and n, where xₙ is the last of the leading λs that f's
/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
/// 'refused' are the functions whose clause dropped.rs refused, which are printed as holes.
/// - no leading λ is hidden (or an instance), or all are written explicit (a plain λ is then right);
/// - p̄ are not the type's leading binders (Clause::binds_leading_binders), or the n λs are not, one for
/// - the dump does not say that Agda takes f for no projection: the clause of one may leave
/// signature does not write explicit. None, and the clause stays as Agda has it, where:
/// What the pass did, for emit-summary.txt.
fn lambdas_bound(
fn spine(ty: &Term) -> Vec<(Arg<Rc<Term>>, String)> {
impl Report {
mod tests {
pub fn apply(lib: &mut Library, force_explicit: bool, refused: &HashSet<QName>) -> Report {
pub struct Report {
use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
}
}
}
}
}
}
};
