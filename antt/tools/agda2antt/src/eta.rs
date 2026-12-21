// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out a one-clause definition whose body is another definition applied to fewer arguments
//! than it takes, where the converter writes one of the left-out arguments hidden in one of the two
//! signatures and explicit in the other. antt refuses such a clause when the FIRST left-out
//! argument is one that differs.
//!
//! Agda makes such clauses when a module application ('open import M a', 'module X = M a') copies
//! M's functions, postulates and type families: 'twice N okS M = Defs.twice N'. emit/sig.rs writes
//! a hidden argument explicit when another argument of that signature has its name, so the copy
//! can get '(okS' : …)' where the original keeps '{okS}'. The pass binds every left-out argument
//! and passes each as the ORIGINAL declares it, which is the same function:
//! 'twice N okS M okS' M' x = Defs.twice N {okS = okS'} M' x'. A clause whose two sides leave out
//! different NUMBERS of arguments (the module's argument is itself a function type) stays as it is.
//!
//! A second case: a definition WITHOUT a type signature, given as a λ with hidden binders, which Agda
//! stores as written: 'rule p q = λ {h} {k} x y → e' (p, q the enclosing module's parameters). antt
//! brings in a signature's hidden binders by itself, so in 'λ h k x y. e' the names h and k would bind
//! x and y. The pass binds the λs on the left, down to the last one that the converter's signature
//! does not write explicit: 'rule p q {h = h} {k = k} = λ x y. e'.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{
    Arg, Binder, Clause, Defn, Entry, Pattern, Principal, QName, Term, Visibility, db,
};

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// each function whose clause was written out, with how many more arguments the clause binds
    pub expanded: Vec<(QName, usize)>,
    /// each function whose body's leading λs were bound on the left, with how many
    pub bound: Vec<(QName, usize)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let names = |of: &[(QName, usize)]| -> String {
            let names: Vec<String> = of
                .iter()
                .map(|(f, n)| format!("{} ({n})", f.text))
                .collect();
            names.join(", ")
        };
        let mut out = Vec::new();
        if !self.bound.is_empty() {
            out.push(format!(
                "definitions given as a λ with hidden arguments ('f = λ {{x}} y → …'): nothing to do. antt brings in a definition's hidden arguments by itself, so a plain 'λ x y. …' would bind the wrong ones; each is printed with its arguments up to the last hidden one moved to the left of '=' ('f {{x = x}} = λ y. …'), which is the same function. In parentheses, how many arguments moved: {}",
                names(&self.bound)
            ));
        }
        if self.expanded.is_empty() {
            return out;
        }
        let names = names(&self.expanded);
        out.push(format!(
            "definitions that Agda defines as another definition applied to only some of its arguments (mostly module-application copies): each clause now also takes the remaining arguments and passes them on, because the converter writes one of them hidden in one of the two signatures and explicit in the other, which antt can refuse. Types and calls are unchanged; nothing to do. In parentheses, the number of arguments added: {names}"
        ));
        out
    }
}

fn spine(ty: &Term) -> Vec<(Arg<Rc<Term>>, String)> {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    binders
}

/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
/// 'refused' are the functions whose clause dropped.rs refused, which are printed as holes.
pub fn apply(lib: &mut Library, force_explicit: bool, refused: &HashSet<QName>) -> Report {
    let mut report = Report::default();
    let mut changed: Vec<(QName, Clause, usize)> = Vec::new();
    let mut bound: Vec<(QName, Clause, usize)> = Vec::new();
    let fields: HashSet<&QName> = lib
        .entries
        .values()
        .filter_map(|e| match &e.defn {
            Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
            _ => None,
        })
        .flatten()
        .collect();
    for f in &lib.order {
        let e = &lib.entries[f];
        let Defn::Function(cs) = &e.defn else {
            continue;
        };
        let [c] = cs.as_slice() else { continue };
        let Some(body) = &c.body else { continue };
        if !refused.contains(f)
            && let Some((clause, n)) = lambdas_bound(e, c, &lib.entries, force_explicit)
        {
            bound.push((f.clone(), clause, n));
            continue;
        }
        let Term::Def(o, args) = &**body else {
            continue;
        };
        let Some(oe) = lib.entries.get(o) else {
            continue;
        };
        let p = c.pats.len();
        if !c.binds_leading_binders() {
            continue;
        }
        let sf = spine(&e.ty);
        let so = spine(&oe.ty);
        let a = args.len();
        if sf.len() <= p || so.len() < a || sf.len() - p != so.len() - a {
            continue;
        }
        let r = sf.len() - p;
        let slots_f = sig::compute(&e.ty, &lib.entries, force_explicit);
        let slots_o = sig::compute(&oe.ty, &lib.entries, force_explicit);
        debug_assert_eq!(slots_f.binders.len(), sf.len());
        debug_assert_eq!(slots_o.binders.len(), so.len());
        // a record's field is declared with every binder of its own type explicit (antt has no
        // hidden binder nested in a field's type): the clause is written out where the FIRST
        // binder it leaves out is hidden in f's signature, which antt would introduce itself
        let agree = if fields.contains(o) {
            slots_f.binders[p].slot != Slot::Implicit
        } else {
            (0..r).all(|i| slots_f.binders[p + i].slot == slots_o.binders[a + i].slot)
        };
        if agree {
            continue;
        }
        // the left-out arguments: one more telescope entry and pattern each, and the original
        // applied to them with its own decorations
        let mut tel = c.tel.clone();
        for (dom, x) in &sf[p..] {
            tel.push(Binder {
                name: if x == "_" { "x".into() } else { x.clone() },
                ty: dom.value.clone(),
            });
        }
        // the clause's own patterns, renumbered past the r new variables, then one for each new one
        let mut pats: Vec<Arg<Pattern>> = c
            .pats
            .iter()
            .enumerate()
            .map(|(j, x)| Arg {
                info: x.info,
                value: Pattern::Var(p + r - 1 - j),
            })
            .collect();
        for (i, (dom, _)) in sf[p..].iter().enumerate() {
            pats.push(Arg {
                info: dom.info,
                value: Pattern::Var(r - 1 - i),
            });
        }
        let mut call: Vec<Arg<Rc<Term>>> = args
            .iter()
            .map(|x| Arg {
                info: x.info,
                value: Rc::new(db::shift(&x.value, r as isize, 0)),
            })
            .collect();
        for (i, (dom, _)) in so[a..].iter().enumerate() {
            call.push(Arg {
                info: dom.info,
                value: Rc::new(Term::Var(r - 1 - i, Vec::new())),
            });
        }
        changed.push((
            f.clone(),
            Clause {
                tel,
                pats,
                body: Some(Rc::new(Term::Def(o.clone(), call))),
            },
            r,
        ));
    }
    for (f, clause, r) in changed {
        if let Some(e) = lib.entries.get_mut(&f) {
            e.defn = Defn::Function(vec![clause]);
            report.expanded.push((f, r));
        }
    }
    for (f, clause, n) in bound {
        if let Some(e) = lib.entries.get_mut(&f) {
            e.defn = Defn::Function(vec![clause]);
            report.bound.push((f, n));
        }
    }
    report
}

/// 'f p̄ = λ x̄ → e' as 'f p̄ x₁ … xₙ = λ xₙ₊₁ … → e', and n, where xₙ is the last of the leading λs that f's
/// signature does not write explicit. None, and the clause stays as Agda has it, where:
/// - no leading λ is hidden (or an instance), or all are written explicit (a plain λ is then right);
/// - p̄ are not the type's leading binders (Clause::binds_leading_binders), or the n λs are not, one for
///   one and alike in hiding, the binders that follow them;
/// - the dump does not say that Agda takes f for no projection: the clause of one may leave
///   parameters out (dropped.rs), so that its λ is not the type's next binder.
fn lambdas_bound(
    e: &Entry,
    c: &Clause,
    entries: &HashMap<QName, Entry>,
    force_explicit: bool,
) -> Option<(Clause, usize)> {
    let mut lams = Vec::new();
    let mut unders = vec![c.body.as_ref()?];
    while let Term::Lam(v, x, inner) = &***unders.last()? {
        lams.push((*v, x));
        unders.push(inner);
    }
    if lams.iter().all(|(v, _)| *v == Visibility::Visible)
        || e.principal != Principal::None
        || !c.binds_leading_binders()
    {
        return None;
    }
    let p = c.pats.len();
    let slots = sig::compute(&e.ty, entries, force_explicit);
    let n = 1
        + (0..lams.len())
            .rposition(|i| (slots.binders.get(p + i)).is_some_and(|b| b.slot != Slot::Explicit))?;
    let sf = spine(&e.ty);
    let rest = sf.get(p..p + n)?;
    if !(lams.iter().zip(rest)).all(|((v, _), (dom, _))| *v == dom.info.visibility) {
        return None;
    }
    // Under the n λs, variable 0 is the last λ's and variable n-1 the first's, as if the λs' variables
