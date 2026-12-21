// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A with-function's recursive calls on its own copy of a field, made in the clause instead.
//!
//! src/withs.rs lets a with-function g keep some of its parent clause's variables as arguments of
//! its own (a with-clause matches on one, its match determines one, or one's type mentions such a
//! variable). Where one of those is a recursive field y of the parent p's clause, a call 'p … y …'
//! inside g is on a COPY of the field, which is no part of the clause's pattern. But the call depends only on
//! g's arguments before the matched values and on what the with-clause supplies, so it can be made
//! where g is called, as a function of what the with-clause supplies, and passed to g:
//!
//!     p (c y z) a with e                       p (c y z) a = g y a (λ v. p y v) e
//!     ... | w = … p y t …          becomes       g y a rec w = … rec t …
//!
//! This pass rewrites g's type, its clauses and every mention of g so. 'rec' has the type of the
//! call, stated over g's arguments before it (rec_type; classify says which places vary). Where
//! that type mentions what the with-clause's match determines, the match refines it as it refines
//! the field's own type.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::syntax::{Arg, ArgInfo, Binder, Clause, Defn, Pattern, QName, Term, db};

type Args = [Arg<Rc<Term>>];
/// A Π binder: its argument decoration and domain, and its name.
pub(crate) type PiBinder = (Arg<Rc<Term>>, String);

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// a with-function and how many arguments it was given
    pub lifted: Vec<(QName, usize)>,
    /// a with-function left as it is though it calls its parent on its copy of a field, and why
    pub declined: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.lifted.is_empty() {
            let names: Vec<String> = self
                .lifted
                .iter()
                .map(|(g, n)| format!("{} ({n})", g.text))
                .collect();
            out.push(format!(
                "with-functions that called their parent on a recursive field they have as an argument of their own: each such call is now made in the parent's clause and passed to the with-function as an extra argument ('rec', or 'rec1', 'rec2', … where there are several) that stands before the matched values, so their argument lists differ from Agda's. Nothing to do unless one of them is a hole, whose text then says why. In parentheses, the number of extra arguments: {}",
                names.join(", ")
            ));
        }
        for (g, why) in &self.declined {
            out.push(format!(
                "{} calls its parent on a recursive field that it has as an argument of its own, and the call could not be moved into the parent's clause, so the group stays holes (the hole's text says what can be done): {why}",
                g.text
            ));
        }
        out
    }
}

/// One argument place of a call of the parent inside g.
#[derive(Clone, Debug, PartialEq)]
enum Place {
    /// g's argument j, passed on as it is
    Fixed(usize),
    /// fixed by the declared type of an argument passed on: the term, over g's first q arguments
    Determined(Term),
    /// anything else: the s-th argument of 'rec'
    Varying(usize),
}

/// The rewrite of one with-function: where its new arguments go, and each one's places and type.
struct Lift {
    /// the new arguments stand before g's argument q
    q: usize,
    /// the parent's root split
    k: usize,
    recs: Vec<(Vec<Place>, Term)>,
}

pub fn apply(lib: &mut Library, partly: &[(QName, Vec<String>)]) -> Report {
    let mut report = Report::default();
    for (g, own) in partly {
        match plan(lib, g, own.len()) {
            Ok(None) => {}
            Ok(Some((p, ci, lift))) => {
                let n = lift.recs.len();
                if let Some((ty, gcs, others)) = rewrite(lib, g, &p, ci, &lift) {
                    if let Some(e) = lib.entries.get_mut(g) {
                        e.ty = Rc::new(ty);
                        e.defn = Defn::Function(gcs);
                    }
                    for (f, ty, clauses) in others {
                        if let Some(e) = lib.entries.get_mut(&f) {
                            e.ty = Rc::new(ty);
                            if let Some(cs) = clauses {
                                e.defn = Defn::Function(cs);
                            }
                        }
                    }
                    report.lifted.push((g.clone(), n));
                }
            }
            Err(why) => report.declined.push((g.clone(), why)),
        }
    }
    report
}

fn clauses_of<'l>(lib: &'l Library, q: &QName) -> Option<&'l [Clause]> {
    match lib.entries.get(q).map(|e| &e.defn) {
        Some(Defn::Function(cs)) => Some(cs.as_slice()),
        _ => None,
    }
}

pub(crate) fn spine(ty: &Term) -> (Vec<PiBinder>, &Term) {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    (binders, t)
}

/// An application of a function found inside a term.
pub(crate) struct Found<'t> {
    pub(crate) args: &'t Args,
    /// the number of binders between the root and it
    pub(crate) depth: usize,
    /// whether it stands inside a pattern-matching λ's clause (a binder even where the clause
    /// binds nothing)
    in_pattern_lambda: bool,
}

/// Every application of f inside t, which stands under 'depth' binders.
pub(crate) fn calls<'t>(t: &'t Term, f: &QName, depth: usize, out: &mut Vec<Found<'t>>) {
    fn walk<'t>(t: &'t Term, f: &QName, depth: usize, inside: bool, out: &mut Vec<Found<'t>>) {
        let args_of = |args: &'t Args, out: &mut Vec<Found<'t>>| {
            for a in args {
                walk(&a.value, f, depth, inside, out);
            }
        };
        match t {
            Term::Def(h, args) => {
                if h == f {
                    out.push(Found {
                        args,
                        depth,
                        in_pattern_lambda: inside,
                    });
                }
                args_of(args, out);
            }
            Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => args_of(args, out),
            Term::Lam(_, _, b) => walk(b, f, depth + 1, inside, out),
            Term::Pi(a, _, b) => {
                walk(&a.value, f, depth, inside, out);
                walk(b, f, depth + 1, inside, out);
            }
            Term::PatLam(cs, args) => {
                for c in cs {
                    if let Some(b) = &c.body {
                        walk(b, f, depth + c.tel.len(), true, out);
                    }
                }
                args_of(args, out);
            }
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        }
    }
    walk(t, f, depth, false, out);
}

/// Every definition that a clause applies or names in its body.
fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
    fn term(t: &Term, out: &mut HashSet<QName>) {
        let args =
            |xs: &Args, out: &mut HashSet<QName>| xs.iter().for_each(|a| term(&a.value, out));
        match t {
            Term::Def(f, xs) => {
                out.insert(f.clone());
                args(xs, out);
            }
            Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
            Term::Lam(_, _, b) => term(b, out),
            Term::Pi(a, _, b) => {
                term(&a.value, out);
                term(b, out);
            }
            Term::PatLam(cs, xs) => {
                cs.iter().for_each(|c| heads_of_clause(c, out));
                args(xs, out);
            }
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        }
    }
    if let Some(b) = &c.body {
        term(b, out);
    }
}

/// The telescope position that a bare variable at depth 'under' (binders below the clause's
/// telescope of n entries) stands for.
pub(crate) fn bare(t: &Term, n: usize, under: usize) -> Option<usize> {
    match t {
        Term::Var(x, args) if args.is_empty() && *x >= under && *x - under < n => {
            Some(n - 1 - (*x - under))
        }
        _ => None,
    }
}

/// The parent's root split: the leftmost argument at which every clause has a data constructor's
/// pattern or a number (as emit/unlift.rs root_split reads it; antt's exact-split choice).
fn root_split(lib: &Library, cs: &[Clause]) -> Option<usize> {
    let data_constructor = |c: &QName| match lib.entries.get(c).map(|e| &e.defn) {
        Some(Defn::DataCons { data, .. }) => matches!(
            lib.entries.get(data).map(|e| &e.defn),
            Some(Defn::Data { .. })
        ),
        _ => false,
    };
    let width = cs.iter().map(|c| c.pats.len()).min()?;
    (0..width).find(|&k| {
        cs.iter().all(|c| match &c.pats[k].value {
            Pattern::Con(c, _) => data_constructor(c),
            Pattern::Lit(crate::syntax::Literal::Nat(_)) => true,
            _ => false,
        })
    })
}

/// The telescope positions of the FIELDS of the constructor that clause c matches at argument k:
/// the variables that are that pattern's own arguments.
fn fields_at(c: &Clause, k: usize) -> HashSet<usize> {
    let mut out = HashSet::new();
    if let Some(Pattern::Con(_, ps)) = c.pats.get(k).map(|a| &a.value) {
        for a in ps {
            if let Pattern::Var(x) = a.value
                && let Some(at) = c.tel.len().checked_sub(1 + x)
            {
                out.insert(at);
            }
        }
    }
    out
}

/// First-order matching of a parameter type of the parent ('pat', whose variables 0..depth are
/// the parent's earlier parameters) against the type of the argument that stands there ('target',
/// over g's first q arguments): what the parameters must be. Only through a data or record type's
/// arguments and constructors' (both injective); a parameter met twice keeps its first value.
fn pmatch(lib: &Library, pat: &Term, depth: usize, target: &Term, sol: &mut HashMap<usize, Term>) {
    match (pat, target) {
        (Term::Var(x, args), _) if args.is_empty() && *x < depth => {
            sol.entry(depth - 1 - x).or_insert_with(|| target.clone());
        }
        (Term::Def(f, xs), Term::Def(h, ys)) if f == h && xs.len() == ys.len() => {
            let injective = matches!(
                lib.entries.get(f).map(|e| &e.defn),
                Some(Defn::Data { .. } | Defn::Record { .. })
            );
            if injective {
                for (x, y) in xs.iter().zip(ys) {
                    pmatch(lib, &x.value, depth, &y.value, sol);
                }
            }
        }
        (Term::Con(c, xs), Term::Con(d, ys)) if c == d && xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                pmatch(lib, &x.value, depth, &y.value, sol);
            }
        }
        _ => {}
    }
}

/// The places of a call 'p args' that stands, not under a binder, in clause c of g: g has the
/// binders gb, its new arguments go before argument q, the parent has the binders pb and its
/// root split at k.
fn classify(
    lib: &Library,
    gb: &[PiBinder],
    pb: &[PiBinder],
    q: usize,
    k: usize,
    c: &Clause,
    args: &Args,
) -> Result<Vec<Place>, String> {
    let nc = c.tel.len();
    // g's argument that a bare variable of this clause stands for, if the clause binds it plainly
    let binder_of = |t: &Term| -> Option<usize> {
        let at = bare(t, nc, 0)?;
        (0..gb.len()).find(|j| match c.pats.get(*j).map(|a| &a.value) {
            Some(Pattern::Var(x)) => nc.checked_sub(1 + x) == Some(at),
            _ => false,
        })
    };
    let fixed: Vec<Option<usize>> = args
        .iter()
        .map(|a| binder_of(&a.value).filter(|j| *j < q))
        .collect();
    let mut determined: HashMap<usize, Term> = HashMap::new();
    for (i, f) in fixed.iter().enumerate() {
        if let Some(j) = f
            && let Some((dom, _)) = pb.get(i)
        {
            // g's argument j's type, over g's first q arguments
            let ty = db::shift(&gb[*j].0.value, (q - j) as isize, 0);
            pmatch(lib, &dom.value, i, &ty, &mut determined);
        }
    }
    // In the parent's order. What a type fixes is read off the DECLARED type even where the call
    // passes an argument on (so a call has the same places in every branch). An argument passed on
    // stays Fixed only if its declared type fits, since the parent's clause is not under the match.
    let mut places = Vec::new();
    let mut varying = 0;
    let mut values: Vec<(Term, usize)> = Vec::new();
    for (i, f) in fixed.iter().enumerate() {
        let depth = varying;
        let expected = pb
            .get(i)
            .map(|(dom, _)| db::subst(&dom.value, 0, &sigma(&values, i, depth)));
        let fits = |j: usize| {
            let have = db::shift(&gb[j].0.value, (q - j + depth) as isize, 0);
            expected.as_ref() == Some(&have)
        };
        match (f, determined.get(&i)) {
            (Some(j), _) if i == k => {
                // the copy itself: its declared type must be, word for word, the parameter's type
                // at the places read off it; otherwise the call cannot be stated here
                if !fits(*j) {
                    return Err(format!(
                        "the declared type of its copy {} is not, as written, the type its parent declares for that argument once the indices are filled in from it (an index may be inside a defined name, or be written differently in the two types)",
                        gb[*j].1
                    ));
                }
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                places.push(Place::Fixed(*j));
            }
            (_, Some(t)) => {
                values.push((db::shift(t, depth as isize, 0), depth));
                places.push(Place::Determined(t.clone()));
            }
            (Some(j), None) if fits(*j) => {
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                places.push(Place::Fixed(*j));
            }
            _ => {
                varying += 1;
                values.push((Term::Var(0, Vec::new()), depth + 1));
                places.push(Place::Varying(varying - 1));
            }
        }
    }
    // With nothing varying, the new argument would be the call itself, made in the clause whichever
    // branch is taken. So the call's LAST argument (no other's type mentions it) varies instead if
    // it stands after the matched one and is passed on as it is: the with-clause makes the call.
    if varying == 0
        && let Some(i) = places.len().checked_sub(1)
        && i > k
        && matches!(places[i], Place::Fixed(_))
    {
        places[i] = Place::Varying(0);
    }
    Ok(places)
}

/// Ok(None): g has no call of its parent on a copy of a recursive field that this pass can see
/// (none at all, or no clause that calls g fills one of its own arguments with a field of the
/// constructor matched at its function's root split): nothing is said, the hole's own text stands.
fn plan(lib: &Library, g: &QName, own: usize) -> Result<Option<(QName, usize, Lift)>, String> {
    let Some(gcs) = clauses_of(lib, g) else {
        return Ok(None);
    };
    let ge = &lib.entries[g];
    let (gb, _) = spine(&ge.ty);
    let n = gb.len();
    let plain = |c: &Clause, j: usize| match c.pats.get(j).map(|a| &a.value) {
        Some(Pattern::Var(x)) => c.tel.len().checked_sub(1 + x),
        _ => None,
    };
    // the parent's clause: among the clauses whose bodies call g, the first that fills one of g's
    // own arguments with a field of the constructor it matches at its function's root split
    let mut parent: Option<(QName, usize, usize, usize, Vec<usize>)> = None;
    'callers: for f in &lib.order {
        if f == g {
            continue;
        }
        let Some(fcs) = clauses_of(lib, f) else {
            continue;
        };
        for (ci, cl) in fcs.iter().enumerate() {
            let mut of_g = Vec::new();
            if let Some(b) = &cl.body {
                calls(b, g, 0, &mut of_g);
            }
            let Some(Found { args: first, .. }) = of_g.first() else {
                continue;
            };
            if first.len() < n {
                continue;
            }
            let nc = cl.tel.len();
            // how many leading arguments g takes from the clause: every clause of g binds them by
            // plain variables and the clause's call passes its own variables there, in its order;
            // then g's own arguments, 'own' of them
            let mut m = 0;
            let mut last: Option<usize> = None;
            while m < n
                && gcs.iter().all(|c| plain(c, m).is_some())
                && let Some(t) = bare(&first[m].value, nc, 0)
                && last.is_none_or(|l| l < t)
            {
                last = Some(t);
                m += 1;
            }
            let q = m + own;
            let Some(k) = root_split(lib, fcs) else {
                continue;
            };
            if q > n {
                continue;
            }
            let fields = fields_at(cl, k);
            let own_fields: Vec<usize> = (m..q)
                .filter(|j| bare(&first[*j].value, nc, 0).is_some_and(|t| fields.contains(&t)))
                .collect();
            if !own_fields.is_empty() {
                parent = Some((f.clone(), ci, q, k, own_fields));
                break 'callers;
            }
        }
    }
    let Some((p, ci, q, k, own_fields)) = parent else {
        return Ok(None);
    };
    let (p, ci) = (&p, &ci);
    let pe = &lib.entries[p];
    let (pb, pres) = spine(&pe.ty);
    let mut recs: Vec<(Vec<Place>, Term)> = Vec::new();
    let mut any = false;
    for c in gcs {
        let Some(body) = &c.body else { continue };
        let mut found = Vec::new();
        calls(body, p, 0, &mut found);
        for Found {
            args,
            depth: d,
            in_pattern_lambda,
        } in found
        {
            // g's argument that a bare variable of this clause stands for, if it binds it plainly
            let binder_of = |t: &Term| -> Option<usize> {
                let at = bare(t, c.tel.len(), d)?;
                (0..n).find(|j| plain(c, *j) == Some(at))
            };
            // a call ON a copy: the parent's matched argument is one of g's own that holds a field
            let on_copy = args
                .get(k)
                .is_some_and(|a| binder_of(&a.value).is_some_and(|j| own_fields.contains(&j)));
            if !on_copy {
                continue;
            }
            any = true;
            // a with-clause that matches on the field itself: the with-function's clauses then
            // split on its copy, and its calls on the parts have no hypothesis either
            let copy = args.get(k).and_then(|a| binder_of(&a.value));
            if gcs
                .iter()
                .any(|c| copy.is_some_and(|j| plain(c, j).is_none()))
            {
                return Err(
                    "one of its with-clauses matches on the field itself, or its match determines the field (as 'refl' does)"
                        .into(),
                );
            }
            // a 'with' nested in a with-clause of g (a with-function that g's clauses alone name):
            // it is arranged against g's clauses as they are (src/withs.rs), which one more
            // argument would upset
            let nested = |h: &QName| {
                h != g
                    && crate::withs::is_with_function(h)
                    && !lib.order.iter().any(|f| {
                        f != g
                            && f != h
                            && clauses_of(lib, f).unwrap_or(&[]).iter().any(|c| {
                                let mut called = HashSet::new();
                                heads_of_clause(c, &mut called);
                                called.contains(h)
                            })
                    })
            };
            if gcs.iter().any(|c| {
                let mut called = HashSet::new();
                heads_of_clause(c, &mut called);
                called.iter().any(nested)
            }) {
                return Err(format!("a 'with' is nested in a with-clause of {}", g.text));
            }
            if d != 0 || in_pattern_lambda {
                return Err(
                    "the call is inside a λ or a pattern-matching λ in one of its clauses".into(),
                );
            }
            if args.len() > pb.len() {
                return Err(format!(
                    "the call passes more arguments than {}'s type has",
                    p.text
                ));
            }
            let places = classify(lib, &gb, &pb, q, k, c, args)?;
            // a call at other universe levels than the arguments passed on: the new argument's
            // type would need level arithmetic that the dump does not spell
            let is_level = |t: &Term| matches!(t, Term::Def(l, xs) if xs.is_empty() && l.text.ends_with("Agda.Primitive.Level"));
            if args
                .iter()
                .zip(&pb)
                .any(|(a, (dom, _))| is_level(&dom.value) && binder_of(&a.value).is_none())
            {
                return Err(
                    "the call passes a universe level that is not simply one of its arguments (for instance 'lsuc ℓ' or 'ℓ ⊔ κ')"
                        .into(),
                );
            }
            // an irrelevant argument of the parent at a varying place: the printers never write
            // an irrelevant argument of a variable's application, which 'rec …' would be
            if places
                .iter()
                .zip(&pb)
                .any(|(pl, (dom, _))| matches!(pl, Place::Varying(_)) && !dom.info.relevant)
            {
                return Err(
                    "an argument of the call that the with-clause supplies is irrelevant in the parent's type ('.(x : A)')"
                        .into(),
                );
            }
            // likewise an interval variable or an 'IsOne' proof, which they write in their own ways
            let cubical = |t: &Term| matches!(t, Term::Def(d, _) if d.text.contains("Primitive.Cubical") || d.text.contains("Builtin.Cubical"));
            if places
                .iter()
                .zip(&pb)
