// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A helper's calls of its parent, made in the parent's clause and passed in.
//!
//! antt has no recursion through a helper: a function's recursive calls stand in its own clauses.
//! Agda lifts a clause's 'where' definitions and its 'with' to functions of their own, which may
//! call the function they came from (their parent p). This pass takes each such call out of the
//! helper g. The call's text stays as Agda has it; the variables in it that g binds itself
//! (g's OWN variables) are abstracted; g gets one more argument, which stands where the call
//! stood; whoever mentions g supplies the call:
//!
//!     p (c y) a = g y a e                      p (c y) a = g y a (λ v. p y v) e
//!     g y a (d v) = … p y v …       becomes    g y a rec (d v) = … rec v …
//!
//! The new arguments stand after the arguments that every clause of g binds by plain variables and
//! every mention of g supplies (its first q). Those are not abstracted: the supplied call has the
//! mention's own arguments in their places. 'rec' has the call's type, which is the parent's type
//! at the call's arguments, under a Π for each own variable, with the type that g's clause
//! declares for it.
//!
//! A call supplied inside ANOTHER helper is a call of the parent there, so the helpers are done
//! callee first, and every call ends in a clause of the parent. A call in g's TYPE is taken out
//! likewise. Two kinds of helper go altogether: one that only names a call ('ih = p y') is replaced
//! by the call, and a plain 'with' is matched where its function was called (match_in_place).
//! Afterward no helper mentions the parent, and each is printed like any other lifted helper: at
//! the top level, before the parent.
//!
//! As designed the rewrite is β-expansion, which changes no value; pass_in checks that of each
//! clause it rewrites. Whether a supplied call is structural is antt's to say. Where the pass
//! cannot state a type it leaves the whole group as it was, which the emitter prints as holes with
//! the reason given here.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::lift::{map_term, spine};
use crate::lifted::{clauses_of, placed_in_where_of, plain_prefix, unfold_name};
use crate::syntax::{
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Pattern, QName, Term, Visibility, db,
};
use crate::users::Users;

type Args = [Arg<Rc<Term>>];

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// a helper and how many arguments it was given
    pub passed: Vec<(QName, usize)>,
    /// a helper that only named a call of its parent, now written out where it was named
    pub written_out: Vec<QName>,
    /// a with-function whose match is now written in the clause that has the 'with'
    pub matched_in_place: Vec<QName>,
    /// a parent whose helpers call it and were left as they are, and why
    pub declined: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.passed.is_empty() {
            let names: Vec<String> = (self.passed.iter())
                .map(|(g, n)| format!("{} ({n})", g.text))
                .collect();
            out.push(format!(
                "where- and with-functions that called the function they belong to: antt has no recursion through a helper, so each such call is now made in that function's own clause and passed to the helper as an extra argument ('rec', or 'rec1', 'rec2', … where there are several; primed where the helper has an argument of that name), a function of the helper's own variables that the call mentions. Their argument lists differ from Agda's. In parentheses, the number of extra arguments: {}",
                names.join(", ")
            ));
        }
        if !self.written_out.is_empty() {
            let names: Vec<&str> = self.written_out.iter().map(|g| &*g.text).collect();
            out.push(format!(
                "where-definitions that only named a recursive call, and are gone: the call is written wherever the name stood: {}",
                names.join(", ")
            ));
        }
        if !self.matched_in_place.is_empty() {
            let names: Vec<&str> = self.matched_in_place.iter().map(|g| &*g.text).collect();
            out.push(format!(
                "with-functions that called the function they belong to, and are gone: the match on the one value is written as 'elim e [ … ]' in the clause that has the 'with', and the calls stand in its cases: {}",
                names.join(", ")
            ));
        }
        for (p, why) in &self.declined {
            out.push(format!(
                "{} is called by its own where- or with-functions, and a call could not be moved into its clause, so the group stays holes (fill them by hand in an override, or change the Agda so that the call stands in the function's own clause): {why}",
                p.text
            ));
        }
        out
    }
}

const VISIBLE: ArgInfo = ArgInfo {
    visibility: Visibility::Visible,
    relevant: true,
    omega: true,
};

/// What was overwritten, so that a group that cannot be finished is put back whole.
#[derive(Default)]
struct Saved {
    entries: Vec<(QName, Option<Entry>)>,
    order: Option<Vec<QName>>,
}

impl Saved {
    fn write(&mut self, lib: &mut Library, users: &mut Users, q: &QName, e: Option<Entry>) {
        let old = match e {
            Some(e) => lib.entries.insert(q.clone(), e),
            None => {
                self.order.get_or_insert_with(|| lib.order.clone());
                lib.order.retain(|o| o != q);
                lib.entries.remove(q)
            }
        };
        self.entries.push((q.clone(), old));
        users.refresh(lib, q);
    }

    fn put_back(self, lib: &mut Library, users: &mut Users) {
        if let Some(order) = self.order {
            lib.order = order;
        }
        for (q, old) in self.entries.into_iter().rev() {
            match old {
                Some(e) => lib.entries.insert(q.clone(), e),
                None => lib.entries.remove(&q),
            };
            users.refresh(lib, &q);
        }
    }
}

pub fn apply(lib: &mut Library, overridden: &dyn Fn(&QName) -> bool) -> Report {
    let mut report = Report::default();
    let mut users = Users::of_library(lib);
    for p in lib.order.clone() {
        if clauses_of(lib, &p).is_none() {
            continue;
        }
        let helpers = helpers_of(lib, &users, &p);
        if !helpers.iter().any(|h| users.mentions(h, &p)) {
            continue;
        }
        if overridden(&p) || helpers.iter().any(overridden) {
            continue;
        }
        // A type that is read off (past_the_record) can be poorer than the one that serves without
        // it: it may mention a variable that has no type, or hold what Agda left out. So a group is
        // first done without reading off, and only one that would stay holes is done again with it.
        let (passed, written) = (report.passed.len(), report.written_out.len());
        let matched = report.matched_in_place.len();
        let mut declined = None;
        for read_off in [false, true] {
            let mut saved = Saved::default();
            declined = group(
                lib,
                &mut users,
                &mut saved,
                &p,
                &helpers,
                read_off,
                &mut report,
            )
            .err();
            if declined.is_none() {
                break;
            }
            saved.put_back(lib, &mut users);
            report.passed.truncate(passed);
            report.written_out.truncate(written);
            report.matched_in_place.truncate(matched);
        }
        report.declined.extend(declined.map(|why| (p, why)));
    }
    report
}

/// The where- and with-functions that p's clauses reach through such functions alone and that lead
/// back to p, in the library's order. They are told by their names and by who mentions them.
fn helpers_of(lib: &Library, users: &Users, p: &QName) -> Vec<QName> {
    let mut found: HashSet<QName> = HashSet::new();
    let mut todo = vec![p.clone()];
    while let Some(f) = todo.pop() {
        for h in users.mentioned_by(&f) {
            let helper = crate::withs::is_with_function(h)
                || placed_in_where_of(h, p)
                || placed_in_where_of(h, &f);
            if helper && h != p && clauses_of(lib, h).is_some() && found.insert(h.clone()) {
                todo.push(h.clone());
            }
        }
    }
    // A where-helper is private to its clause. One that something else mentions is a public
    // definition of an anonymous module, whose argument list is not the converter's to change.
    loop {
        let public = (found.iter())
            .find(|h| {
                !crate::withs::is_with_function(h)
                    && users
                        .any_order(h)
                        .iter()
                        .any(|f| f != p && !found.contains(f))
            })
            .cloned();
        match public {
            Some(h) => found.remove(&h),
            None => break,
        };
    }
    // Only those that lead back to p matter; another may call itself as it likes.
    let mut back: HashSet<QName> = HashSet::new();
    while let Some(h) = (found.iter())
        .find(|h| {
            !back.contains(*h)
                && (users.mentions(h, p) || back.iter().any(|k| users.mentions(h, k)))
        })
        .cloned()
    {
        back.insert(h);
    }
    (lib.order.iter())
        .filter(|q| back.contains(*q))
        .cloned()
        .collect()
}

fn group(
    lib: &mut Library,
    users: &mut Users,
    saved: &mut Saved,
    p: &QName,
    helpers: &[QName],
    read_off: bool,
    report: &mut Report,
) -> Result<(), String> {
    // A later field's helper may name an earlier field as 'p ā .f', and its type may check only
    // because that field computes. A passed argument does not compute, so where p's own clause
    // gives the field, 'p x̄ .f = e', the field is replaced by its definition.
    for h in helpers {
        let given = |t: &Term| {
            map_term(t, 0, &|t, _| {
                let Term::Def(f, xs) = t else { return None };
                let crate::syntax::Principal::At(k) = lib.entries.get(f)?.principal else {
                    return None;
                };
                let Term::Def(q, args) = &*xs.get(k)?.value else {
                    return None;
                };
                let own = (clauses_of(lib, p)?.iter()).find(|c| {
                    c.pats.len() == args.len() + 1
                        && matches!(&c.pats[args.len()].value, Pattern::Proj(g) if g == f)
                })?;
                let mut sigma: Vec<Option<Rc<Term>>> = vec![None; own.tel.len()];
                for (pat, a) in own.pats.iter().zip(args) {
                    let Pattern::Var(x) = pat.value else {
                        return None;
                    };
                    sigma[x] = Some(a.value.clone());
                }
                let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
                let body = db::subst(own.body.as_ref()?, 0, &sigma);
                (q == p).then(|| db::apply(&body, &xs[k + 1..]))
            })
        };
        let e = map_entry(&lib.entries[h], &given);
        if !same_entry(&e, &lib.entries[h]) {
            saved.write(lib, users, h, Some(e));
        }
    }
    // A plain 'with': the match is written where the with-function was called, if that is in the
    // parent's clause or in a case of such a match (what stays a helper gets no call in a match).
    let inner_first = callee_first(users, helpers)?;
    let mut in_place: Vec<QName> = Vec::new();
    for h in inner_first.iter().rev() {
        if let [user] = users.in_order(lib, h).as_slice()
            && (user == p || in_place.contains(user))
            && plain_with(lib, h)
        {
            in_place.push(h.clone());
        }
    }
    let mut gone: Vec<QName> = Vec::new();
    for h in inner_first {
        // (one that leads to no call of the parent stays as it is)
        if in_place.contains(&h) && users.mentions(&h, p) && match_in_place(lib, users, saved, &h) {
            gone.push(h);
        }
    }
    let helpers: Vec<QName> = (helpers.iter())
        .filter(|h| !gone.contains(h))
        .cloned()
        .collect();
    report.matched_in_place.extend(gone);
    // a helper that only names a call
    let mut left: Vec<QName> = Vec::new();
    for h in &helpers {
        if names_a_call(lib, h, p) && write_out(lib, users, saved, h) {
            report.written_out.push(h.clone());
        } else {
            left.push(h.clone());
        }
    }
    for g in callee_first(users, &left)? {
        if users.mentions(&g, p) {
            let n = pass_in(lib, users, saved, &g, p, read_off)?;
            report.passed.push((g, n));
        }
    }
    // (what is left of the supplied calls stands in the parent's clauses, or in another entry's type)
    for f in users.in_order(lib, p) {
        let e = map_entry(&lib.entries[&f], &settled);
        if !same_entry(&e, &lib.entries[&f]) {
            saved.write(lib, users, &f, Some(e));
        }
    }
    match left.iter().find(|h| users.mentions(h, p)) {
        Some(h) => Err(format!(
            "{} still mentions {} afterward: in the type of one of its leading arguments, before which no new argument can stand, in the type of a field that would be passed, or in the type that the converter wrote for a new argument",
            h.text, p.text
        )),
        None => Ok(()),
    }
}

/// The shape that match_in_place takes.
fn plain_with(lib: &Library, h: &QName) -> bool {
    if !crate::withs::is_with_function(h) {
        return false;
    }
    let Some(cs) = clauses_of(lib, h) else {
        return false;
    };
    let (hb, res) = spine(&lib.entries[h].ty);
    let Some(m) = cs.first().and_then(|c| c.pats.len().checked_sub(1)) else {
        return false;
    };
    let over_variables = |c: &Clause| match &c.pats[m].value {
        Pattern::Con(_, ps) => {
            c.tel.len() == m + ps.len() && ps.iter().all(|a| matches!(a.value, Pattern::Var(_)))
        }
        _ => false,
    };
    cs.iter()
        .all(|c| c.pats.len() == m + 1 && c.body.is_some() && over_variables(c))
        && plain_prefix(lib, h) >= m
        && hb.len() > m
        && !(m + 1..hb.len()).any(|j| hb[j].0.value.mentions(j - m - 1))
        && !res.mentions(hb.len() - m - 1)
}

/// 'f x̄ with e' whose with-clauses only match e, by constructors over variables, at a type that does
/// not mention e: the one call 'with-N x̄ e' becomes the pattern-matching λ of those cases applied to
/// e, which the emitter prints as 'elim e [ c ȳ ↦ … ]', and the with-function's entry is removed.
/// The calls of the parent then stand in the clause itself, each in its case, so only the one of
/// the case taken is made. False, with nothing written, for any other shape.
fn match_in_place(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
    if !plain_with(lib, h) {
        return false;
    }
    let cs = clauses_of(lib, h).expect("a function");
    let m = cs[0].pats.len() - 1;
    // one mention, in a body, with the matched value
    let mentioning = users.in_order(lib, h);
    let [user] = mentioning.as_slice() else {
        return false;
    };
    let (all, full) = (std::cell::Cell::new(0), std::cell::Cell::new(0));
    let in_place = |t: &Term| {
        map_term(t, 0, &|t, _| {
            let Term::Def(f, args) = t else { return None };
            if f != h {
                return None;
            }
            all.set(all.get() + 1);
            if args.len() <= m {
                return None;
            }
            full.set(full.get() + 1);
            let sigma: Vec<Rc<Term>> = (0..m).map(|i| args[m - 1 - i].value.clone()).collect();
            let cases = (cs.iter())
                .map(|c| Clause {
                    tel: (c.tel[m..].iter().enumerate())
                        .map(|(j, b)| Binder {
                            name: b.name.clone(),
                            ty: Rc::new(db::subst(&b.ty, j, &sigma)),
                        })
                        .collect(),
                    pats: vec![c.pats[m].clone()],
                    body: (c.body.as_ref()).map(|b| Rc::new(db::subst(b, c.tel.len() - m, &sigma))),
                })
                .collect();
            Some(Term::PatLam(cases, args[m..].to_vec()))
        })
    };
    if user == h {
        return false;
    }
    let old = &lib.entries[user];
    let mut new = old.clone();
    if let Defn::Function(ucs) = &old.defn {
        new.defn = Defn::Function(
            ucs.iter()
                .map(|c| Clause {
                    body: c.body.as_ref().map(|b| Rc::new(in_place(b))),
                    ..c.clone()
                })
                .collect(),
        );
    }
    // (a mention in a type, a telescope or a dot pattern is not counted above, and is still there)
    let mut still = HashSet::new();
    crate::users::heads_of_entry(&new, &mut still);
    if (all.get(), full.get()) != (1, 1) || still.contains(h) {
        return false;
    }
    saved.write(lib, users, user, Some(new));
    saved.write(lib, users, h, None);
    true
}

/// One clause, every pattern a variable, and the body a call of p.
fn names_a_call(lib: &Library, h: &QName, p: &QName) -> bool {
    matches!(clauses_of(lib, h), Some([c])
        if c.pats.iter().all(|a| matches!(a.value, Pattern::Var(_)))
            && matches!(c.body.as_deref(), Some(Term::Def(f, _)) if f == p))
}

/// Every mention of h replaced by its body there, and h's entry removed. False, with nothing
/// written, if some mention passes fewer arguments than h's clause binds.
fn write_out(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
    let short = std::cell::Cell::new(false);
    let unfold = |t: &Term| {
        map_term(t, 0, &|t, _| match t {
            Term::Def(f, args) if f == h => {
                let body = unfold_name(lib, h, args);
                short.set(short.get() || body.is_none());
                body
            }
            _ => None,
        })
    };
    let changed: Vec<(QName, Entry)> = (users.in_order(lib, h).iter())
        .filter(|f| *f != h)
        .map(|f| (f.clone(), map_entry(&lib.entries[f], &unfold)))
        .collect();
    if short.get() {
        return false;
    }
    for (f, e) in changed {
        saved.write(lib, users, &f, Some(e));
    }
    saved.write(lib, users, h, None);
    true
}

/// An entry with 'f' applied to its type and, for a function, to every term of its clauses.
fn map_entry(e: &Entry, f: &dyn Fn(&Term) -> Term) -> Entry {
    fn pattern(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
        match p {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                (ps.iter())
                    .map(|a| Arg {
                        info: a.info,
                        value: pattern(&a.value, f),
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
                .map(|c| Clause {
                    tel: (c.tel.iter())
                        .map(|b| Binder {
                            name: b.name.clone(),
                            ty: Rc::new(f(&b.ty)),
                        })
                        .collect(),
                    pats: (c.pats.iter())
                        .map(|a| Arg {
                            info: a.info,
                            value: pattern(&a.value, f),
                        })
                        .collect(),
                    body: c.body.as_ref().map(|b| Rc::new(f(b))),
                })
                .collect(),
        );
    }
    out
}

fn same_entry(a: &Entry, b: &Entry) -> bool {
    a.ty == b.ty
        && match (&a.defn, &b.defn) {
            (Defn::Function(x), Defn::Function(y)) => x == y,
            _ => true,
        }
}

/// The helpers, each after those it mentions.
fn callee_first(users: &Users, helpers: &[QName]) -> Result<Vec<QName>, String> {
    fn visit(
        g: &QName,
        users: &Users,
        helpers: &[QName],
        state: &mut HashMap<QName, bool>,
        out: &mut Vec<QName>,
    ) -> Result<(), String> {
        match state.get(g) {
            Some(true) => return Ok(()),
            Some(false) => {
                return Err(format!(
                    "the helper {} and another helper call each other, so neither can be given its arguments first",
                    g.text
                ));
            }
            None => {}
        }
        state.insert(g.clone(), false);
        // (one that mentions itself, as a definition by copatterns does its earlier fields, is
        // refused only if it is to get an argument: pass_in)
        for h in helpers {
            if h != g && users.mentions(g, h) {
                visit(h, users, helpers, state, out)?;
            }
        }
        state.insert(g.clone(), true);
        out.push(g.clone());
        Ok(())
    }
    let (mut state, mut out) = (HashMap::new(), Vec::new());
    for g in helpers {
        visit(g, users, helpers, &mut state, &mut out)?;
    }
    Ok(out)
}

/// A binder between a clause and a call in its body: its name, and its type, over the variables
/// before it, or why that is not known.
type Around = (String, Result<Term, String>);

/// The helper in hand.
struct Helper<'a> {
    lib: &'a Library,
    g: &'a QName,
    p: &'a QName,
    /// the new arguments stand before g's argument q
    q: usize,
    /// the argument places of p that g's calls are made general in
    general: Vec<bool>,
    /// the argument places of p at which some clause of p has more than a variable. An absurd
    /// pattern alone counts as a variable (not so in general_places): it is printed as one, and the
    /// clause's body is an `elim` on it with no cases
    matched: Vec<bool>,
    /// the group's second try (apply): a field's parameters are read off (past_the_record)
    read_off: bool,
}

/// One new argument of a helper, over its first q arguments: its type, and the call it stands for
/// under a λ for each variable it is abstracted over.
struct Rec {
    ty: Term,
    call: Term,
}

/// 't' with every binder's name forgotten: two calls that differ in those alone are one.
fn nameless(t: &Term) -> Term {
    map_term(t, 0, &|t, _| match t {
        Term::Lam(v, _, b) => Some(Term::Lam(*v, String::new(), b.clone())),
        Term::Pi(a, _, b) => Some(Term::Pi(a.clone(), String::new(), b.clone())),
        _ => None,
    })
}

/// A call that was supplied to a helper, as it stands until its group is done: the term and its
/// type, so that a helper in which it was supplied can pass the whole of it on.
const SUPPLIED: &str = "\u{2}";

fn supplied(call: Term, ty: Term) -> Term {
    let arg = |t| Arg {
        info: VISIBLE,
        value: Rc::new(t),
    };
    Term::Meta(SUPPLIED.into(), vec![arg(call), arg(ty)])
}

/// 't' with each supplied call as the term alone.
fn settled(t: &Term) -> Term {
    map_term(t, 0, &|t, _| match t {
        Term::Meta(m, xs) if m == SUPPLIED => Some((*xs[0].value).clone()),
        _ => None,
    })
}

/// The mark that stands for new argument j between the two walks over a clause's body.
fn mark(j: usize) -> String {
    format!("\u{1}{j}")
}

/// Takes g's calls of p out of it. Returns the number of arguments g was given.
fn pass_in(
    lib: &mut Library,
    users: &mut Users,
    saved: &mut Saved,
    g: &QName,
    p: &QName,
    read_off: bool,
) -> Result<usize, String> {
    let ge = lib.entries[g].clone();
    let Defn::Function(gcs) = &ge.defn else {
        return Err(format!("{} is no function", g.text));
    };
    if users.mentions(g, g) {
        return Err(format!(
            "the helper {} calls {} and also calls itself: the converter does not pass a call on through a helper's own recursion",
            g.text, p.text
        ));
    }
    let (gb, gres) = spine(&ge.ty);
    // the fewest arguments that a mention of g supplies
    let fewest = std::cell::Cell::new(usize::MAX);
    let mentioning = users.in_order(lib, g);
    for f in &mentioning {
        map_entry(&lib.entries[f], &|t| {
            map_term(t, 0, &|t, _| {
                if let Term::Def(h, args) = t
                    && h == g
                {
                    fewest.set(fewest.get().min(args.len()));
                }
                None
            })
        });
    }
    let q = plain_prefix(lib, g).min(fewest.get()).min(gb.len());
    // a place is made general only if g's calls differ there: not all have, as it stands, one and
    // the same of g's first q arguments
    let mut general = general_places(lib, p);
    let mut seen: Vec<Option<Option<usize>>> = vec![None; general.len()];
    let mut differ = vec![false; general.len()];
    for c in gcs {
        let mut found = Vec::new();
        if let Some(b) = &c.body {
            crate::lift::calls(b, p, 0, &mut found);
        }
        for call in found {
            for (i, a) in call.args.iter().enumerate().take(general.len()) {
                let it = crate::lift::bare(&a.value, c.tel.len(), call.depth).filter(|at| *at < q);
                differ[i] |= it.is_none() || seen[i].is_some_and(|other| other != it);
                seen[i] = Some(it);
            }
        }
    }
    for (may, differs) in general.iter_mut().zip(differ) {
        *may &= differs;
    }
    let pcs = clauses_of(lib, p).unwrap_or(&[]);
    let matched = (0..general.len())
        .map(|i| {
            (pcs.iter())
                .any(|c| matches!(c.pats.get(i), Some(a) if !matches!(a.value, Pattern::Var(_) | Pattern::Absurd(_))))
        })
        .collect();
    let cx = &Helper {
        lib,
        g,
        p,
        q,
        general,
        matched,
        read_off,
    };
    // Every term of g that stands after its first q arguments, with its calls taken out: a term over
    // the variables 'tel'. First those that are printed, the type's and the bodies.
    let mut recs: Vec<Rec> = Vec::new();
    let mentions_p = |t: &Term| {
        let mut heads = HashSet::new();
        crate::users::heads_of_term(t, &mut heads);
        heads.contains(p)
    };
    let taken = |tel: &[Binder], t: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(t) {
            return Ok(t.clone());
        }
        let over = Clause {
            tel: tel.to_vec(),
            pats: Vec::new(),
            body: None,
        };
        take_out(cx, &over, t, nowhere(), &mut Vec::new(), recs)
    };
    let signature: Vec<Binder> = (gb.iter())
        .map(|(dom, x)| Binder {
            name: x.clone(),
            ty: dom.value.clone(),
        })
        .collect();
    let mut domains: Vec<Term> = Vec::new();
    for t in q..gb.len() {
        domains.push(taken(&signature[..t], &gb[t].0.value, &mut recs)?);
    }
    let result = taken(&signature, gres, &mut recs)?;
    // (a body's type: what is left of g's type past the clause's patterns, where those are all plain
    // variables)
    let body_taken = |c: &Clause, body: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(body) {
            return Ok(body.clone());
        }
        let sigma: Option<Vec<Rc<Term>>> = (c.pats.iter().rev())
            .map(|p| match p.value {
                Pattern::Var(x) => Some(Rc::new(Term::Var(x, Vec::new()))),
                _ => None,
            })
            .collect();
        let expected = (sigma.filter(|s| s.len() <= gb.len()))
            .map(|sigma| {
                let rest = (gb[sigma.len()..].iter().rev()).fold(gres.clone(), |acc, (dom, x)| {
                    Term::Pi(dom.clone(), x.clone(), Rc::new(acc))
                });
                db::subst(&rest, 0, &sigma)
            })
            .ok_or_else(|| "a pattern of the clause is no plain variable".to_string());
        take_out(cx, c, body, expected, &mut Vec::new(), recs)
    };
    let mut bodies: Vec<Option<Term>> = Vec::new();
    for c in gcs {
        bodies.push(match &c.body {
            Some(b) => Some(body_taken(c, b, &mut recs)?),
            None => None,
        });
    }
    let k = recs.len();
    // What is not printed, a clause's telescope and its dot patterns, gets no argument of its own: a
    // call there that is none of those above (a match has refined it) leaves the term unknown.
    let unprinted = |tel: &[Binder], t: &Term| -> Term {
        let mut more: Vec<Rec> = (recs.iter())
            .map(|r| Rec {
                ty: r.ty.clone(),
                call: r.call.clone(),
            })
            .collect();
        match taken(tel, t, &mut more) {
            Ok(t) if more.len() == k => t,
            _ => Term::Unknown,
        }
    };
    // A term with its calls taken out, over 'scope' variables, as it reads with the new arguments
    // after the first q of them.
    let placed = |t: &Term, scope: usize| -> Term {
        map_term(
            &db::shift(t, k as isize, scope - q),
            0,
            &|t, under| match t {
                Term::Meta(m, own) => (0..k)
                    .find(|j| *m == mark(*j))
                    .map(|j| Term::Var(under + scope + k - 1 - (q + j), own.clone())),
                _ => None,
            },
        )
    };
    // The rewrite is β-expansion: with each call put for its argument, a term must read as it did.
    // (A slip in the renamings could give text that antt accepts and that means something else.)
    let sigma: Vec<Rc<Term>> = recs.iter().rev().map(|r| Rc::new(r.call.clone())).collect();
    let checked = |old: &Term, new: Term, scope: usize| -> Result<Term, String> {
        let back = settled(&db::subst(&new, scope - q, &sigma));
        if nameless(&back) == nameless(&settled(old)) {
            return Ok(new);
        }
        Err(format!(
            "agda2antt's own check failed on {}: with the calls put back, it does not read as it did (a fault in src/passed.rs, please report it)",
            g.text
        ))
    };
    // a name for the new arguments that no argument of g has
    let mut name = String::from("rec");
    while gb.iter().any(|(_, x)| x.starts_with(&name)) {
        name.push('\'');
    }
    let names: Vec<String> = (0..k)
        .map(|i| {
            if k == 1 {
                name.clone()
            } else {
                format!("{name}{}", i + 1)
            }
        })
        .collect();
    let new_arguments = || {
        (recs.iter().enumerate()).map(|(j, r)| Binder {
            name: names[j].clone(),
            ty: Rc::new(db::shift(&r.ty, j as isize, 0)),
        })
    };
    // g's type
    let mut binders = gb[..q].to_vec();
    binders.extend(new_arguments().map(|b| {
        let dom = Arg {
            info: VISIBLE,
            value: b.ty,
        };
        (dom, b.name)
    }));
    for (t, dom) in (q..gb.len()).zip(&domains) {
        let value = Rc::new(checked(&gb[t].0.value, placed(dom, t), t)?);
        let info = gb[t].0.info;
        binders.push((Arg { info, value }, gb[t].1.clone()));
    }
    let result = checked(gres, placed(&result, gb.len()), gb.len())?;
    let ty =
