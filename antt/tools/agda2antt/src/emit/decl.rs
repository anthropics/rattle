// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: functions (clauses, copattern groups), data types with path constructors,
//! records.

use super::cx::{Cx, LocalKind, level_name};
use super::sig::{self, INTERVAL, ISONE, LEVEL, Sig, Slot, imp_name, is_def};
use super::term::{CORE_PATH, CORE_PATHP, PATH_EQ, PATHP, result_body};
use super::{Decl, Emitter};
use crate::antt::{self, Cof, Dim, Ex, LamB};
use crate::names::HOLE;
use crate::syntax::{Clause, Defn, Pattern, QName, Term, db};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

impl Emitter<'_> {
    /// Push the signature's binders into 'cx' (choosing names) and return the printed
    /// telescope pieces: (level names, binder texts "{x : A}" / "(x : A)" / "[φ]"), leaving
    /// the binders in scope so the caller can translate the result type.
    fn open_sig(
        &self,
        sig: &Sig,
        upto: usize,
        cx: &mut Cx,
        m: &str,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        let mut levels = Vec::new();
        let mut pieces = Vec::new();
        let mut names = Vec::new();
        // Every level parameter is written in front of the binders ('f {j} : (i : ℕ) → …'),
        // whichever place Agda gave it, and antt lets no term variable be spelled like a level
        // parameter in scope. So a term binder keeps off ALL of the signature's level names,
        // also off one that Agda binds after it, which Agda lets shadow the term variable
        // ('(j : ℕ) {j : Level}').
        let all_levels: Vec<String> = {
            let mut so_far = Vec::new();
            for b in sig.binders.iter().take(upto) {
                if b.slot == Slot::Level {
                    let n = level_name(&b.name, &so_far);
                    so_far.push(n);
                }
            }
            so_far
        };
        // (in the taboo from here on, so that a binder INSIDE an earlier binder's type keeps off
        // them as well, '(A : (j : ℕ) → Fin j → Set) {j : Level}'; they stay there: the levels
        // are in scope for the rest of the declaration)
        for level in &all_levels {
            cx.taboo.insert(level.clone());
        }
        for (k, b) in sig.binders.iter().take(upto).enumerate() {
            match b.slot {
                Slot::Level => {
                    let n = level_name(&b.name, &levels);
                    levels.push(n.clone());
                    cx.push(n.clone(), LocalKind::Level);
                    names.push(n);
                    // (a level has no binder to print the hole in)
                    if let Some(mark) = b.mark {
                        pieces.push(format!("(_ : {})", antt::show(&self.marked(mark))));
                    }
                }
                Slot::Dropped => {
                    let phi = match &*b.ty {
                        Term::Def(_, a) if a.len() == 1 => self.cof(&a[0].value, cx),
                        _ => None,
                    };
                    match phi {
                        Some(c) => pieces.push(format!("[ {} ]", antt::cof(&c))),
                        None => pieces.push(format!(
                            "({} : {})",
                            "o",
                            antt::show(&self.hole("IsOne of a non-cofibration"))
                        )),
                    }
                    cx.push("o".into(), LocalKind::Proof);
                    names.push("o".into());
                }
                Slot::Implicit => {
                    let n = imp_name(&b.name);
                    // a label spelled like a name already bound around this signature (a data type's
                    // parameter before its constructor's hidden argument): the label cannot be
                    // primed and that name is not this signature's to rename, so later uses of
                    // it here would mean the hidden argument. Its type is printed as the hole, so
                    // that antt does not admit the signature. (A never-written local, an IsOne
                    // proof or a record's 'self', is no such name.)
                    let is_level = all_levels.contains(&n);
                    let bound_around = cx.reserved.contains(&n)
                        || is_level
                        || cx.locals.iter().any(|l| {
                            l.name == n
                                && matches!(
                                    l.kind,
                                    LocalKind::Term(_) | LocalKind::Dim | LocalKind::Level
                                )
                        });
                    let ty = if is_level {
                        self.hole(format!(
                            "the hidden argument '{n}' of a signature here has the spelling of one of the signature's level parameters (which may be a name the converter gave a level that the source left unnamed); antt lets no term variable be spelled like a level parameter in scope, and a hidden argument's name is its label and cannot be changed. Rename the hidden argument, or name the level, in the Agda source."
                        ))
                    } else if bound_around {
                        self.hole(format!(
                            "the hidden argument '{n}' of a signature here has the spelling of a name already bound around it; a hidden argument's name is its label and cannot be changed, so later uses of '{n}' in that signature would mean the hidden argument. Rename the hidden argument in the Agda source."
                        ))
                    } else if let Some(mark) = b.mark {
                        self.marked(mark)
                    } else {
                        self.term(&b.ty, cx, m)
                    };
                    pieces.push(antt::braced(&format!("{n} : {}", antt::show(&ty))));
                    let kind = if is_def(&b.ty, INTERVAL) {
                        LocalKind::Dim
                    } else {
                        LocalKind::Term(Some(b.ty.clone()))
                    };
                    cx.push(n.clone(), kind);
                    names.push(n);
                }
                Slot::Explicit => {
                    let ty = match b.mark {
                        Some(mark) => self.marked(mark),
                        None => self.term(&b.ty, cx, m),
                    };
                    let kind = if is_def(&b.ty, INTERVAL) {
                        LocalKind::Dim
                    } else {
                        LocalKind::Term(Some(b.ty.clone()))
                    };
                    // a LATER hidden argument's name is a label (call sites write '{x' = …}') and
                    // cannot be primed, so this binder keeps off it: 'f : ℕ → (x : ℕ) {x' : ℕ} →
                    // x ≡ x' → ℕ': the unnamed binder prints x, and this x would print x'. (Only
                    // while this one binder is named: binders inside the types are not touched.)
                    // (the labels that join the taboo for this bind, to be taken out again after it)
                    let mut later: Vec<String> = Vec::new();
                    for b in sig.binders.iter().take(upto).skip(k + 1) {
                        if b.slot == Slot::Implicit {
                            let label = imp_name(&b.name);
                            if cx.taboo.insert(label.clone()) {
                                later.push(label);
                            }
                        }
                    }
                    let n = cx.bind(
                        if is_def(&b.ty, INTERVAL) && b.name == "_" {
                            "i"
                        } else {
                            &b.name
                        },
                        kind,
                    );
                    for l in later {
                        cx.taboo.remove(&l);
                    }
                    let shown = if b.mark.is_none() && is_def(&b.ty, INTERVAL) {
                        "𝕀".to_string()
                    } else {
                        antt::show(&ty)
                    };
                    pieces.push(format!("({n} : {shown})"));
                    names.push(n);
                }
            }
        }
        (levels, pieces, names)
    }

    /// The hole that stands for the type of a binder or a field that has a mark
    /// (crate::syntax::ArgInfo::mark), so that antt does not admit the declaration.
    pub(super) fn marked(&self, mark: &str) -> Ex {
        self.hole(format!("a binder or field that is {mark}"))
    }

    /// "name {ℓ…} : binders → result"
    fn signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        let (levels, pieces, _) = self.open_sig(sig, sig.binders.len(), cx, m);
        let result = self.term(&sig.result, cx, m);
        let result = match result {
            // a cubical subtype as a codomain must be parenthesized
            Ex::Sub(..) => format!("({})", antt::show(&result)),
            other => antt::show(&other),
        };
        cx.pop(sig.binders.len());
        let lv = if levels.is_empty() {
            String::new()
        } else {
            format!(" {}", antt::braced(&levels.join(" ")))
        };
        let mut ty = String::new();
        for p in pieces {
            ty.push_str(&p);
            ty.push_str(" → ");
        }
        ty.push_str(&result);
        format!("{local}{lv} : {ty}")
    }

    /// [`Self::signature_text`] of a definition that stands for one of Agda's: other modules may name it ('pub'),
    /// and it unfolds everywhere, as every definition does in Agda ('abbrev': in antt a definition is
    /// abstract unless it says otherwise).
    fn public_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        format!("abbrev pub {}", self.signature_text(local, sig, cx, m))
    }

    /// [`Self::signature_text`] of a helper that the emitter makes up: it is for its own module, and unfolds like
    /// the definition that it is a part of.
    fn helper_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        format!("abbrev {}", self.signature_text(local, sig, cx, m))
    }
}

impl Emitter<'_> {
    pub fn open_sig_pub(
        &self,
        sig: &Sig,
        upto: usize,
        cx: &mut Cx,
        m: &str,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        self.open_sig(sig, upto, cx, m)
    }
    pub fn signature_text_pub(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        self.public_signature_text(local, sig, cx, m)
    }
}

/// Called directly after open_sig with the names it returned, for the left-hand side of a clause
/// the emitter writes itself ('{label = variable}'): a hidden argument's variable, which open_sig
/// spelled like its label, is primed, in 'names' and in the context's locals, where no binder
/// may take that spelling (Cx::taboo). Returns the labels.
pub(super) fn variables_beside_labels(sig: &Sig, names: &mut [String], cx: &mut Cx) -> Vec<String> {
    let base = cx.locals.len() - names.len();
    debug_assert!(
        names
            .iter()
            .zip(&cx.locals[base..])
            .all(|(n, l)| *n == l.name)
    );
    let labels = names.to_vec();
    for (j, name) in names.iter_mut().enumerate() {
        if sig.binders[j].slot != Slot::Implicit || !cx.taboo.contains(name.as_str()) {
            continue;
        }
        // (the local is still in scope under the old spelling, so this primes at least once)
        let variable = cx.fresh(name);
        cx.locals[base + j].name = variable.clone();
        *name = variable;
    }
    labels
}

pub fn emit(em: &Emitter<'_>, q: &QName, m: &str, cyclic: bool, taboo: &HashSet<String>) -> Decl {
    *em.current_def.borrow_mut() = Some(q.clone());
    let e = &em.lib.entries[q];
    let local = em
        .names
        .get(q)
        .map(|n| n.local.clone())
        .unwrap_or_else(|| q.text.to_string());
    let mk_cx = || Cx::new(taboo.clone());
    let text = match &e.defn {
        Defn::Function(clauses) => {
            let sig = em.sig(q).unwrap();
            if let Some(why) = em.clause_refused.get(q) {
                let mut cx = mk_cx();
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                em.hole(format!(
                    "a clause that does not match the binders of the function's type: {why}"
                ));
                format!("{head}\n{local} = ?")
            } else if cyclic {
                let mut cx = mk_cx();
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                let why =
                    em.cycle_reason.borrow().get(q).cloned().unwrap_or_else(|| {
                        "these functions call each other, and the converter writes no mutual block of functions".into()
                    });
                em.hole(format!("part of a mutually recursive group: {why}"));
                format!("{head}\n{local} = ?")
            } else {
                // (fold.rs) pattern λs of known type in the signature and body fold into private
                // definitions printed ahead of this one. Renderings: (0) discovers the
                // candidates; (1) takes all their names over from the start, so that uses
                // preceding the defining occurrence count, and measures which are worth
                // keeping; (2) keeps those, names taken over; (3) — only if (2) used a name it
                // never got to define, or names in a cycle — creates the kept ones afresh at
                // their defining occurrences, so every use follows a definition.
                let snap = em.snapshot();
                let avoid = vec![q.clone()];
                // an operator's name parts joined: '◌∙◌' gives '∙-λ₀', 'if◌then◌else◌'
                // 'if-then-else-λ₀' (and '◌-◌' 'f-λ₀', since "--" would begin a comment)
                let base = match local.trim_matches(HOLE).replace(HOLE, "-") {
                    b if b.is_empty() || b == "-" => "f".to_string(),
                    b => b,
                };
                let mut stage = 0;
                let mut again: Option<(super::fold::Block, HashSet<String>, bool)> = None;
                loop {
                    {
                        let mut st = em.fold.borrow_mut();
                        st.open_block(again.as_ref().map(|(b, k, s)| (b, k, *s)));
                        st.push_frame(super::fold::Frame {
                            avoid: avoid.clone(),
                            base: base.clone(),
                            taboo: taboo.clone(),
                        });
                        // this rendering's inventions start from the helper names taken over
                        let mut invented = em.invented.borrow_mut();
                        invented.clear();
                        invented.extend(st.names().iter().map(|n| (n.clone(), true)));
                    }
                    let mut cx = mk_cx();
                    let head = em.public_signature_text(&local, &sig, &mut cx, m);
                    let (pre, body) = function_body(em, q, &local, &sig, clauses, taboo, m);
                    let block = {
                        let mut st = em.fold.borrow_mut();
                        st.pop_frame();
                        st.close_block()
                    };
                    let mut text = format!("{pre}{head}\n{body}");
                    let redo = match stage {
                        0 => (!block.helpers.is_empty()).then(|| (block.keys(), true)),
                        1 => {
                            let keep = block.worth_keeping(&text);
                            (keep != block.keys() || !block.complete()).then_some((keep, true))
                        }
                        2 => (!block.complete()).then(|| {
                            (
                                again.as_ref().map(|a| a.1.clone()).unwrap_or_default(),
                                false,
                            )
                        }),
                        _ => None,
                    };
                    if let Some((keep, seed)) = redo {
                        em.restore(&snap);
                        again = Some((block, keep, seed));
                        stage += 1;
                        continue;
                    }
                    // (a new name may be one that this rendering gave a folded λ: the helpers
                    // that are kept are all renamed in one step, and a λ that is not kept
                    // has no definition)
                    let old: HashSet<String> = block.names().iter().cloned().collect();
                    let mut helpers = block.helpers;
                    super::fold::renumber(&mut helpers, &mut [&mut text], |n| {
                        !old.contains(n) && em.name_taken(n, taboo)
                    });
                    // the definitions made for this declaration are locals of this module too:
                    // the split's and the pointwise helper, and the folded λs under their
                    // final names
                    let mut locals = em.current_locals.borrow_mut();
                    for (name, top_level) in em.invented.borrow().iter() {
                        if *top_level && !old.contains(name) {
                            locals.insert(name.clone());
                        }
                    }
                    let mut out = String::new();
                    for (_, name, h) in helpers {
                        locals.insert(name);
                        out.push_str(&h);
                    }
                    out.push_str(&text);
                    break out;
                }
            }
        }
        Defn::Axiom => {
            let sig = em.sig(q).unwrap();
            let mut cx = mk_cx();
            let head = em.public_signature_text(&local, &sig, &mut cx, m);
            em.hole("an Agda postulate or builtin axiom (antt has no postulates)");
            format!("{head}\n{local} = ?")
        }
        Defn::Data { cons, .. } => data_decl(em, q, &local, em.uniform_pars(q), cons, taboo, m),
        Defn::Record { fields, .. } => record_decl(em, q, &local, fields, taboo, m),
        Defn::DataCons { .. } | Defn::Prim | Defn::Error => String::new(),
    };
    let holes = em.holes.borrow().clone();
    *em.current_def.borrow_mut() = None;
    if !holes.is_empty() {
        em.fired("hole");
    }
    Decl {
        name: q.clone(),
        text,
        paths: std::mem::take(&mut *em.paths.borrow_mut()),
        overridden: false,
        holes,
        skipped: None,
        pattern_vars: std::mem::take(&mut *em.pattern_vars.borrow_mut()),
    }
}

/// A telescope variable's kind from its Agda type.
fn kind_of(ty: &Rc<Term>) -> LocalKind {
    if is_def(ty, INTERVAL) {
        LocalKind::Dim
    } else if is_def(ty, LEVEL) {
        LocalKind::Level
    } else if matches!(&**ty, Term::Def(f, _) if f.is(ISONE)) {
        LocalKind::Proof
    } else {
        LocalKind::Term(Some(ty.clone()))
    }
}

struct ClauseCx {
    cx: Cx,
}

/// Name a clause's telescope: pattern variables at level slots take the signature's level
/// names, the rest get fresh names in telescope order. Returns the context (whole telescope
/// pushed) — de Bruijn index x is tel[len-1-x].
/// Variables AND dot patterns, in DFS order: Some(x) for a variable, None for a dot (the leaves a
/// shared copattern prefix is named by, so that clauses agree position for position).
fn visit_leaves(p: &Pattern, f: &mut impl FnMut(Option<usize>)) {
    match p {
        Pattern::Var(x) => f(Some(*x)),
        Pattern::Dot(_) => f(None),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_leaves(&a.value, f)),
        _ => {}
    }
}

/// An absurd clause brought to 'arity' patterns, the number every clause of the function is to
/// print: a trailing variable (or dot) pattern past it goes; an absurd or constructor pattern
/// there stays, and antt then refuses the function with its arity message (function_clauses
/// raises the arity so that this does not happen, but for a function with a plan (unlift.rs) or
/// without a split); a clause that is shorter is padded with variables.
fn absurd_clause_at_arity(cl: &Clause, arity: usize) -> Clause {
    let mut cl = cl.clone();
    while cl.pats.len() > arity
        && matches!(
            cl.pats.last().map(|a| &a.value),
            Some(Pattern::Var(_) | Pattern::Dot(_))
        )
    {
        cl.pats.pop();
    }
    while cl.pats.len() < arity {
        // the pad binder goes outermost, where no entry's type and no pattern reaches it
        let threshold = cl.tel.len();
        cl.tel.insert(
            0,
            crate::syntax::Binder {
                name: "x".into(),
                ty: Rc::new(Term::Unknown),
            },
        );
        cl.pats.push(crate::syntax::Arg {
            info: crate::syntax::ArgInfo {
                visibility: crate::syntax::Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: Pattern::Var(threshold),
        });
    }
    cl
}

/// A clause WITH a body brought up to 'arity' patterns, the number every clause of the function
/// is to print ('infos' says of each argument whether it is visible or hidden, read off a clause
/// that binds it): Agda lets the clauses of one
/// function bind different numbers of arguments where the type ends in a function type, and
/// antt wants them alike. A longer clause's trailing variables move right (function_clauses);
/// where they cannot (a constructor pattern stands there), the SHORTER clause gets a fresh
/// variable for each argument it does not bind and its right-hand side is applied to them:
/// 'f p̄ = e' and 'f p̄ x y = e x y' mean the same. The new variables are the innermost.
fn live_clause_at_arity(cl: &Clause, arity: usize, infos: &[crate::syntax::ArgInfo]) -> Clause {
    let mut cl = cl.clone();
    while cl.pats.len() < arity {
        let Some(info) = infos.get(cl.pats.len()).copied() else {
            break;
        };
        cl.tel.push(crate::syntax::Binder {
            name: "x".into(),
            ty: Rc::new(Term::Unknown),
        });
        for p in cl.pats.iter_mut() {
            p.value = shift_pat(&p.value, 0);
        }
        cl.pats.push(crate::syntax::Arg {
            info,
            value: Pattern::Var(0),
        });
        cl.body = cl.body.as_ref().map(|b| {
            Rc::new(db::apply(
                &db::shift(b, 1, 0),
                &[crate::syntax::Arg {
                    info,
                    value: Rc::new(Term::Var(0, Vec::new())),
                }],
            ))
        });
    }
    cl
}

/// p with every variable index ≥ threshold moved out by one (a binder was inserted there).
fn shift_pat(p: &Pattern, threshold: usize) -> Pattern {
    let bump = |x: usize| if x >= threshold { x + 1 } else { x };
    match p {
        Pattern::Var(x) => Pattern::Var(bump(*x)),
        Pattern::Absurd(x) => Pattern::Absurd(bump(*x)),
        Pattern::Dot(t) => Pattern::Dot(Rc::new(db::shift(t, 1, threshold))),
        Pattern::Con(c, ps) => Pattern::Con(
            c.clone(),
            ps.iter()
                .map(|a| crate::syntax::Arg {
                    info: a.info,
                    value: shift_pat(&a.value, threshold),
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

fn has_absurd(p: &Pattern) -> bool {
    let mut found = false;
    visit_absurd(p, &mut |_| found = true);
    found
}

fn visit_absurd(p: &Pattern, f: &mut impl FnMut(usize)) {
    match p {
        Pattern::Absurd(x) => f(*x),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_absurd(&a.value, f)),
        _ => {}
    }
}

/// The left-hand side of an absurd clause: as 'lhs', with the absurd pattern as a variable.
fn lhs_absurd(
    em: &Emitter<'_>,
    local: &str,
    sig: &Sig,
    cl: &Clause,
    from: usize,
    cx: &Cx,
    m: &str,
) -> Option<String> {
    fn deabsurd(p: &Pattern) -> Pattern {
        match p {
            Pattern::Absurd(x) => Pattern::Var(*x),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| crate::syntax::Arg {
                        info: a.info,
                        value: deabsurd(&a.value),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let cl2 = Clause {
        tel: cl.tel.clone(),
        pats: cl
            .pats
            .iter()
            .map(|a| crate::syntax::Arg {
                info: a.info,
                value: deabsurd(&a.value),
            })
            .collect(),
        body: None,
    };
    lhs(em, local, sig, &cl2, from, cl2.pats.len(), cx, m)
}

fn visit_vars(p: &Pattern, f: &mut impl FnMut(usize)) {
    match p {
        Pattern::Var(x) => f(*x),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_vars(&a.value, f)),
        _ => {}
    }
}

/// For a local whose name is a projection text such as '(r).fst.snd', the record binder it
/// projects from, 'r'; None for any other name. (clause_cx_ps names a record pattern's
/// variables this way; the binder itself is not a local.)
pub(super) fn record_binder_of(name: &str) -> Option<&str> {
    let (r, _) = name.strip_prefix('(')?.split_once(").")?;
    (!r.contains([' ', '('])).then_some(r)
}

/// Agda's unit pattern `tt` (the η-record ⊤'s constructor): binds and splits nothing.
fn is_tt(p: &Pattern) -> bool {
    matches!(p, Pattern::Con(c, ps) if c.is(super::term::TT) && ps.is_empty())
}

/// The variables that a constructor pattern of a declared (non-Σ) record binds, each with the
/// fields that lead to it, if every argument all the way down is a variable, Agda's unit pattern
/// 'tt', such a record pattern again, or a dot pattern; None otherwise. antt's records all have
/// η, so the callers print the whole pattern as one variable ('_' where it binds none).
///
/// A dot pattern inside binds nothing and is left out: another match in the clause determines
/// that field (fixtures/slips RecordDot). A pattern of dots and 'tt' only gives an empty list:
/// Agda 2.8.0 stores some dotted indices '.(f a b)' as such a one (fixtures/slips RecordIndexed).
pub(super) fn record_pattern_vars(
    em: &Emitter<'_>,
    p: &Pattern,
) -> Option<Vec<(Vec<QName>, usize)>> {
    let Pattern::Con(c, ps) = p else {
        return None;
    };
    let (owner, _) = em.ctors.get(c)?;
    let rec = em.records.get(owner)?;
    if em.is_sigma(owner) || ps.len() != rec.fields.len() {
        return None;
    }
    let mut out = Vec::new();
    for (a, f) in ps.iter().zip(&rec.fields) {
        match &a.value {
            Pattern::Var(x) => out.push((vec![f.clone()], *x)),
            Pattern::Dot(_) => {}
            q if is_tt(q) => {}
            q => {
                for (mut path, x) in record_pattern_vars(em, q)? {
                    path.insert(0, f.clone());
                    out.push((path, x));
                }
            }
        }
    }
    Some(out)
}

/// Call 'f' on the variables (record_pattern_vars) of every outermost pattern in 'p' that is
/// such a record pattern.
pub(super) fn visit_record_pats(
    em: &Emitter<'_>,
    p: &Pattern,
    f: &mut impl FnMut(&[(Vec<QName>, usize)]),
) {
    if let Pattern::Con(_, ps) = p {
        match record_pattern_vars(em, p) {
            Some(vars) => f(&vars),
            None => ps.iter().for_each(|a| visit_record_pats(em, &a.value, f)),
        }
    }
}

/// Two patterns of the same shape (constructors agree; variables anywhere match variables).
fn same_shape(p: &Pattern, q: &Pattern) -> bool {
    match (p, q) {
        (Pattern::Var(_) | Pattern::Dot(_), Pattern::Var(_) | Pattern::Dot(_)) => true,
        (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
            c == d
                && ps.len() == qs.len()
                && ps
                    .iter()
                    .zip(qs)
                    .all(|(a, b)| same_shape(&a.value, &b.value))
        }
        (Pattern::Proj(f), Pattern::Proj(g)) => f == g,
        (Pattern::Lit(a), Pattern::Lit(b)) => a == b,
        (Pattern::Absurd(_), Pattern::Absurd(_)) => true,
        _ => false,
    }
}

fn clause_cx(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
) -> ClauseCx {
    clause_cx_p(em, sig, cl, taboo, shared, None)
}

fn clause_cx_p(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
    prefix: Option<(usize, &[String])>,
) -> ClauseCx {
    clause_cx_ps(em, sig, cl, taboo, shared, prefix, None)
}

/// As clause_cx_p; 'skip' names a pattern position whose variables the prefix naming skips.
fn clause_cx_ps(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
    prefix: Option<(usize, &[String])>,
    skip: Option<usize>,
) -> ClauseCx {
    let n = cl.tel.len();
    let mut names: Vec<Option<(String, LocalKind)>> = vec![None; n];
    // level names in signature order
    let mut level_names: Vec<String> = Vec::new();
    for b in &sig.binders {
        if b.slot == Slot::Level {
            let nm = level_name(&b.name, &level_names);
            level_names.push(nm);
        }
    }
    let mut lvl_i = 0;
    for (k, p) in cl.pats.iter().enumerate() {
        let Some(b) = sig.binders.get(k) else { break };
        if b.slot == Slot::Level {
            if let Pattern::Var(x) = &p.value
                && *x < n
            {
                names[n - 1 - *x] = Some((level_names[lvl_i].clone(), LocalKind::Level));
            }
            lvl_i += 1;
        } else if b.slot == Slot::Dropped
            && let Pattern::Var(x) = &p.value
            && *x < n
        {
            names[n - 1 - *x] = Some(("o".into(), LocalKind::Proof));
        }
    }
    for (pos, nm) in shared {
        if let Some(Pattern::Var(x)) = cl.pats.get(*pos).map(|p| &p.value)
            && *x < n
            && names[n - 1 - *x].is_none()
        {
            names[n - 1 - *x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - *x].ty)));
        }
    }
    // variables under the copattern prefix, named in DFS order from the first clause (one
    // name per variable-or-dot LEAF, so a clause with a forced '.p' where the first clause
    // has a variable still lines the later names up; the dot itself takes no name)
    if let Some((p0, pnames)) = prefix {
        let mut it = pnames.iter();
        for (j, p) in cl.pats.iter().take(p0).enumerate() {
            if skip == Some(j) {
                continue;
            }
            visit_leaves(&p.value, &mut |leaf| {
                let nm = it.next();
                if let (Some(nm), Some(x)) = (nm, leaf)
                    && x < n
                    && names[n - 1 - x].is_none()
                {
                    names[n - 1 - x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - x].ty)));
                }
            });
        }
    }
    let mut cx = Cx::new(taboo.clone());
    // A clause's level parameters are its signature's, wherever Agda put them, and antt lets no
    // term variable share a level parameter's spelling, so every variable of the clause keeps
    // off all of them (as open_sig does with 'all_levels').
    for level in &level_names {
        cx.taboo.insert(level.clone());
    }
    // forced names (a shared copattern/elim prefix) are reserved up front so that no other
    // variable of this clause is freshened INTO one of them (capture)
    if let Some((_, pnames)) = prefix {
        for p in pnames {
            cx.taboo.insert(p.clone());
        }
    }
    for (_, s) in shared {
        cx.taboo.insert(s.clone());
    }
    // a (non-Σ) record constructor pattern binds one variable r; its variables, also those of
    // record patterns nested in it, are spelled '(r).f', '(r).f.g' in the body
    let mut rec_r: Vec<(usize, String)> = Vec::new();
    for p in &cl.pats {
        visit_record_pats(em, &p.value, &mut |vars| {
            let r = {
                let mut r = "r".to_string();
                while taboo.contains(&r)
                    || cx.taboo.contains(&r)
                    || cl.tel.iter().any(|b| b.name == r)
                    || rec_r.iter().any(|(_, s)| s == &r)
                {
                    r.push('\'');
                }
                r
            };
            for (path, x) in vars {
                if *x < n {
                    let fields: Vec<String> = path
                        .iter()
                        .map(|f| format!(".{}", em.field_local(f)))
                        .collect();
                    names[n - 1 - *x] = Some((
                        format!("({r}){}", fields.concat()),
                        kind_of(&cl.tel[n - 1 - *x].ty),
                    ));
                    rec_r.push((*x, r.clone()));
                }
            }
        });
    }
    // the record variables' own names are reserved too (a later binder spelled 'r' would
    // capture the textual '(r).f' references)
    for (_, r) in &rec_r {
        cx.taboo.insert(r.clone());
        // (and an imported name spelled 'r' is printed qualified: refer_in reads 'reserved')
        cx.reserved.insert(r.clone());
    }
    for (i, b) in cl.tel.iter().enumerate() {
        match names[i].take() {
            Some((nm, kind)) => cx.push(nm, kind),
            None => {
                let kind = kind_of(&b.ty);
                let sugg = if matches!(kind, LocalKind::Dim) && b.name == "_" {
                    "i"
                } else {
                    &b.name
                };
                cx.bind(sugg, kind);
            }
        }
    }
    let _ = em;
    ClauseCx { cx }
}

/// Print a pattern; 'slot' says how the position is passed (None = a constructor field or an
/// argument past the signature, treated as explicit unless 'hidden_name' is given).
fn pattern(em: &Emitter<'_>, p: &Pattern, cx: &Cx, m: &str) -> Option<String> {
    Some(match p {
        Pattern::Var(x) => match cx.lookup(*x) {
            Some(l) => {
                em.pattern_vars.borrow_mut().insert(l.name.clone());
                l.name.clone()
            }
            None => "_".into(),
        },
        Pattern::Dot(_) => "_".into(),
        Pattern::Absurd(_) => return None,
        Pattern::Lit(crate::syntax::Literal::Nat(k)) if *k <= 64 => {
            let mut s = "zero".to_string();
            for _ in 0..*k {
                s = format!("(suc {s})");
            }
            s
        }
        Pattern::Lit(_) => return None,
        Pattern::Proj(_) => return None,
        Pattern::Con(c, ps) if c.idx == u64::MAX => {
            // hub / spoke of a rewritten truncation (trunc.rs): name and variable arguments
            let mut parts = vec![c.text.to_string()];
            for a in ps {
                parts.push(pattern(em, &a.value, cx, m)?);
            }
            format!("({})", parts.join(" "))
        }
        Pattern::Con(c, ps) => {
            if c.is(super::cubical::I0) {
                return Some("0".into()); // interval endpoints are not patterns in antt; caller refuses
            }
            // Agda's unit is a record matched by η, and so is Prim's `Unit` it is translated to
            // (the record with no fields; `tt` is a definition naming its
            // element, term.rs writes the TERM tt): the pattern binds nothing and splits nothing
            if is_tt(p) {
                return Some("_".into());
            }
            let (_, npars) = em.ctors.get(c).cloned()?;
            if em.records.contains_key(&em.ctors[c].0) {
                // a record constructor pattern: tuple pattern for Σ; for a nominal record one
                // variable r whose fields the body reads as '(r).f' (named so by clause_cx), or
                // '_' when it binds no variable at all ('lift tt')
                let rec = &em.records[&em.ctors[c].0];
                if !em.is_sigma(&em.ctors[c].0) {
                    // (record_pattern_vars: a pattern that binds nothing prints as '_'; every
                    // variable must carry the name clause_cx gave it for THIS pattern, which it
                    // does not where lhs_absurd has since turned an absurd pattern inside it
                    // into a variable)
                    let vars = record_pattern_vars(em, p)?;
                    let Some((_, x)) = vars.first() else {
                        return Some("_".into());
                    };
                    let record_variable = |x: usize| -> Option<String> {
                        record_binder_of(&cx.lookup(x)?.name).map(str::to_string)
                    };
                    let r = record_variable(*x)?;
                    if vars
                        .iter()
                        .any(|(_, y)| record_variable(*y).as_deref() != Some(&*r))
                    {
                        return None;
                    }
                    em.fired("record-pattern");
                    return Some(r);
                }
                if ps.len() != rec.fields.len() {
                    return None;
                }
                let parts: Option<Vec<String>> =
                    ps.iter().map(|a| pattern(em, &a.value, cx, m)).collect();
                return Some(format!("({})", parts?.join(" , ")));
            }
            let name = em.refer(c, m);
            let sig = em.sig(c)?;
            let mut parts = vec![name];
            for (k, a) in ps.iter().enumerate() {
                let b = sig.binders.get(npars + k);
                match b.map(|b| &b.slot) {
                    // a hidden field: antt determines a dotted one; with Agda's forcing analysis
                    // off, a match on a hidden field that an index determines stays at the field
                    // as a constructor pattern (the same arm stands in 'lhs' and, for the cases
                    // of an inline pattern-matching λ, in term.rs)
                    Some(Slot::Implicit) => match &a.value {
                        Pattern::Var(_) | Pattern::Con(..) => parts.push(antt::braced(&format!(
                            "{} = {}",
                            imp_name(&b.unwrap().name),
                            pattern(em, &a.value, cx, m)?
                        ))),
                        Pattern::Dot(_) => {}
                        _ => return None,
                    },
                    Some(Slot::Dropped) | Some(Slot::Level) => {}
                    _ => parts.push(pattern(em, &a.value, cx, m)?),
                }
            }
            if parts.len() == 1 {
                parts.pop().unwrap()
            } else {
                format!("({})", parts.join(" "))
            }
        }
    })
}

/// The left-hand side "f {x = v} p q" of a clause, or None if a pattern has no antt form.
/// 'from' > 0 leaves the first patterns unprinted (a copattern definition's field rendered as
/// its own where-bound function: the prefix and the projection are the enclosing definition's).
fn lhs(
    em: &Emitter<'_>,
    local: &str,
    sig: &Sig,
    cl: &Clause,
    from: usize,
    upto: usize,
    cx: &Cx,
    m: &str,
) -> Option<String> {
    let mut parts = vec![local.to_string()];
    for (k, p) in cl.pats.iter().take(upto).enumerate().skip(from) {
        match sig.binders.get(k) {
            Some(b) => match b.slot {
                Slot::Level | Slot::Dropped => {}
                Slot::Implicit => match &p.value {
                    Pattern::Var(_) | Pattern::Con(..) => {
                        parts.push(antt::braced(&format!(
                            "{} = {}",
                            imp_name(&b.name),
                            pattern(em, &p.value, cx, m)?
                        )));
                    }
                    Pattern::Dot(_) => {}
                    _ => return None,
                },
                Slot::Explicit => parts.push(pattern(em, &p.value, cx, m)?),
            },
            // beyond the Π-spine the type is a definition that unfolds to Πs; antt has no
            // implicit binders there, so every position is explicit
            None => parts.push(pattern(em, &p.value, cx, m)?),
        }
    }
    Some(parts.join(" "))
}

fn has_interval_pattern(cl: &Clause) -> bool {
    fn go(p: &Pattern) -> bool {
        match p {
            Pattern::Con(c, ps) => {
                c.is(super::cubical::I0)
                    || c.is(super::cubical::I1)
                    || ps.iter().any(|a| go(&a.value))
            }
            _ => false,
        }
    }
    cl.pats.iter().any(|p| go(&p.value))
}

/// The clauses of a function as antt text: (declarations to put BEFORE the function's own
/// signature — a helper the translation needs —, the clause lines after it).
fn function_body(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> (String, String) {
    if let Some(split) = sigma_split(em, q, local, sig, clauses, taboo, m) {
        return split;
    }
    if let Some(pw) = pointwise_split(em, q, local, sig, clauses, taboo, m) {
        return pw;
    }
    (
        String::new(),
        function_clauses(em, q, local, sig, clauses, taboo, None, m),
    )
}

/// The trigger of the one-'elim' rewrite for a RECURSIVE function over a type with an infinitary
/// field (function_clauses): some clause matches a constructor of such a type and calls the
/// function, and no clause matches a constructor of an INDEXED such type (the rewrite's
/// one-binder motive does not bind indices, so antt would refuse it).
fn one_elim_over_infinitary(em: &Emitter<'_>, q: &QName, clauses: &[Clause]) -> bool {
    let indexed = |k: &QName| {
        em.ctors.get(k).is_some_and(|(owner, _)| {
            em.entry(owner)
                .is_some_and(|e| super::pi_arity(&e.ty) > em.uniform_pars(owner))
        })
    };
    !clauses.iter().any(|c| {
        c.pats.iter().any(
            |p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k) && indexed(k)),
        )
    }) && clauses.iter().any(|c| {
        c.pats
            .iter()
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k)))
            && c.body.as_ref().is_some_and(|b| super::term_mentions(b, q))
    })
}

/// Are these clauses printed some other way than as clauses: through a split helper, or as the one
/// 'elim' of a truncation type? (Not the one-'elim' rewrite over an infinitary type:
/// function_clauses asks one_elim_over_infinitary for that.)
pub(super) fn not_printed_as_clauses(em: &Emitter<'_>, clauses: &[Clause]) -> bool {
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
        match p {
            Pattern::Var(_) => false,
            Pattern::Con(c, ps) if is_sigma_con(c) => {
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
            }
            _ => true,
        }
    }
    // it splits inside a Σ pattern: a split helper
    let splits_inside = clauses.iter().any(|c| {
        c.pats.iter().any(|p| {
            matches!(&p.value, Pattern::Con(k, ps) if is_sigma_con(k) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
        })
    });
    // it matches on a truncation constructor: one 'elim'
    let squashed = clauses.iter().any(|c| {
        c.pats
            .iter()
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
    });
    splits_inside || squashed
}

/// A function into a path of functions whose clauses bind the path's dimension and then
/// split an argument of those functions — 'suspFunComp f g i north = …', Agda's pointwise
/// funExt by pattern matching: antt takes no dimension as a clause pattern (the boundary of a
/// case is checked per clause, under 'λ i.' on its right), and with the split argument bound
/// after the dimension the clauses cannot be written that way; stated pointwise they can:
/// a private helper 'f-pointwise : Γ → (y : D) → PathP (λ i. E y) (u y) (v y)' takes the
/// functions' arguments before the dimension, its clauses are f's with the dimension moved
/// last (so it lands on the right of each case, where its boundary computes), and
/// 'f x̄ = λ i y. f-pointwise x̄ y i' — whose own boundary holds by the helper's type ('p i0'
/// is u y by typing). Returns the helper's text and f's one clause. Only when: every
/// clause binds the same leading variables (the telescope's outermost entries, in order) for
/// exactly f's Π-spine, then one dimension, then the same number k ≥ 1 of further patterns;
/// f's type there is '_≡_'/PathP over a k-fold Π whose domains do not mention the dimension;
/// the universe level of the pointwise codomain can be read off syntactically (level_of);
/// the helper's k new binders come out explicit, its name is free and its printed signature
/// has no placeholder; and f has no plan (unlift.rs).
fn pointwise_split(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> Option<(String, String)> {
    use super::cubical::vis;
    use crate::syntax::{Arg, ArgInfo, Visibility};
    // (unlift::Plan) the clauses of a function with a plan are not rearranged
    if em.plans.borrow().contains_key(q) {
        return None;
    }
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let c0 = *live.first()?;
    let p = sig.binders.len();
    let k = c0.pats.len().checked_sub(p + 1)?;
    if k == 0 || clauses.iter().any(|c| c.pats.len() != p + 1 + k) {
        return None;
    }
    // the leading variables: the telescope's first p entries in order, in every clause; then a
    // dimension; then, somewhere, a constructor
    for c in clauses {
        let n = c.tel.len();
        let prefix_ok = c.pats[..p]
            .iter()
            .enumerate()
            .all(|(j, a)| matches!(a.value, Pattern::Var(v) if n > v && n - 1 - v == j));
        let dim_ok = matches!(c.pats[p].value, Pattern::Var(v) if n > v && is_def(&c.tel[n - 1 - v].ty, INTERVAL));
        if !prefix_ok || !dim_ok {
            return None;
        }
    }
    if !live.iter().any(|c| {
        c.pats[p + 1..]
            .iter()
            .any(|a| matches!(a.value, Pattern::Con(..) | Pattern::Lit(_)))
    }) {
        return None;
    }
    // f's type: p Πs, then the path type (sig is sig::compute of this type — function_body's
    // recursion hands helpers their own sig but f's q, and then the spine runs out of Πs before
    // p and nothing is split, silently)
    let fty = em.entry(q)?.ty.clone();
    let mut doms: Vec<Rc<Term>> = Vec::new(); // binder types passed, outermost first
    let mut cur = fty.clone();
    for _ in 0..p {
        let Term::Pi(a, _, b) = &*cur else {
            return None;
        };
        doms.push(a.value.clone());
        cur = b.clone();
    }
    let find = |t: &str| em.lib.order.iter().find(|x| x.is(t)).cloned();
    // (path head, level, the functions' type as a line 'λ i. (ȳ : D̄) → E', u, v)
    let Term::Def(ph, pargs) = &*cur else {
        return None;
    };
    let (lam_line, u, v) = if (ph.is(PATH_EQ) || ph.is(CORE_PATH)) && pargs.len() == 4 {
        // A under Γ: as a line, under Γ,i
        (
            Rc::new(db::shift(&pargs[1].value, 1, 0)),
            pargs[2].value.clone(),
            pargs[3].value.clone(),
        )
    } else if (ph.is(PATHP) || ph.is(CORE_PATHP)) && pargs.len() == 4 {
        let Term::Lam(_, _, body) = &*pargs[1].value else {
            return None;
        };
        (body.clone(), pargs[2].value.clone(), pargs[3].value.clone())
    } else {
        return None;
    };
    // peel k Πs of the line (under Γ, i): domains must not mention i
    let mut ydoms: Vec<(ArgInfo, String, Rc<Term>)> = Vec::new(); // under Γ, ȳ<j (i removed)
    let mut e = lam_line.clone(); // under Γ, i, ȳ<j
    for j in 0..k {
        let Term::Pi(a, x, b) = &*e else {
            return None;
        };
        // i sits at index j here
        if a.value.mentions(j) {
            return None;
        }
        let d = Rc::new(db::subst(&a.value, j, &[Rc::new(Term::Unknown)]));
        let name = if x == "_" || x.is_empty() {
            format!("y{}", crate::names::subscript(j + 1))
        } else {
            x.clone()
        };
        ydoms.push((a.info, name, d));
        e = b.clone();
    }
    // E under Γ, i, ȳ  ↦  E' under Γ, ȳ, i (the dimension innermost)
    let e2 = dim_innermost(&e, k);
    // the level of E' (under Γ, ȳ, i — must not mention i)
    let mut env: Vec<Rc<Term>> = doms.clone();
    env.extend(ydoms.iter().map(|(_, _, d)| d.clone()));
    env.push(Rc::new(Term::Def(find(INTERVAL)?, vec![])));
    let lv = level_of(em, &e2, &env)?;
    if lv.mentions(0) {
        return None;
    }
    let lv = db::subst(&lv, 0, &[Rc::new(Term::Unknown)]);
    // u ȳ, v ȳ under Γ, ȳ
    let yvars: Vec<Arg<Rc<Term>>> = (0..k)
        .map(|j| Arg {
            info: ydoms[j].0,
            value: Rc::new(Term::Var(k - 1 - j, vec![])),
        })
        .collect();
    let at_y = |t: &Rc<Term>| Rc::new(db::apply(&db::shift(t, k as isize, 0), &yvars));
    let pathp = find(PATHP).or_else(|| find(CORE_PATHP))?;
    let hidden = ArgInfo {
        visibility: Visibility::Hidden,
        relevant: true,
        omega: true,
    };
    let core = Rc::new(Term::Def(
        pathp,
        vec![
            Arg {
                info: hidden,
                value: Rc::new(lv),
            },
            vis(Rc::new(Term::Lam(
                Visibility::Visible,
                "i".into(),
                Rc::new(e2),
            ))),
            vis(at_y(&u)),
            vis(at_y(&v)),
        ],
    ));
    // the helper's type: Γ's Πs, ȳ's Πs, the pointwise path
    let mut hty = core;
    for (info, name, d) in ydoms.iter().rev() {
        hty = Rc::new(Term::Pi(
            Arg {
                info: *info,
                value: d.clone(),
            },
            name.clone(),
            hty,
        ));
    }
    {
        let mut cur = &fty;
        let mut spine: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
        for _ in 0..p {
            let Term::Pi(a, x, b) = &**cur else {
                return None;
            };
            spine.push((a.clone(), x.clone()));
            cur = b;
        }
        for (a, x) in spine.into_iter().rev() {
            hty = Rc::new(Term::Pi(a, x, hty));
        }
    }
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    if hsig.binders.len() != p + k {
        return None;
    }
    // the wrapper binds ȳ in a λ: only explicit ones have a spelling there
    if hsig.binders[p..].iter().any(|b| b.slot != Slot::Explicit) {
        return None;
    }
    // (taken before the helper is named, so that giving the helper up below takes its name
    // back too)
    let snap = em.snapshot();
    // the helper's name, primed until it is free (Emitter::invent)
    let helper = em.invent(Emitter::primed(&format!("{local}-pointwise")), taboo, true);
    let nlev = hsig.binders[..p]
        .iter()
        .filter(|b| b.slot == Slot::Level)
        .count();
    // the helper's clauses: f's with the dimension pattern last, and f's own calls past the
    // dimension redirected to the helper (a marked Meta, rendered as the name applied: fold.rs)
    let mark = format!("{}{nlev}:{helper}", super::fold::MARK);
    let keep: Vec<Keep> = hsig.binders[..p]
        .iter()
        .map(|b| match b.slot {
            Slot::Level => Keep::Level,
            Slot::Explicit => Keep::Arg,
            _ => Keep::No,
        })
        .collect();
    #[derive(PartialEq, Clone, Copy)]
    enum Keep {
        Level,
        Arg,
        No,
    }
    fn redirect(t: &Term, q: &QName, p: usize, k: usize, mark: &str, keep: &[Keep]) -> Term {
        let go = |x: &Rc<Term>| Rc::new(redirect(x, q, p, k, mark, keep));
        let go_args = |a: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
            a.iter()
                .map(|x| Arg {
                    info: x.info,
                    value: go(&x.value),
                })
                .collect()
        };
        match t {
            Term::Def(f, args) if f == q && args.len() >= p + 1 + k => {
                let args = go_args(args);
                // levels first (Agda interleaves them with the binders they generalize; a
                // marked Meta wants them leading), then the explicit prefix arguments — the
                // helper's implicit (and IsOne) ones are left unwritten, since a marked Meta's
                // arguments print positionally and antt infers those
                let mut re: Vec<Arg<Rc<Term>>> = args[..p]
                    .iter()
                    .zip(keep)
                    .filter(|(_, k)| **k == Keep::Level)
                    .chain(args[..p].iter().zip(keep).filter(|(_, k)| **k == Keep::Arg))
                    .map(|(a, _)| a.clone())
                    .collect();
                re.extend(args[p + 1..p + 1 + k].iter().cloned());
                re.push(args[p].clone());
                re.extend(args[p + 1 + k..].iter().cloned());
                Term::Meta(mark.to_string(), re)
            }
            Term::Var(i, a) => Term::Var(*i, go_args(a)),
            Term::Con(c, a) => Term::Con(c.clone(), go_args(a)),
            Term::Def(f, a) => Term::Def(f.clone(), go_args(a)),
            Term::Meta(s, a) => Term::Meta(s.clone(), go_args(a)),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), go(b)),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: go(&a.value),
                },
                x.clone(),
                go(b),
            ),
            Term::PatLam(cs, a) => Term::PatLam(
                cs.iter()
                    .map(|c| Clause {
                        tel: c
                            .tel
                            .iter()
                            .map(|b| crate::syntax::Binder {
                                name: b.name.clone(),
                                ty: go(&b.ty),
                            })
                            .collect(),
                        pats: c.pats.clone(),
                        body: c.body.as_ref().map(go),
                    })
                    .collect(),
                go_args(a),
            ),
            Term::Sort(crate::syntax::Sort::Set(l)) => Term::Sort(crate::syntax::Sort::Set(go(l))),
            Term::Sort(crate::syntax::Sort::Prop(l)) => {
                Term::Sort(crate::syntax::Sort::Prop(go(l)))
            }
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::Unknown => Term::Unknown,
        }
    }
    let hclauses: Vec<Clause> = clauses
        .iter()
        .map(|c| {
            let mut pats = c.pats.clone();
            let dim = pats.remove(p);
            // (an absurd clause's trailing dimension is cut where the live clauses' moves
            // right: function_clauses pads and cuts absurd clauses to the printed arity)
            pats.push(dim);
            Clause {
                tel: c.tel.clone(),
                pats,
                body: c
                    .body
                    .as_ref()
                    .map(|b| Rc::new(redirect(b, q, p, k, &mark, &keep))),
            }
        })
        .collect();
    let mut taboo2 = taboo.clone();
    taboo2.insert(helper.clone());
    let mut hcx = Cx::new(taboo2.clone());
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    if hhead
        .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
        .any(|w| w == "_")
    {
        // a placeholder in a stated signature is nothing antt would solve (and what rendering
        // it recorded is taken back)
        em.restore(&snap);
        return None;
    }
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    // the wrapper: f x̄ = λ i ȳ. helper x̄ ȳ i
    let mut wcx = Cx::new(taboo2);
    let (levels, _, mut names) = em.open_sig(sig, p, &mut wcx, m);
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let mut lhs = vec![local.to_string()];
    for (j, bj) in sig.binders.iter().enumerate() {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
            }
            Slot::Explicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(names[j].clone())
            }
        }
    }
    let i = wcx.bind("i", LocalKind::Dim);
    let ys: Vec<String> = ydoms
        .iter()
        .map(|(_, n, _)| wcx.bind(n, LocalKind::Term(None)))
        .collect();
    let mut call = vec![helper.clone()];
    if !levels.is_empty() {
        call.push(antt::braced(&levels.join(", ")));
    }
    for (j, bj) in hsig.binders.iter().enumerate().take(p) {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => call.push(antt::braced(&format!(
                "{} = {}",
                imp_name(&bj.name),
                names[j]
            ))),
            Slot::Explicit => call.push(names[j].clone()),
        }
    }
    call.extend(ys.iter().cloned());
    call.push(i.clone());
    let binders: Vec<String> = std::iter::once(i).chain(ys).collect();
    em.fired("pointwise");
    Some((
        format!("{hpre}{hhead}\n{hbody}\n\n"),
        format!(
            "{} = λ {}. {}",
            lhs.join(" "),
            binders.join(" "),
            call.join(" ")
        ),
    ))
}

/// A term under (Γ, i, y₁…y_k) re-indexed to (Γ, y₁…y_k, i): the dimension, at index k, moves
/// innermost (index 0) and each y moves out by one.
fn dim_innermost(e: &Term, k: usize) -> Term {
    let sigma: Vec<Rc<Term>> = (0..k)
        .map(|j| Rc::new(Term::Var(j + 1, vec![])))
        .chain(std::iter::once(Rc::new(Term::Var(0, vec![]))))
        .collect();
    db::subst(&db::shift(e, (k + 1) as isize, k + 1), 0, &sigma)
}

/// The universe level of a type, read off its syntax: a sort's successor, a Π's maximum, a
/// defined or variable head's declared target sort at its arguments. 'env': the types of the
/// variables in scope, outermost first. None where that does not reach a sort.
fn level_of(em: &Emitter<'_>, t: &Term, env: &[Rc<Term>]) -> Option<Term> {
    let find = |n: &str| em.lib.order.iter().find(|x| x.is(n)).cloned();
    let vis = super::cubical::vis;
    // a sort's own level as a term ('Set ℓ' → ℓ, 'Set₂' → lsuc (lsuc lzero))
    let sort_level = |s: &crate::syntax::Sort| -> Option<Term> {
        match s {
            crate::syntax::Sort::Set(l) => Some((**l).clone()),
            crate::syntax::Sort::Lit(n) => {
                let mut l = Term::Def(find(super::term::LZERO)?, vec![]);
                for _ in 0..*n {
                    l = Term::Def(find(super::term::LSUC)?, vec![vis(Rc::new(l))]);
                }
                Some(l)
            }
            _ => None,
        }
    };
    // the sort a Π-type ends in, at the given arguments
    let target = |ty: &Rc<Term>, args: &[crate::syntax::Arg<Rc<Term>>]| -> Option<Term> {
        let mut cur = ty.clone();
        let mut taken: Vec<Rc<Term>> = Vec::new();
        for a in args {
            let Term::Pi(_, _, b) = &*cur else {
                return None;
            };
            taken.push(a.value.clone());
            cur = b.clone();
        }
        let Term::Sort(s) = &*cur else {
            return None;
        };
        let l = sort_level(s)?;
        let sigma: Vec<Rc<Term>> = taken.into_iter().rev().collect();
        Some(db::subst(&l, 0, &sigma))
    };
    match t {
        Term::Sort(s) => Some(Term::Def(
            find(super::term::LSUC)?,
            vec![vis(Rc::new(sort_level(s)?))],
        )),
        Term::Pi(a, _, b) => {
            let la = level_of(em, &a.value, env)?;
            let mut env2 = env.to_vec();
            env2.push(a.value.clone());
            let lb = level_of(em, b, &env2)?;
            if lb.mentions(0) {
                return None;
            }
            let lb = db::subst(&lb, 0, &[Rc::new(Term::Unknown)]);
            Some(Term::Def(
                find(super::term::LMAX)?,
                vec![vis(Rc::new(la)), vis(Rc::new(lb))],
            ))
        }
        Term::Def(d, args) => target(&em.entry(d)?.ty, args),
        Term::Var(v, args) => {
            let ty = env.get(env.len().checked_sub(1 + v)?)?;
            // the variable's type, as seen from here
            target(&Rc::new(db::shift(ty, (v + 1) as isize, 0)), args)
        }
        _ => None,
    }
}

/// A function one of whose arguments, of a Σ type, Agda matches by constructor patterns INSIDE
/// the pair ('c2t (base , base) = point', 'c2t (loop i , base) = line1 i' over S¹ × S¹): antt
/// binds a tuple pattern's components as variables and splits only whole arguments, so the
/// clauses move onto a helper that takes the two components as separate arguments —
///   abbrev f-split : Γ → (a : A) → (b : B a) → Δ[(a , b)] → R[(a , b)]   (no 'pub'; the clauses, with
///   that pattern replaced by its two components; a clause with a variable there gets two)
///   f : Γ → (x : Σ A B) → Δ → R
///   f γ x δ = f-split γ (x).0 (x).1 δ
/// — the same function: Σ has η, so f's every clause holds of the helper at (x.0 , x.1).
/// Nested pairs split again through the recursion into function_body. None when no argument
/// needs it, or when the argument's type does not unfold to a Σ the emitter can read (then the
/// ordinary path reports its usual hole).
fn sigma_split(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> Option<(String, String)> {
    use super::cubical::vis;
    use crate::syntax::{Arg, Binder};
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    // a component antt cannot bind in a tuple pattern: anything but a variable, a dot, or a
    // nested pair of such (tuple patterns nest)
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
        match p {
            Pattern::Var(_) | Pattern::Dot(_) => false,
            Pattern::Con(c, ps) if is_sigma_con(c) => {
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
            }
            _ => true,
        }
    }
    // the first argument position matched by a Σ pattern with a compound component
    let k = clauses.iter().find_map(|c| {
        c.pats.iter().position(|p| {
            matches!(&p.value, Pattern::Con(c, ps) if is_sigma_con(c) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
        })
    })?;
    let b = sig.binders.get(k)?;
    if b.slot != Slot::Explicit {
        return None;
    }
    // every clause must have a Σ pattern, a variable or a dot there (an absurd or literal
    // pattern at a Σ type does not occur)
    if !clauses
        .iter()
        .all(|c| match c.pats.get(k).map(|p| &p.value) {
            Some(Pattern::Con(c, ps)) => is_sigma_con(c) && ps.len() == 2,
            Some(Pattern::Var(_) | Pattern::Dot(_)) => true,
            _ => false,
        })
    {
        return None;
    }
    let (fst_ty, snd_fam) = sigma_components(em, &b.ty)?;
    // 'x' at de Bruijn index d becomes the pair (d+1 , d) of two new variables: a term under
    // it has the variables past d moved up one and x itself replaced
    let sigma_con = em.sigma_con()?;
    // (a constructor term carries its type's parameters first, unknown, as Agda's do)
    let npars = em.ctors.get(&sigma_con).map_or(0, |(_, n)| *n);
    let split_var = |t: &Term, d: usize| -> Term {
        let v = |i| vis(Rc::new(Term::Var(i, Vec::new())));
        let mut cargs: Vec<_> = (0..npars)
            .map(|_| crate::syntax::Arg {
                info: crate::syntax::ArgInfo {
                    visibility: crate::syntax::Visibility::Hidden,
                    relevant: true,
                    omega: true,
                },
                value: Rc::new(Term::Unknown),
            })
            .collect();
        cargs.extend([v(1), v(0)]);
        let pair = Rc::new(Term::Con(sigma_con.clone(), cargs));
        db::subst(&db::shift(t, 2, d + 1), d, &[pair])
    };
    // the helper's signature: f's own Π type with the k-th binder replaced by two — recomputed
    // through sig::compute so that which hidden binders may stay implicit (determinedness can
    // change: '{B : A → Type} (p : Σ A B)' determines B, '(a : A) (b : B a)' does not) and the
    // no-shared-implicit-name rule are decided exactly as for any signature. (The wrapper is
    // checked at f's own independently translated type, so a helper whose type came out wrong
    // could never make f say something else — it would fail conversion there.)
    let fam_at = |fam: &Rc<Term>| -> Term {
        match &**fam {
            Term::Lam(_, _, body) => (**body).clone(),
            other => db::apply(
                &db::shift(other, 1, 0),
                &[vis(Rc::new(Term::Var(0, Vec::new())))],
            ),
        }
    };
    let snd_ty = fam_at(&snd_fam);
    // names for the two components, fresh against every binder of the signature
    let taken: HashSet<String> = sig
        .binders
        .iter()
        .flat_map(|b| [b.name.clone(), imp_name(&b.name)])
        .collect();
    let fresh_in = |base: &str, taken: &HashSet<String>| {
        let mut s = base.to_string();
        while taken.contains(&s) {
            s.push('\'');
        }
        s
    };
    let base = if b.name == "_" || b.name.is_empty() {
        "x".to_string()
    } else {
        b.name.clone()
    };
    let an = fresh_in(&format!("{base}₁"), &taken);
    let mut taken2 = taken.clone();
    taken2.insert(an.clone());
    let bn = fresh_in(&format!("{base}₂"), &taken2);
    let n = sig.binders.len();
    let hty: Rc<Term> = {
        // rebuild the Π-spine: walk k binders of f's type, replace the next, split the rest
        let fty = em.entry(q)?.ty.clone();
        fn rebuild(
            t: &Rc<Term>,
            k: usize,
            a_ty: &Rc<Term>,
            b_ty: &Term,
            an: &str,
            bn: &str,
            split_var: &dyn Fn(&Term, usize) -> Term,
        ) -> Option<Rc<Term>> {
            let Term::Pi(a, x, body) = &**t else {
                return None;
            };
            if k == 0 {
                let inner = Term::Pi(
                    vis(Rc::new(b_ty.clone())),
                    bn.to_string(),
                    Rc::new(split_var(body, 0)),
                );
                return Some(Rc::new(Term::Pi(
                    vis(a_ty.clone()),
                    an.to_string(),
                    Rc::new(inner),
                )));
            }
            let body2 = rebuild(body, k - 1, a_ty, b_ty, an, bn, split_var)?;
            Some(Rc::new(Term::Pi(a.clone(), x.clone(), body2)))
        }
        rebuild(&fty, k, &fst_ty, &snd_ty, &an, &bn, &split_var)?
    };
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    if hsig.binders.len() != n + 1 {
        return None;
    }
    // the helper's clauses
    let mut hclauses: Vec<Clause> = Vec::new();
    for cl in clauses {
        let mut c = cl.clone();
        match c.pats[k].value.clone() {
            Pattern::Con(_, ps) => {
                c.pats.splice(k..k + 1, ps);
            }
            Pattern::Dot(e) => {
                // .e at a pair is .(fst e) .(snd e)
                let info = c.pats[k].info;
                let proj = |i: usize| -> Option<Arg<Pattern>> {
                    let f = em
                        .fields
                        .iter()
                        .find(|(_, fi)| em.is_sigma(&fi.record) && fi.index == i)
                        .map(|(f, _)| f.clone())?;
                    let mut pargs: Vec<_> = (0..npars)
                        .map(|_| Arg {
                            info: crate::syntax::ArgInfo {
                                visibility: crate::syntax::Visibility::Hidden,
                                relevant: true,
                                omega: true,
                            },
                            value: Rc::new(Term::Unknown),
                        })
                        .collect();
                    pargs.push(vis(e.clone()));
                    Some(Arg {
                        info,
                        value: Pattern::Dot(Rc::new(Term::Def(f, pargs))),
                    })
                };
                c.pats.splice(k..k + 1, [proj(0)?, proj(1)?]);
            }
            Pattern::Var(x) => {
                let tn = c.tel.len();
                let pos = tn.checked_sub(1 + x)?; // telescope position of x
                // two binders in place of one; later entries' types and the body see the pair
                let bx = c.tel[pos].clone();
                let mut tel: Vec<Binder> = c.tel[..pos].to_vec();
                // the components' types, as for the signature (unknown when the telescope's
                // type does not unfold to a Σ the emitter can read)
                let (t1, t2) = match sigma_components(em, &bx.ty) {
                    Some((a_ty, fam)) => (a_ty, Rc::new(fam_at(&fam))),
                    None => (Rc::new(Term::Unknown), Rc::new(Term::Unknown)),
                };
                tel.push(Binder {
                    name: format!("{}₁", bx.name),
                    ty: t1,
                });
                tel.push(Binder {
                    name: format!("{}₂", bx.name),
                    ty: t2,
                });
                for (s, bs) in c.tel.iter().enumerate().skip(pos + 1) {
                    tel.push(Binder {
                        name: bs.name.clone(),
                        ty: Rc::new(split_var(&bs.ty, s - 1 - pos)),
                    });
                }
                c.tel = tel;
                // patterns: x ↦ (x+1, x); variables bound earlier than x (larger index) shift
                fn renumber(p: &Pattern, x: usize) -> Pattern {
                    match p {
                        Pattern::Var(y) if *y > x => Pattern::Var(y + 1),
                        Pattern::Absurd(y) if *y > x => Pattern::Absurd(y + 1),
                        Pattern::Con(c, ps) => Pattern::Con(
                            c.clone(),
                            ps.iter()
                                .map(|a| Arg {
                                    info: a.info,
                                    value: renumber(&a.value, x),
                                })
                                .collect(),
                        ),
                        other => other.clone(),
                    }
                }
                let mut pats: Vec<Arg<Pattern>> = Vec::new();
                for (j, p) in c.pats.iter().enumerate() {
                    if j == k {
                        pats.push(Arg {
                            info: p.info,
                            value: Pattern::Var(x + 1),
                        });
                        pats.push(Arg {
                            info: p.info,
                            value: Pattern::Var(x),
                        });
                    } else {
                        pats.push(Arg {
                            info: p.info,
                            value: renumber(&p.value, x),
                        });
                    }
                }
                // dot patterns' terms live in the clause context too (nested ones included)
                fn map_dots(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
                    match p {
                        Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
                        Pattern::Con(c, ps) => Pattern::Con(
                            c.clone(),
                            ps.iter()
                                .map(|a| Arg {
                                    info: a.info,
                                    value: map_dots(&a.value, f),
                                })
                                .collect(),
                        ),
                        other => other.clone(),
                    }
                }
                for p in pats.iter_mut() {
                    p.value = map_dots(&p.value, &|t| split_var(t, x));
                }
                c.pats = pats;
                c.body = c.body.as_ref().map(|body| Rc::new(split_var(body, x)));
            }
            _ => return None,
        }
        hclauses.push(c);
    }
    let helper = em.invent(Emitter::primed(&format!("{local}-split")), taboo, true);
    // the helper is a local of this module too: no binder may capture it
    let mut taboo2 = taboo.clone();
    taboo2.insert(helper.clone());
    let mut hcx = Cx::new(taboo2.clone());
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    // the wrapper clause: every binder a variable, the Σ one passed as its two projections
    let mut wcx = Cx::new(taboo2);
    let (levels, _, mut names) = em.open_sig(sig, n, &mut wcx, m);
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let mut lhs = vec![local.to_string()];
    for (j, bj) in sig.binders.iter().enumerate() {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
            }
            Slot::Explicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(names[j].clone())
            }
        }
    }
    // the call follows the HELPER's slots (an implicit of f may have become explicit there);
    // helper binder h corresponds to f's binder j: h < k ↦ j = h, h ∈ {k, k+1} ↦ x's two
    // projections, h > k+1 ↦ j = h − 1
    let mut rhs = vec![helper.clone()];
    if !levels.is_empty() {
        rhs.push(antt::braced(&levels.join(", ")));
    }
    for (h, bh) in hsig.binders.iter().enumerate() {
        let value = if h == k {
            format!("({}).0", names[k])
        } else if h == k + 1 {
            format!("({}).1", names[k])
        } else {
            names[if h < k { h } else { h - 1 }].clone()
        };
        match bh.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => rhs.push(antt::braced(&format!("{} = {value}", imp_name(&bh.name)))),
            Slot::Explicit => rhs.push(value),
        }
    }
    em.fired("split");
    Some((
        format!(
            "{hpre}{hhead}
{hbody}

"
        ),
        format!("{} = {}", lhs.join(" "), rhs.join(" ")),
    ))
}

/// A type read as 'Σ A B': the builtin Σ applied, possibly behind definitions that unfold to it
/// by one all-variable clause ('A × B = Σ A (λ _ → B)'). (first component's type, the family)
fn sigma_components(em: &Emitter<'_>, ty: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
    let mut t = ty.clone();
    for _ in 0..4 {
        match &*t {
            Term::Def(f, args) if em.is_sigma(f) => {
                // Σ {ℓ} {ℓ'} A B — the last two arguments
                if args.len() >= 2 {
                    return Some((
                        args[args.len() - 2].value.clone(),
                        args[args.len() - 1].value.clone(),
                    ));
                }
                return None;
            }
            Term::Def(f, args) => t = Rc::new(em.unfold_once(f, args)?),
            _ => return None,
        }
    }
    None
}

/// What an absurd pattern eliminates. Agda accepts `()` wherever its emptiness check, which
/// η-expands record types, finds a type with no constructor: at `⊥* = Lift ⊥`, at
/// `Bool→Type* false`, at `Σ ⊥ B`. antt's `elim e [ ]` asks that `e` ITSELF have a data
/// type with no constructors — it unfolds definitions on the way to the type but does not look
/// inside a record — so the faithful spelling of `()` at a record around an empty type is the
/// projection to the empty field, `elim x.lower [ ]`. This reads that projection path off
/// the absurd binder's Agda type: through a record's fields in order (the first field whose type,
/// with the record value unknown, resolves to an empty data type), through definitions
/// by one δ-step of an all-variable clause or by first-order matching of constructor arguments
/// (`Bool→Type* false` is `Lift ⊥` by Bool→Type*'s second clause). An empty path — also the
/// answer when nothing resolves — is plain `elim x [ ]`, right whenever antt itself reaches a
/// data type; what antt then makes of the coverage is antt's business, not decided here.
pub(super) fn absurd_scrutinee(em: &Emitter<'_>, var: &str, ty: &Term) -> String {
    projected(
        var,
        absurd_path(em, ty).iter().map(|(_, f)| em.field_local(f)),
    )
}

/// An absurd clause's prefix pattern 'pa' against a live clause's 'pl' at the same position:
/// where 'pa' has '()', name what 'pl' binds there — a variable (projected to its empty
/// component by absurd_path), or a record pattern whose sub-pattern at the empty component is
/// taken instead (recursively). The result is the text 'elim … [ ]' eliminates; None when the
/// live pattern there is neither.
fn absurd_against_live(
    em: &Emitter<'_>,
    pa: &Pattern,
    pl: &Pattern,
    ca: &Clause,
    n: usize,
    cx_live: &Cx,
    found: &mut Option<String>,
) {
    if found.is_some() {
        return;
    }
    match (pa, pl) {
        (Pattern::Absurd(x), _) if *x < n => {
            let ty = &ca.tel[n - 1 - *x].ty;
            let mut path = absurd_path(em, ty);
            let mut live = pl;
            // descend through record patterns of the live clause along the path
            loop {
                match live {
                    Pattern::Var(v) => {
                        if let Some(l) = cx_live.lookup(*v) {
                            *found = Some(projected(
                                &l.name,
                                path.iter().map(|(_, f)| em.field_local(f)),
                            ));
                        }
                        return;
                    }
                    Pattern::Con(_, ps) if !path.is_empty() => {
                        let (r, f) = &path[0];
                        let Some(rec) = em.records.get(r) else { return };
                        let Some(idx) = rec.fields.iter().position(|g| g == f) else {
                            return;
                        };
                        // the constructor pattern's arguments are the fields in order (record
                        // constructor patterns carry no parameters); a pattern with another
                        // arity is not this record's constructor
                        if ps.len() != rec.fields.len() {
                            return;
                        }
                        let Some(sub) = ps.get(idx) else { return };
                        live = &sub.value;
                        path.remove(0);
                    }
                    _ => return,
                }
            }
        }
        (Pattern::Con(c, pas), Pattern::Con(d, pls)) if c == d => {
            for (a, l) in pas.iter().zip(pls) {
                absurd_against_live(em, &a.value, &l.value, ca, n, cx_live, found);
            }
        }
        _ => {}
    }
}

/// '(x).f.g' for a variable and a projection path; the bare variable for an empty path.
fn projected(var: &str, path: impl Iterator<Item = String>) -> String {
    let fields: Vec<String> = path.collect();
    if fields.is_empty() {
        return var.to_string();
    }
    format!("({var}).{}", fields.join("."))
}

/// The projection path (record, field)… from a type to an empty data type inside it (see
/// absurd_scrutinee); empty when the type itself resolves to an empty data type or to nothing.
pub(super) fn absurd_path(em: &Emitter<'_>, ty: &Term) -> Vec<(QName, QName)> {
    fn path(em: &Emitter<'_>, ty: &Term, fuel: usize) -> Option<Vec<(QName, QName)>> {
        if fuel == 0 {
            return None;
        }
        let Term::Def(d, args) = ty else {
            return None;
        };
        match &em.entry(d)?.defn {
            Defn::Data { cons, .. } => cons.is_empty().then(Vec::new),
            Defn::Record { .. } => {
                let rec = em.records.get(d)?;
                if args.len() != rec.npars {
                    return None;
                }
                for f in &rec.fields {
                    // the projection's type: {p̄ : P̄} → (r : R p̄) → F — instantiate the
                    // parameters, and the record value r by an unknown: a later field's type
                    // over an earlier one ('Fin zero' is Σ ℕ (λ m → m <ᵗ zero), whose second
                    // field's type is ⊥ whatever the first is) still resolves when its
                    // emptiness does not depend on r, and fails to resolve (no path) when it does
                    let mut t: Rc<Term> = em.entry(f)?.ty.clone();
                    for a in args {
                        let Term::Pi(_, _, b) = &*t else { return None };
                        t = Rc::new(db::inst(b, &a.value));
                    }
                    let Term::Pi(_, _, b) = &*t else { return None };
                    let fty = db::inst(b, &Rc::new(Term::Unknown));
                    if let Some(mut p) = path(em, &fty, fuel - 1) {
                        p.insert(0, (d.clone(), f.clone()));
                        return Some(p);
                    }
                }
                None
            }
            Defn::Function(_) => {
                let t = em
                    .unfold_once(d, args)
                    .or_else(|| em.unfold_match(d, args))?;
                path(em, &t, fuel - 1)
            }
            _ => None,
        }
    }
    path(em, ty, 16).unwrap_or_default()
}

/// 'pre' = Some((p, names)): the clauses are one FIELD's of a copattern definition, rendered as
/// a where-bound function (copattern_body): positions < p are the enclosing definition's prefix,
/// whose variables take 'names' and are not printed, position p is the projection, and 'sig'
/// is the enclosing signature's binders up to p, a placeholder, then the field type's binders.
fn function_clauses(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    pre: Option<(usize, &[String])>,
    m: &str,
) -> String {
    // Agda stores 'λ e → f w e' as 'f w', a call short of its last arguments (a section). Where
    // antt may make a function's match by index equations it takes no such call of the function,
    // so a call of 'q' that passes the matched one gets them back.
    let written_out: Vec<Clause>;
    let clauses: &[Clause] = {
        // ('f', how many arguments reach its matched one, and whether each argument its clauses
        // bind is visible or hidden, up to the declared type's binders and any projection pattern)
        let callee = |f: &QName, cs: &[Clause], binders: usize| {
            if !super::unlift::may_match_by_equations(em, f) {
                return None;
            }
            let k = super::unlift::root_split(em, cs)?;
            let c = cs
                .iter()
                .filter(|c| c.body.is_some())
                .min_by_key(|c| c.pats.len())?;
            let infos: Vec<crate::syntax::ArgInfo> = c
                .pats
                .iter()
                .take(binders)
                .take_while(|a| !matches!(a.value, Pattern::Proj(_)))
                .map(|a| a.info)
                .collect();
            Some((f.clone(), k + 1, infos))
        };
        let callees: Vec<_> = callee(q, clauses, sig.binders.len()).into_iter().collect();
        let out: Vec<Clause> = clauses
            .iter()
            .map(|c| {
                let mut c = c.clone();
                c.body = c.body.map(|b| {
                    Rc::new(callees.iter().fold((*b).clone(), |t, (f, from, infos)| {
                        db::eta_expand_calls(&t, f, *from, infos)
                    }))
                });
                c
            })
            .collect();
        if out.as_slice() == clauses {
            clauses
        } else {
            em.fired("written-out");
            written_out = out;
            &written_out
        }
    };
    // (cover.rs) Agda's first-match clauses as the leaves of its case tree, so that every
    // split column has a constructor in every clause and a copattern definition one prefix
    // shape per case: only for a top-level clause list (no enclosing copattern prefix) of a
    // function without a plan (unlift.rs)
    let exact;
    let clauses: &[Clause] = if pre.is_none()
        && !em.plans.borrow().contains_key(q)
        && let Some(cs) = em.exact_clauses(clauses)
    {
        // (exact_clauses answers Some only with a list that differs from Agda's own)
        em.fired("case-tree");
        exact = cs;
        &exact
    } else {
        clauses
    };
    let from = pre.map_or(0, |(p, _)| p + 1);
    // a function that matches on a hub/spoke-rewritten truncation is one 'elim' (trunc.rs)
    if pre.is_none()
        && clauses.iter().any(|c| {
            c.pats
                .iter()
                .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
        })
    {
        return match trunc_elim(em, q, local, sig, clauses, taboo, m) {
            Some(text) => text,
            None => {
                em.hole("clauses over a truncation type in a shape the hub/spoke 'elim' rewrite does not handle (one split position, variable patterns elsewhere, evidence readable off the squash clause)");
                format!("{local} = ?")
            }
        };
    }
    // and so is a RECURSIVE function that matches on an UNINDEXED type with an infinitary field
    // ('rec₊ hB g (hub f) = … rec₊ hB g (f x) …' over ∥ A ∥ₙ, hub : (S₊ n → ∥ A ∥ₙ) → ∥ A ∥ₙ):
    // the 'elim' expression names the field's hypothesis, 'hub (f → fᴰ) ↦ … fᴰ x …', and the
    // clauses become its cases (when the shape allows; otherwise the ordinary clauses). antt's
    // clause form resolves such a call itself (matches §11.8), so the form is not needed; it is
    // kept because dropping it would change the cubical port's committed modules. At an
    // indexed family the ordinary clauses are printed (one_elim_over_infinitary)
    if pre.is_none()
        && one_elim_over_infinitary(em, q, clauses)
        && let Some(text) = trunc_elim(em, q, local, sig, clauses, taboo, m)
    {
        return text;
    }
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let first_proj = |c: &Clause| {
        c.pats
            .iter()
            .skip(from)
            .position(|p| matches!(p.value, Pattern::Proj(_)))
    };
    if live.is_empty() && !clauses.iter().any(|c| first_proj(c).is_some()) {
        // only absurd clauses: bind the absurd position as a variable and eliminate it with
        // no cases (antt discharges the empty coverage itself). (Absurd clauses behind a
        // projection — 'fst isContr⊥→A ()' — go the copattern way below: one record whose
        // fields are each such an elimination.)
        // One line per clause: 'f (inl ()) ; f (inr ())' are two cases of antt's exact tree.
        // antt wants every clause to take the same arguments, and no clause with a body sets the
        // number here: it is the longest clause's, and the shorter ones are padded with
        // variables ('T-not true () ; T-not false _ ()' over a result type that is a function
        // type: the first clause is padded to the second's three patterns). Nothing is cut:
        // a clause comes out no shorter than Agda has it.
        let arity = clauses.iter().map(|c| c.pats.len()).max().unwrap_or(0);
        let mut lines: Vec<String> = Vec::new();
        for cl in clauses {
            let cl = &absurd_clause_at_arity(cl, arity);
            let cx = clause_cx_p(em, sig, cl, taboo, &[], pre).cx;
            // name the absurd pattern's variable
            let mut target: Option<String> = None;
            let n = cl.tel.len();
            for p in &cl.pats {
                visit_absurd(&p.value, &mut |x| {
                    if x < n && target.is_none() {
                        target = Some(absurd_scrutinee(
                            em,
                            &cx.locals[n - 1 - x].name,
                            &cl.tel[n - 1 - x].ty,
                        ));
                    }
                });
            }
            match (target, lhs_absurd(em, local, sig, cl, from, &cx, m)) {
