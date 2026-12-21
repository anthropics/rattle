// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Folding inline pattern-matching λs behind private definitions.
//!
//! Agda lifts every 'λ { p̄ → e }' to a top-level definition over its free variables and
//! refers to it by name; reflection hands it back as an anonymous 'pat-lam' with those
//! variables already substituted, which printed at each use is the λ over an 'elim' it
//! denotes. Where such a λ eliminates an indexed family and stands inside a type — the
//! endpoints of a 'funExt', the argument of a motive — antt elaborates, reads back and
//! kernel-checks the whole lowered eliminator at every copy. This module restores Agda's
//! sharing where the emitter knows the λ's type: the λ becomes a private top-level definition
//! printed before the declaration it serves, as Agda has it (not a where-bound one, which antt
//! elaborates as dearly as the inline λ), parameterized by the variables and levels it
//! mentions, and each occurrence, including textually identical λs Agda lifted separately, is
//! that definition applied; the types of later arguments of the same head are instantiated with
//! the definition's name, so they stay folded too. A λ keeps its definition only if it is used
//! twice (a use inside another definition's type counts); one used once, one whose type is not
//! known (not the argument of a head whose Agda type the emitter has), one in a data or record
//! declaration or under a face is printed inline.

use super::Emitter;
use super::cx::{Cx, LocalKind};
use crate::antt::{self, EArg, Ex, LamB, Lvl};
use crate::syntax::{Arg, Clause, Pattern, QName, Term, db};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// One declaration's folded λs, in printing order (each mentions only top-level names and
/// earlier entries).
#[derive(Default, Debug)]
pub struct Block {
    /// (key, name, printed text) per helper
    pub helpers: Vec<(String, String, String)>,
    /// canonical text ↦ helper name
    keys: HashMap<String, String>,
    names: Vec<String>,
    /// on a later rendering of the declaration: the keys worth a helper (None: every candidate)
    allow: Option<HashSet<String>>,
    /// names taken over from the first rendering whose text has not been rendered yet: an
    /// occurrence of unknown type may use one before the occurrence that states its type comes
    pending: HashSet<String>,
    /// clause keys shared by helpers of different types
    ambiguous: HashSet<String>,
}

/// Helper names renumbered from ₀ per base, in block order — candidates that did not earn their
/// place would otherwise leave gaps — in the helpers' own texts and in 'others' (the
/// declaration's). A helper keeps a name it already has; any other new name is skipped when
/// 'taken' says yes to it (decl::emit passes Emitter::name_taken, the names this rendering gave
/// to folded λs aside) or when the texts already use it for something else. The
/// texts are rewritten token by token; a variable's binder in them cannot be spelled like a
/// helper (names.rs sanitize_binder).
pub fn renumber(
    helpers: &mut [(String, String, String)],
    others: &mut [&mut String],
    taken: impl Fn(&str) -> bool,
) {
    let delim = |c: char| c.is_whitespace() || "(){}[],".contains(c);
    // every token of the texts that is not a helper's current name: a helper's new name must
    // not be one of them
    let names: HashSet<&str> = helpers.iter().map(|(_, name, _)| name.as_str()).collect();
    let present: HashSet<&str> = helpers
        .iter()
        .map(|(_, _, text)| text.as_str())
        .chain(others.iter().map(|o| o.as_str()))
        .flat_map(|t| t.split(delim))
        .filter(|w| !names.contains(w))
        .collect();
    let mut next: HashMap<String, usize> = HashMap::new();
    let mut map: HashMap<String, String> = HashMap::new();
    for (_, name, _) in helpers.iter() {
        let Some((base, _)) = name.rsplit_once("-λ") else {
            continue;
        };
        let k = next.entry(base.to_string()).or_default();
        let mut new = format!("{base}-λ{}", crate::names::subscript(*k));
        // a name another declaration of the module already took (two operators whose bases
        // coincide), or one the texts already use for something else, is skipped
        while (taken(&new) || present.contains(new.as_str())) && new != *name {
            *k += 1;
            new = format!("{base}-λ{}", crate::names::subscript(*k));
        }
        *k += 1;
        if new != *name {
            map.insert(name.clone(), new);
        }
    }
    if map.is_empty() {
        return;
    }
    let sub = |t: &str| -> String {
        let mut out = String::with_capacity(t.len());
        let mut word = String::new();
        for c in t.chars() {
            if delim(c) {
                out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
                word.clear();
                out.push(c);
            } else {
                word.push(c);
            }
        }
        out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
        out
    };
    for h in helpers.iter_mut() {
        if let Some(n) = map.get(&h.1) {
            h.1 = n.clone();
        }
        h.2 = sub(&h.2);
    }
    for o in others.iter_mut() {
        **o = sub(o);
    }
}

/// The name of a Term::Meta that stands for a folded λ applied to its parameters is
/// MARK + "<number of leading level arguments>:" + the helper's name (the emitter's own term,
/// never Agda's: Agda's metavariable names are "_N").
pub const MARK: &str = "folded:";

/// (levels, name) of a marked Meta's name, None for any other.
pub fn marked(meta: &str) -> Option<(usize, &str)> {
    let (n, name) = meta.strip_prefix(MARK)?.split_once(':')?;
    Some((n.parse().ok()?, name))
}

impl Block {
    /// Every name this rendering gave to a folded λ, kept as a helper or not.
    pub fn names(&self) -> &[String] {
        &self.names
    }

    /// The keys of the helpers that earn their place: used at least twice across the
    /// declaration's text and the other helpers' texts (signatures included — a use inside a
    /// type is what antt would otherwise copy; that text counts even when its own helper is
    /// then not kept, since antt builds that type for the inline λ just the same). A helper
    /// used once is an inline λ with a signature to check on top.
    pub fn worth_keeping(&self, decl: &str) -> HashSet<String> {
        let count = |name: &str| -> usize {
            let in_text = |t: &str| {
                t.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                    .filter(|w| *w == name)
                    .count()
            };
            in_text(decl)
                + self
                    .helpers
                    .iter()
                    .map(|(_, _, t)| in_text(t))
                    .sum::<usize>()
        };
        self.helpers
            .iter()
            // its own text names it twice (signature and left-hand side)
            .filter(|(_, name, _)| count(name) >= 4)
            .map(|(k, _, _)| k.clone())
            .collect()
    }
    /// May a helper with this key be created in this rendering? (Any in the first; afterward
    /// only one found worth keeping.)
    pub fn may_create(&self, key: &str) -> bool {
        self.allow.as_ref().is_none_or(|a| a.contains(key))
    }
    pub fn keys(&self) -> HashSet<String> {
        self.helpers.iter().map(|(k, _, _)| k.clone()).collect()
    }
    /// Every helper's text rendered, and none naming a later one (a module is read in order).
    pub fn complete(&self) -> bool {
        self.pending.is_empty()
            && self.helpers.iter().enumerate().all(|(i, (_, _, t))| {
                self.helpers[i + 1..]
                    .iter()
                    .all(|(_, later, _)| !mentions(t, later))
            })
    }
}

/// The declaration being rendered, as far as folding needs to know it.
#[derive(Clone, Debug)]
pub struct Frame {
    /// the declaration: a λ that mentions it stays inline (its definition would print before it)
    pub avoid: Vec<QName>,
    /// base of the helpers' names: the declaration's own
    pub base: String,
    /// the names no binder of the declaration may capture (the module's set, emit_module): the
    /// helpers' text is rendered against these, not against
    /// whatever the occurrence's context has added, so that one λ renders alike everywhere
    pub taboo: HashSet<String>,
}

#[derive(Default, Debug)]
pub struct State {
    blocks: Vec<Block>,
    frames: Vec<(usize, Frame)>,
    /// positive while rendering the branches of a system: a λ there is checked under the
    /// face, its helper would not be
    pub under_face: usize,
    /// positive while rendering a helper's canonical key: no λ folds inside it, so that the
    /// clause part of a key does not depend on which other helpers exist (the type part still
    /// names a helper an earlier argument was folded to — rightly: that is the type)
    no_fold: usize,
}

impl State {
    /// A block for a declaration about to be rendered. 'again': the block of a previous
    /// rendering of the same declaration and the keys of its helpers to keep this time — with
    /// 'seed', their names are taken over from the start (so a use may precede the defining
    /// occurrence); either way nothing outside 'allow' is created.
    pub fn open_block(&mut self, again: Option<(&Block, &HashSet<String>, bool)>) {
        let mut b = Block::default();
        if let Some((prev, allow, seed)) = again {
            b.allow = Some(allow.clone());
            if seed {
                for (key, name, _) in &prev.helpers {
                    if allow.contains(key) {
                        b.names.push(name.clone());
                        b.pending.insert(name.clone());
                    }
                }
                for (k, n) in &prev.keys {
                    if b.pending.contains(n) {
                        b.keys.insert(k.clone(), n.clone());
                    }
                }
            }
            b.ambiguous = prev.ambiguous.clone();
        }
        self.blocks.push(b);
    }
    /// The innermost block, closed: its helpers ordered so that each follows the ones it names
    /// (the order they were rendered in, except where a name taken over was used early).
    pub fn close_block(&mut self) -> Block {
        let mut b = self.blocks.pop().unwrap_or_default();
        let mut placed: Vec<(String, String, String)> = Vec::new();
        let mut rest = std::mem::take(&mut b.helpers);
        while !rest.is_empty() {
            let ready = rest.iter().position(|(_, _, t)| {
                rest.iter()
                    .all(|(_, other, t2)| std::ptr::eq(t, t2) || !mentions(t, other))
            });
            match ready {
                Some(i) => placed.push(rest.remove(i)),
                // a cycle of mentions: keep the rest as rendered; 'complete' reports it
                None => break,
            }
        }
        placed.append(&mut rest);
        b.helpers = placed;
        b
    }
    /// A frame onto the innermost open block (no-op when none is open).
    pub fn push_frame(&mut self, f: Frame) {
        if let Some(b) = self.blocks.len().checked_sub(1) {
            self.frames.push((b, f));
        }
    }
    pub fn pop_frame(&mut self) {
        self.frames.pop();
    }
    pub fn has_frame(&self) -> bool {
        !self.frames.is_empty()
    }
    /// The helper names the innermost open block holds already (taken over from an earlier
    /// rendering of the declaration).
    pub fn names(&self) -> &[String] {
        self.blocks.last().map_or(&[], |b| b.names.as_slice())
    }
}

/// Free de Bruijn indices of t (relative to t's own context), shifted down by 'under'.
fn free(t: &Term, under: usize, out: &mut BTreeSet<usize>) {
    fn args(a: &[Arg<Rc<Term>>], under: usize, out: &mut BTreeSet<usize>) {
        a.iter().for_each(|x| free(&x.value, under, out))
    }
    match t {
        Term::Var(x, a) => {
            if *x >= under {
                out.insert(*x - under);
            }
            args(a, under, out)
        }
        Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a, under, out),
        Term::Lam(_, _, b) => free(b, under + 1, out),
        Term::PatLam(cs, a) => {
            args(a, under, out);
            for c in cs {
                for (i, b) in c.tel.iter().enumerate() {
                    free(&b.ty, under + i, out);
                }
                let n = c.tel.len();
                c.pats
                    .iter()
                    .for_each(|p| free_pat(&p.value, under + n, out));
                if let Some(b) = &c.body {
                    free(b, under + n, out);
                }
            }
        }
        Term::Pi(a, _, b) => {
            free(&a.value, under, out);
            free(b, under + 1, out);
        }
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
            free(l, under, out)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

fn free_pat(p: &Pattern, under: usize, out: &mut BTreeSet<usize>) {
    match p {
        Pattern::Con(_, ps) => ps.iter().for_each(|a| free_pat(&a.value, under, out)),
        Pattern::Dot(t) => free(t, under, out),
        _ => {}
    }
}

fn mentions_def(t: &Term, qs: &[QName]) -> bool {
    fn args(a: &[Arg<Rc<Term>>], qs: &[QName]) -> bool {
        a.iter().any(|x| mentions_def(&x.value, qs))
    }
    fn pat(p: &Pattern, qs: &[QName]) -> bool {
        match p {
            Pattern::Con(c, ps) => qs.contains(c) || ps.iter().any(|a| pat(&a.value, qs)),
            Pattern::Dot(t) => mentions_def(t, qs),
            Pattern::Proj(q) => qs.contains(q),
            _ => false,
        }
    }
    match t {
        Term::Var(_, a) | Term::Meta(_, a) => args(a, qs),
        Term::Con(c, a) | Term::Def(c, a) => qs.contains(c) || args(a, qs),
        Term::Lam(_, _, b) => mentions_def(b, qs),
        Term::PatLam(cs, a) => {
            args(a, qs)
                || cs.iter().any(|c| {
                    c.tel.iter().any(|b| mentions_def(&b.ty, qs))
                        || c.pats.iter().any(|p| pat(&p.value, qs))
                        || c.body.as_ref().is_some_and(|b| mentions_def(b, qs))
                })
        }
        Term::Pi(a, _, b) => mentions_def(&a.value, qs) || mentions_def(b, qs),
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
            mentions_def(l, qs)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
    }
}

/// σ for db::subst over a context of 'len' locals: position p ↦ its index among 'kept' (the
/// reduced context, listed outermost first), anything else ↦ Unknown.
fn sigma(len: usize, kept: &[usize]) -> Vec<Rc<Term>> {
    let k = kept.len();
    (0..len)
        .map(|i| {
            let p = len - 1 - i;
            Rc::new(match kept.iter().position(|q| *q == p) {
                Some(q) => Term::Var(k - 1 - q, vec![]),
                None => Term::Unknown,
            })
        })
        .collect()
}

fn has_unknown(t: &Term) -> bool {
    fn args(a: &[Arg<Rc<Term>>]) -> bool {
        a.iter().any(|x| has_unknown(&x.value))
    }
    match t {
        Term::Unknown => true,
        Term::Var(_, a) | Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a),
        Term::Lam(_, _, b) => has_unknown(b),
        Term::PatLam(cs, a) => {
            args(a)
                || cs.iter().any(|c| {
                    c.tel.iter().any(|b| has_unknown(&b.ty))
                        || c.body.as_ref().is_some_and(|b| has_unknown(b))
                })
        }
        Term::Pi(a, _, b) => has_unknown(&a.value) || has_unknown(b),
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => has_unknown(l),
        Term::Sort(_) | Term::Lit(_) => false,
    }
}

/// Does the text name the helper (as a whole token)?
fn mentions(text: &str, name: &str) -> bool {
    text.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
        .any(|w| w == name)
}

/// Binder names all "x": two λs (or types) that differ only in Agda's name suggestions get
/// one canonical text.
fn anon(t: &Term) -> Term {
    fn args(a: &[Arg<Rc<Term>>]) -> Vec<Arg<Rc<Term>>> {
        a.iter()
            .map(|x| Arg {
                info: x.info,
                value: Rc::new(anon(&x.value)),
            })
            .collect()
    }
    fn pat(p: &Pattern) -> Pattern {
        match p {
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: pat(&a.value),
                    })
                    .collect(),
            ),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(anon(t))),
            other => other.clone(),
        }
    }
    match t {
        Term::Var(x, a) => Term::Var(*x, args(a)),
        Term::Con(c, a) => Term::Con(c.clone(), args(a)),
        Term::Def(c, a) => Term::Def(c.clone(), args(a)),
        Term::Meta(c, a) => Term::Meta(c.clone(), args(a)),
        Term::Lam(v, _, b) => Term::Lam(*v, "x".into(), Rc::new(anon(b))),
        Term::PatLam(cs, a) => Term::PatLam(
            cs.iter()
                .map(|c| Clause {
                    tel: c
                        .tel
                        .iter()
                        .map(|b| crate::syntax::Binder {
                            name: "x".into(),
                            ty: Rc::new(anon(&b.ty)),
                        })
                        .collect(),
                    pats: c
                        .pats
                        .iter()
                        .map(|a| Arg {
                            info: a.info,
                            value: pat(&a.value),
                        })
                        .collect(),
                    body: c.body.as_ref().map(|b| Rc::new(anon(b))),
                })
                .collect(),
            args(a),
        ),
        Term::Pi(a, _, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(anon(&a.value)),
            },
            "x".into(),
            Rc::new(anon(b)),
        ),
        Term::Sort(crate::syntax::Sort::Set(l)) => {
            Term::Sort(crate::syntax::Sort::Set(Rc::new(anon(l))))
        }
        Term::Sort(crate::syntax::Sort::Prop(l)) => {
            Term::Sort(crate::syntax::Sort::Prop(Rc::new(anon(l))))
        }
        other => other.clone(),
    }
}

/// The emitter state a rendering writes to besides its output, so that an abandoned or repeated
/// rendering leaves no trace — including the λs it folded into the open block.
pub struct Snapshot {
    holes: usize,
    refs: std::collections::BTreeSet<QName>,
    support: std::collections::BTreeSet<&'static str>,
    support2: std::collections::BTreeSet<&'static str>,
    elim_on: HashSet<QName>,
    pattern_vars: std::collections::BTreeSet<String>,
    invented: std::collections::BTreeMap<String, bool>,
    paths: std::collections::BTreeSet<&'static str>,
    block: Option<BlockMark>,
}

/// The innermost open block's state at a snapshot.
struct BlockMark {
    index: usize,
    helpers: usize,
    names: usize,
    keys: HashMap<String, String>,
    pending: HashSet<String>,
    ambiguous: HashSet<String>,
}

impl Emitter<'_> {
    pub fn snapshot(&self) -> Snapshot {
        let st = self.fold.borrow();
        Snapshot {
            holes: self.holes.borrow().len(),
            refs: self.refs.borrow().clone(),
            support: self.support.borrow().clone(),
            support2: self.support2.borrow().clone(),
            elim_on: self.elim_on.borrow().clone(),
            pattern_vars: self.pattern_vars.borrow().clone(),
            invented: self.invented.borrow().clone(),
            paths: self.paths.borrow().clone(),
            block: st.blocks.last().map(|b| BlockMark {
                index: st.blocks.len() - 1,
                helpers: b.helpers.len(),
                names: b.names.len(),
                keys: b.keys.clone(),
                pending: b.pending.clone(),
                ambiguous: b.ambiguous.clone(),
            }),
        }
