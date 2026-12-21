// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an Agda type's Π-spine becomes an antt signature: which binders are level parameters
//! (hoisted into the prenex '{ℓ…}' group wherever they stand), which hidden binders may stay
//! implicit (antt checks determinedness at the declaration, so an undetermined one must be
//! demoted to explicit here or the whole declaration is refused), which are dropped (IsOne
//! proofs, never written in antt), and which are explicit.

use crate::syntax::{Defn, Entry, QName, Term, Visibility};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    Level,
    Implicit,
    Explicit,
    /// an IsOne proof: no binder, no argument
    Dropped,
}

#[derive(Clone, Debug)]
pub struct SigBinder {
    pub slot: Slot,
    /// Agda's binder name (unsanitized)
    pub name: String,
    pub ty: Rc<Term>,
    /// What Agda's mark on the binder says, if it has one (crate::syntax::ArgInfo::mark). (An IsOne
    /// proof is irrelevant in Agda; it is Slot::Dropped, which has no binder, and its mark is not read.)
    pub mark: Option<&'static str>,
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub binders: Vec<SigBinder>,
    /// the codomain after all binders (de Bruijn: binder k is Var(len-1-k) here)
    pub result: Rc<Term>,
}

pub const LEVEL: &str = "Agda.Primitive.Level";
pub const ISONE: &str = "Agda.Primitive.Cubical.IsOne";
pub const INTERVAL: &str = "Agda.Primitive.Cubical.I";

pub fn is_def(t: &Term, name: &str) -> bool {
    matches!(t, Term::Def(q, _) if q.is(name))
}

/// Names whose applications keep an implicit's occurrence "in pattern position" for antt's
/// determinedness check: data and record type constructors, and the builtin type formers that
/// unfold to antt's rigid Ext/× types.
pub fn rigid_head(q: &QName, entries: &HashMap<QName, Entry>) -> bool {
    const BUILTIN_RIGID: &[&str] = &[
        "Agda.Primitive.Cubical.PathP",
        "Agda.Builtin.Cubical.Path._≡_",
        "Cubical.Core.Primitives.Path",
        "Cubical.Core.Primitives._[_≡_]",
        "Agda.Builtin.Cubical.Sub.Sub",
        "Cubical.Core.Primitives._[_↦_]",
        "Agda.Builtin.Sigma.Σ",
        "Cubical.Core.Primitives.Σ-syntax",
    ];
    if BUILTIN_RIGID.contains(&&*q.text) && q.genuine() {
        return true;
    }
    matches!(
        entries.get(q).map(|e| &e.defn),
        Some(Defn::Data { .. } | Defn::Record { .. })
    )
}

/// Does variable 'x' (index relative to the root of 't', i.e. x + m under m local binders)
/// occur in a position antt's determinedness check accepts? 'explicit_outer[i]' says whether
/// outer variable i (same indexing as x) is an explicit binder of the signature (such heads
/// count while applied). Conservative: any doubt returns false.
fn determining(
    t: &Term,
    x: usize,
    m: usize,
    explicit_outer: &dyn Fn(usize) -> bool,
    entries: &HashMap<QName, Entry>,
) -> bool {
    let args_ok = |args: &[crate::syntax::Arg<Rc<Term>>], m: usize| {
        args.iter()
            .any(|a| determining(&a.value, x, m, explicit_outer, entries))
    };
    match t {
        Term::Var(i, args) => {
            if *i == x + m {
                // bare, or applied to pairwise-distinct variables bound inside
                let mut seen = Vec::new();
                args.iter().all(|a| match &*a.value {
                    Term::Var(j, inner) if *j < m && inner.is_empty() && !seen.contains(j) => {
                        seen.push(*j);
                        true
                    }
                    _ => false,
                })
            } else if *i < m || explicit_outer(*i - m) {
                // bound inside, or an explicit binder the use supplies: its arguments count
                args_ok(args, m)
            } else {
                false
