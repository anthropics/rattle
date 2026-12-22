










                        seen.push(*j);
                        true
                    .map(|i| spine[i].0 == Visibility::Visible)
                    .unwrap_or(false)
                    _ => false,
                    break;
                    continue;
                    ok = true;
                    Term::Var(j, inner) if *j < m && inner.is_empty() && !seen.contains(j) => {
                    }
                .any(|(j, n)| j != k && n.is_some() && *n == names[k])
                .enumerate()
                .iter()
                // at binder j, binder k is Var(j - 1 - k)
                // bare, or applied to pairwise-distinct variables bound inside
                // bound inside, or an explicit binder the use supplies: its arguments count
                // outer variable j as seen from binder 'from' (0 = the binder just before)
                // refers to spine[from - 1 - j]
                args.iter().all(|a| match &*a.value {
                args_ok(args, m)
                false
                from.checked_sub(1 + j)
                if *vis_j != Visibility::Visible {
                if determining(dom_j, x, 0, &|o| explicit_before(o, j), entries) {
                let mut seen = Vec::new();
                let x = j - 1 - k;
                let x = n - 1 - k;
                ok = determining(&result, x, 0, &|o| explicit_before(o, n), entries);
                || determining(b, x, m + 1, explicit_outer, entries)
                }
                }
                })
            && names
            .any(|a| determining(&a.value, x, m, explicit_outer, entries))
            // determined by a LATER VISIBLE binder's domain or by the result?
            b.slot = Slot::Explicit;
            determining(&a.value, x, m, explicit_outer, entries)
            for (j, (vis_j, _, dom_j)) in spine.iter().enumerate().skip(k + 1) {
            if !ok {
            if *i == x + m {
            if ok { Slot::Implicit } else { Slot::Explicit }
            let explicit_before = |j: usize, from: usize| -> bool {
            let mut ok = false;
            mark: marks[k],
            name: name.clone(),
            slot,
            Slot::Dropped
            Slot::Explicit
            Slot::Level
            ty: dom.clone(),
            || force_explicit
            || is_def(dom, INTERVAL)
            || name == "_"
            }
            }
            }
            } else if *i < m || explicit_outer(*i - m) {
            } else {
            };
        "Agda.Builtin.Cubical.Path._≡_",
        "Agda.Builtin.Cubical.Sub.Sub",
        "Agda.Builtin.Sigma.Σ",
        "Agda.Primitive.Cubical.PathP",
        "Cubical.Core.Primitives._[_↦_]",
        "Cubical.Core.Primitives._[_≡_]",
        "Cubical.Core.Primitives.Path",
        "Cubical.Core.Primitives.Σ-syntax",
        .collect();
        .iter()
        .map(|b| (b.name != "_").then(|| imp_name(&b.name)))
        // what stands under a cofibration hypothesis (IsOne φ → …) does not count for antt
        _ => false,
        args.iter()
        binders.push(SigBinder {
        cur = b.clone();
        entries.get(q).map(|e| &e.defn),
        if b.slot == Slot::Implicit
        let slot = if is_def(dom, LEVEL) {
        marks.push(a.info.mark());
        return true;
        Some(Defn::Data { .. } | Defn::Record { .. })
        spine.push((a.info.visibility, x.clone(), a.value.clone()));
        Term::Con(_, args) => args_ok(args, m),
        Term::Def(f, args) => rigid_head(f, entries) && args_ok(args, m),
        Term::Lam(_, _, b) => determining(b, x, m + 1, explicit_outer, entries),
        Term::Pi(a, _, _) if is_def(&a.value, ISONE) => false,
        Term::Pi(a, _, b) => {
        Term::Var(i, args) => {
        {
        {
        }
        }
        }
        } else if *vis == Visibility::Visible
        } else if is_def(dom, ISONE) {
        } else {
        });
        };
    )
    // (an unnamed binder "_" gets a fresh name at printing and collides with nothing)
    // an implicit whose name another binder of the signature shares would be ambiguous
    // by name (where-helpers lift the parent's x, y beside their own {x y}): demote it
    // collect the spine
    /// Agda's binder name (unsanitized)
    /// an IsOne proof: no binder, no argument
    /// proof is irrelevant in Agda; it is Slot::Dropped, which has no binder, and its mark is not read.)
    /// the codomain after all binders (de Bruijn: binder k is Var(len-1-k) here)
    /// What Agda's mark on the binder says, if it has one (crate::syntax::ArgInfo::mark). (An IsOne
    ];
    const BUILTIN_RIGID: &[&str] = &[
    crate::names::sanitize_binder(last)
    Dropped,
    entries: &HashMap<QName, Entry>,
    Explicit,
    explicit_outer: &dyn Fn(usize) -> bool,
    for (k, (vis, name, dom)) in spine.iter().enumerate() {
    for (k, b) in binders.iter_mut().enumerate() {
    if BUILTIN_RIGID.contains(&&*q.text) && q.genuine() {
    Implicit,
    let args_ok = |args: &[crate::syntax::Arg<Rc<Term>>], m: usize| {
    let last = raw.rsplit('.').find(|s| !s.is_empty()).unwrap_or(raw);
    let mut binders = Vec::with_capacity(n);
    let mut cur = ty.clone();
    let mut marks = Vec::new();
    let mut spine: Vec<(Visibility, String, Rc<Term>)> = Vec::new();
    let n = spine.len();
    let names: Vec<Option<String>> = binders
    let result = cur;
    Level,
    m: usize,
    match t {
    matches!(
    matches!(t, Term::Def(q, _) if q.is(name))
    pub binders: Vec<SigBinder>,
    pub mark: Option<&'static str>,
    pub name: String,
    pub result: Rc<Term>,
    pub slot: Slot,
    pub ty: Rc<Term>,
    Sig { binders, result }
    t: &Term,
    while let Term::Pi(a, x, b) = &*cur {
    x: usize,
    }
    }
    }
    }
    }
    };
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (hoisted into the prenex '{ℓ…}' group wherever they stand), which hidden binders may stay
//! demoted to explicit here or the whole declaration is refused), which are dropped (IsOne
//! How an Agda type's Π-spine becomes an antt signature: which binders are level parameters
//! implicit (antt checks determinedness at the declaration, so an undetermined one must be
//! proofs, never written in antt), and which are explicit.
/// ("y.A" is A), sanitized.
/// (the zero-risk mode).
/// Compute the signature of a type. 'force_explicit' demotes every non-level hidden binder
/// count while applied). Conservative: any doubt returns false.
/// declaration and every call site agree: the last dotted segment of a generated name
/// determinedness check: data and record type constructors, and the builtin type formers that
/// Does variable 'x' (index relative to the root of 't', i.e. x + m under m local binders)
/// Names whose applications keep an implicit's occurrence "in pattern position" for antt's
/// occur in a position antt's determinedness check accepts? 'explicit_outer[i]' says whether
/// outer variable i (same indexing as x) is an explicit binder of the signature (such heads
/// The antt spelling of an implicit binder's name, fixed by the Agda name alone so that the
/// unfold to antt's rigid Ext/× types.
fn determining(
pub const INTERVAL: &str = "Agda.Primitive.Cubical.I";
pub const ISONE: &str = "Agda.Primitive.Cubical.IsOne";
pub const LEVEL: &str = "Agda.Primitive.Level";
pub enum Slot {
pub fn compute(ty: &Rc<Term>, entries: &HashMap<QName, Entry>, force_explicit: bool) -> Sig {
pub fn imp_name(raw: &str) -> String {
pub fn is_def(t: &Term, name: &str) -> bool {
pub fn rigid_head(q: &QName, entries: &HashMap<QName, Entry>) -> bool {
pub struct Sig {
pub struct SigBinder {
use crate::syntax::{Defn, Entry, QName, Term, Visibility};
use std::collections::HashMap;
use std::rc::Rc;
}
}
}
}
}
}
}
}
