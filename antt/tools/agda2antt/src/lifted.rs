// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a dump shows Agda's lifted 'where' helpers.
//!
//! Agda lifts a clause's where-definitions to top-level functions over the clause telescope Γ:
//! the dump has them as 'M._.g : Γ → T', named in the anonymous module of the file's where
//! blocks, every clause starting with |Γ| variable patterns for Γ, applied as 'g Γ' wherever
//! used. The name alone does not decide it: a public definition of an anonymous 'module _ (…)
//! where' section is named the same way.

use crate::emit::Library;
use crate::syntax::{Arg, Clause, Defn, Pattern, QName, Term};
use std::rc::Rc;

type Args = [Arg<Rc<Term>>];

/// The module part of a qualified name ("M._" of "M._.g").
pub fn module_path(q: &QName) -> &str {
    q.text.rsplit_once('.').map_or("", |(m, _)| m)
}

/// Is g named strictly under f's module path?
pub fn named_under(g: &QName, f: &QName) -> bool {
    let (gm, fm) = (module_path(g), module_path(f));
    gm.len() > fm.len() && gm.starts_with(fm) && gm[fm.len()..].starts_with('.')
}

/// Is h named where Agda names the contents of a where block of f: under f's module path by
/// ANONYMOUS segments only ('M._.h' under 'M.f'; a named where module's contents, 'M.W.h', can be
/// named from other files), or, a helper of a helper, beside f in an anonymous module?
pub fn placed_in_where_of(h: &QName, f: &QName) -> bool {
    let (hm, fm) = (module_path(h), module_path(f));
    (named_under(h, f) && hm[fm.len()..].split('.').skip(1).all(|s| s == "_"))
        || (hm == fm && hm.ends_with("._"))
}

/// The variable for telescope/spine position t, seen at depth big_d (the telescope being the
/// outermost binders).
pub fn is_pos(t: &Term, pos: usize, big_d: usize) -> bool {
    matches!(t, Term::Var(x, xs) if xs.is_empty() && big_d > pos && *x == big_d - 1 - pos)
}

/// args[..n] are exactly the telescope positions 0..n.
pub fn is_prefix_call(args: &Args, n: usize, big_d: usize) -> bool {
    args.len() >= n && (0..n).all(|t| is_pos(&args[t].value, t, big_d))
}

pub fn clauses_of<'l>(lib: &'l Library, q: &QName) -> Option<&'l [Clause]> {
    match &lib.entries.get(q)?.defn {
        Defn::Function(cs) => Some(cs),
        _ => None,
    }
}

/// g's type starts with the clause's telescope: names and types for a where-helper, names alone
/// for a function spelled 'with-N'.
pub fn type_prefix(lib: &Library, g: &QName, cl: &Clause) -> bool {
    let Some(e) = lib.entries.get(g) else {
        return false;
    };
    let types_too = compares_types(g);
    let mut ty = &*e.ty;
    for b in &cl.tel {
        let Term::Pi(a, x, body) = ty else {
            return false;
        };
        // Agda lifts a where-helper by abstracting the clause telescope verbatim — binder names
        // and types — so syntactic equality (de Bruijn, binder names included) is the test
        if *x != b.name || (types_too && *a.value != *b.ty) {
            return false;
        }
        ty = body;
    }
    true
}

/// Are the leading binders' TYPES compared as written too? Not for a function spelled 'with-N'
/// (Agda's name for the function it makes for a 'with'; a user's own function of that spelling
/// is treated alike, src/withs.rs): Agda writes the types of the binders that come after the
/// matched value NORMALIZED in a with-function's type (a one-clause name unfolded, a module
/// application's copy written through to its original, any other name that reduces), so they
/// need not read as the clause's do. uncurry.rs private_helper asks the shape of a 'sibling', where
/// it decides whether another function's argument list is the converter's to change. For a
/// where-helper the written types are what tells a lifted helper from a top-level function that
/// merely fits, so there they stay.
fn compares_types(g: &QName) -> bool {
    !crate::withs::is_with_function(g)
}

/// Every clause of g starts with variable patterns for the clause's telescope.
pub fn clauses_prefix(lib: &Library, g: &QName, cl: &Clause) -> bool {
