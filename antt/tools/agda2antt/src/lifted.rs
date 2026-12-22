

















                        && matches!(&c.pats[t].value, Pattern::Var(x) if *x == c.tel.len() - 1 - t)
                    c.tel[t].name == cl.tel[t].name
                    |&t| matches!(&c.pats[t].value, Pattern::Var(x) if *x == c.tel.len() - 1 - t),
                && (0..n).all(|t| {
                && c.pats.len() >= n
                )
                .count()
                .take_while(
                })
            (0..c.pats.len().min(c.tel.len()))
            c.tel.len() >= n
            idx: 1,
            module_hash: 1,
            return false;
            return false;
            return None;
            text: text.into(),
        && cs.iter().all(|c| {
        &args[cl.pats.len()..],
        &db::subst(body, 0, &sigma),
        *sigma.get_mut(x)? = Some(a.value.clone());
        .map(|c| {
        .min()
        .unwrap_or(0)
        // a helper of a helper, beside it
        // a named where module; another file whose name only BEGINS like f's module's
        // Agda lifts a where-helper by abstracting the clause telescope verbatim — binder names
        // and types — so syntactic equality (de Bruijn, binder names included) is the test
        _ => None,
        assert!(!placed_in_where_of(&q("M.g"), &q("M.f")));
        assert!(!placed_in_where_of(&q("M.W.g"), &q("M.f")));
        assert!(!placed_in_where_of(&q("MB._.g"), &q("M.f")));
        assert!(placed_in_where_of(&q("A.M._._.g"), &q("A.M.f")));
        assert!(placed_in_where_of(&q("M._.g"), &q("M.f")));
        assert!(placed_in_where_of(&q("M._.h"), &q("M._.g")));
        Defn::Function(cs) => Some(cs),
        if *x != b.name || (types_too && *a.value != *b.ty) {
        let Pattern::Var(x) = p.value else {
        let Term::Pi(a, x, body) = ty else {
        QName {
        return 0;
        return false;
        return false;
        return None;
        return None;
        ty = body;
        || (hm == fm && hm.ends_with("._"))
        }
        }
        })
        })
        };
        };
    !crate::withs::is_with_function(g)
    !cs.is_empty()
    #[test]
    (named_under(h, f) && hm[fm.len()..].split('.').skip(1).all(|s| s == "_"))
    ))
    args.len() >= n && (0..n).all(|t| is_pos(&args[t].value, t, big_d))
    cs.iter()
    fn a_where_block_s_contents_are_named_under_their_function_by_anonymous_segments() {
    fn q(text: &str) -> QName {
    for (p, a) in cl.pats.iter().zip(args) {
    for b in &cl.tel {
    gm.len() > fm.len() && gm.starts_with(fm) && gm[fm.len()..].starts_with('.')
    if args.len() < cl.pats.len() {
    let (gm, fm) = (module_path(g), module_path(f));
    let (hm, fm) = (module_path(h), module_path(f));
    let [cl] = clauses_of(lib, f)? else {
    let body = cl.body.as_ref()?;
    let mut sigma: Vec<Option<Rc<Term>>> = vec![None; cl.tel.len()];
    let mut ty = &*e.ty;
    let n = cl.tel.len();
    let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
    let Some(cs) = clauses_of(lib, g) else {
    let Some(cs) = clauses_of(lib, g) else {
    let Some(e) = lib.entries.get(g) else {
    let types_too = compares_types(g);
    match &lib.entries.get(q)?.defn {
    matches!(t, Term::Var(x, xs) if xs.is_empty() && big_d > pos && *x == big_d - 1 - pos)
    q.text.rsplit_once('.').map_or("", |(m, _)| m)
    Some(db::apply(
    true
    type_prefix(lib, g, cl) && clauses_prefix(lib, g, cl)
    use crate::syntax::db;
    use super::*;
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Agda lifts a clause's where-definitions to top-level functions over the clause telescope Γ:
//! blocks, every clause starting with |Γ| variable patterns for Γ, applied as 'g Γ' wherever
//! How a dump shows Agda's lifted 'where' helpers.
//! the dump has them as 'M._.g : Γ → T', named in the anonymous module of the file's where
//! used. The name alone does not decide it: a public definition of an anonymous 'module _ (…)
//! where' section is named the same way.
/// (Agda's name for the function it makes for a 'with'; a user's own function of that spelling
/// ANONYMOUS segments only ('M._.h' under 'M.f'; a named where module's contents, 'M.W.h', can be
/// application's copy written through to its original, any other name that reduces), so they
/// applied to at least as many arguments: its body at those arguments (further arguments
/// Are the leading binders' TYPES compared as written too? Not for a function spelled 'with-N'
/// args[..n] are exactly the telescope positions 0..n.
/// compares_types), every clause starting with n variable patterns
/// Does g have the shape of a where-helper lifted over clause 'cl' (telescope Γ, |Γ| = n):
/// Every clause of g starts with variable patterns for the clause's telescope.
/// for a function spelled 'with-N'.
/// for its first n telescope entries, also named like Γ.
/// g's type starts with the clause's telescope: names and types for a where-helper, names alone
/// How many leading arguments every clause of g binds by plain variables, its own first
/// Is g named strictly under f's module path?
/// Is h named where Agda names the contents of a where block of f: under f's module path by
/// is treated alike, src/withs.rs): Agda writes the types of the binders that come after the
/// it decides whether another function's argument list is the converter's to change. For a
/// matched value NORMALIZED in a with-function's type (a one-clause name unfolded, a module
/// merely fits, so there they stay.
/// n leading Π binders named like Γ (and typed like Γ, as written, unless g is spelled with-N:
/// named from other files), or, a helper of a helper, beside f in an anonymous module?
/// need not read as the clause's do. uncurry.rs private_helper asks the shape of a 'sibling', where
/// One unfolding of a NAME: a function with exactly one clause whose patterns are all variables,
/// outermost binders).
/// re-applied). 'A × B = Σ A (λ _ → B)' is one. None for anything else.
/// telescope entries in order (0 where g is no function or has no clause).
/// The module part of a qualified name ("M._" of "M._.g").
/// The variable for telescope/spine position t, seen at depth big_d (the telescope being the
/// where-helper the written types are what tells a lifted helper from a top-level function that
fn compares_types(g: &QName) -> bool {
mod tests {
pub fn clauses_of<'l>(lib: &'l Library, q: &QName) -> Option<&'l [Clause]> {
pub fn clauses_prefix(lib: &Library, g: &QName, cl: &Clause) -> bool {
pub fn is_pos(t: &Term, pos: usize, big_d: usize) -> bool {
pub fn is_prefix_call(args: &Args, n: usize, big_d: usize) -> bool {
pub fn module_path(q: &QName) -> &str {
pub fn named_under(g: &QName, f: &QName) -> bool {
pub fn placed_in_where_of(h: &QName, f: &QName) -> bool {
pub fn plain_prefix(lib: &Library, g: &QName) -> usize {
pub fn prefix_shape(lib: &Library, g: &QName, cl: &Clause) -> bool {
pub fn type_prefix(lib: &Library, g: &QName, cl: &Clause) -> bool {
pub fn unfold_name(lib: &Library, f: &QName, args: &Args) -> Option<Term> {
type Args = [Arg<Rc<Term>>];
use crate::emit::Library;
use crate::syntax::{Arg, Clause, Defn, Pattern, QName, Term};
use std::rc::Rc;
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
