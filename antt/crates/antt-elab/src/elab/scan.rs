// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small readers of the scoped text alone.

use crate::ast::{Ast, Head, Tm, TmRef};
use crate::scope::Clause;

/// Whether a hole (`?`, `{! … !}`) stands in the signature `ty`, in the body of one of `clauses`, or anywhere in their
/// `where` blocks. (The headers of the blocks around the declaration: [`a_header_holds_a_hole`].)
pub(crate) fn holds_a_hole(ast: &Ast, ty: TmRef, clauses: &[Clause]) -> bool {
    holds(ast, ty, clauses, |t| {
        matches!(t, Tm::Head(Head::Hole { .. }))
    })
}

/// Whether a hole stands in the header of one of `modules`, the `module _ (Γ) where` blocks around a declaration, whose telescopes are
/// scoped into the declaration's own `ast` ([`crate::scope::Scoped::modules`]).
pub(crate) fn a_header_holds_a_hole(
    ast: &Ast,
    modules: &[(crate::scope::ModuleId, Vec<crate::ast::Binder>, u32)],
) -> bool {
    (modules.iter().flat_map(|(_, telescope, _)| telescope))
        .any(|b| term_holds(ast, b.ty, &|t| matches!(t, Tm::Head(Head::Hole { .. }))))
}

/// Whether a term that is `wanted` stands in `t`, itself included. (By a loop: a term is as deep as the text makes it.)
fn term_holds(ast: &Ast, t: TmRef, wanted: &dyn Fn(&Tm) -> bool) -> bool {
    let (mut work, mut kids) = (vec![t], Vec::new());
    while let Some(r) = work.pop() {
        if wanted(ast.get(r)) {
            return true;
        }
        ast.children(r, &mut kids);
        work.append(&mut kids);
    }
    false
}

/// Whether a term that is `wanted` stands in the signature `ty`, in the body of one of `clauses`, or anywhere in their `where` blocks.
/// A `where` item that is neither a function nor an `open` line counts as holding one.
fn holds(ast: &Ast, ty: TmRef, clauses: &[Clause], wanted: impl Fn(&Tm) -> bool) -> bool {
    let in_term = |ast: &Ast, t: TmRef| term_holds(ast, t, &wanted);
    let mut todo = vec![(ast, ty, clauses)];
    while let Some((ast, ty, clauses)) = todo.pop() {
        if in_term(ast, ty) || clauses.iter().any(|c| in_term(ast, c.body)) {
            return true;
        }
        for g in clauses.iter().flat_map(|c| &c.where_) {
            match &g.kind {
                crate::scope::ScopedKind::Function { ty, clauses, .. } => {
                    todo.push((&g.ast, *ty, clauses))
                }
                // (a name and projections)
                crate::scope::ScopedKind::Open { .. } => {}
                _ => return true,
            }
        }
    }
    false
