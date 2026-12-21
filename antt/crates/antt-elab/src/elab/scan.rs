









                        clauses,
                        name: crate::token::TokIx(0),
                        ty,
                    ast,
                    fixities: Vec::new(),
                    kind: crate::scope::ScopedKind::Function {
                    levels: Vec::new(),
                    modules: Vec::new(),
                    opened: Vec::new(),
                    private: false,
                    sealing: crate::scope::Sealing::default(),
                    todo.push((&g.ast, *ty, clauses))
                    },
                // (a name and projections)
                _ => return true,
                body: TmRef(0),
                clauses = vec![clause(vec![crate::scope::Scoped {
                contents: None,
                crate::scope::ScopedKind::Function { ty, clauses, .. } => {
                crate::scope::ScopedKind::Open { .. } => {}
                let mut ast = Ast::default();
                let ty = ast.push(AT, std::mem::replace(&mut body, Tm::I));
                lhs: ClauseLhs::Alias,
                name: None,
                span: AT,
                where_,
                }
                }])];
            assert!(!holds_a_hole(&ast, ty, &nested(own_name)));
            assert!(!holds_a_hole(&ast, ty, &nested(Tm::I)));
            assert!(holds_a_hole(&ast, ty, &nested(hole.clone())));
            clauses
            for _ in 0..DEEP / 10 {
            let clause = |where_| Clause {
            let hole = Tm::Head(Head::Hole {
            let mut ast = Ast::default();
            let mut body = innermost;
            let mut clauses = vec![clause(Vec::new())];
            let own_name = Tm::Head(Head::Sibling(crate::token::TokIx(0)));
            let ty = ast.push(AT, Tm::I);
            match &g.kind {
            return true;
            return true;
            }
            }
            });
            };
        .any(|b| term_holds(ast, b.ty, &|t| matches!(t, Tm::Head(Head::Hole { .. }))))
        ast.children(r, &mut kids);
        fn nested(innermost: Tm) -> Vec<Clause> {
        for g in clauses.iter().flat_map(|c| &c.where_) {
        if in_term(ast, ty) || clauses.iter().any(|c| in_term(ast, c.body)) {
        if wanted(ast.get(r)) {
        matches!(t, Tm::Head(Head::Hole { .. }))
        on_a_small_stack(|| {
        work.append(&mut kids);
        }
        }
        }
        }
        });
    #[test]
    (modules.iter().flat_map(|(_, telescope, _)| telescope))
    /// A hole is looked for through `where` blocks nested in one another, on a stack that does not
    /// grow with their number.
    ast: &Ast,
    const AT: Span = Span { start: 0, end: 0 };
    false
    false
    fn a_hole_is_sought_in_deep_where_blocks_on_a_small_stack() {
    holds(ast, ty, clauses, |t| {
    let (mut work, mut kids) = (vec![t], Vec::new());
    let in_term = |ast: &Ast, t: TmRef| term_holds(ast, t, &wanted);
    let mut todo = vec![(ast, ty, clauses)];
    modules: &[(crate::scope::ModuleId, Vec<crate::ast::Binder>, u32)],
    use crate::scope::ClauseLhs;
    use crate::span::Span;
    use crate::tests::clauses_depth::{DEEP, on_a_small_stack};
    use super::*;
    while let Some((ast, ty, clauses)) = todo.pop() {
    while let Some(r) = work.pop() {
    }
    }
    }
    })
#[cfg(test)]
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Small readers of the scoped text alone.
/// `where` blocks. (The headers of the blocks around the declaration: [`a_header_holds_a_hole`].)
/// A `where` item that is neither a function nor an `open` line counts as holding one.
/// scoped into the declaration's own `ast` ([`crate::scope::Scoped::modules`]).
/// Whether a hole (`?`, `{! … !}`) stands in the signature `ty`, in the body of one of `clauses`, or anywhere in their
/// Whether a hole stands in the header of one of `modules`, the `module _ (Γ) where` blocks around a declaration, whose telescopes are
/// Whether a term that is `wanted` stands in `t`, itself included. (By a loop: a term is as deep as the text makes it.)
/// Whether a term that is `wanted` stands in the signature `ty`, in the body of one of `clauses`, or anywhere in their `where` blocks.
fn holds(ast: &Ast, ty: TmRef, clauses: &[Clause], wanted: impl Fn(&Tm) -> bool) -> bool {
fn term_holds(ast: &Ast, t: TmRef, wanted: &dyn Fn(&Tm) -> bool) -> bool {
mod depth {
pub(crate) fn a_header_holds_a_hole(
pub(crate) fn holds_a_hole(ast: &Ast, ty: TmRef, clauses: &[Clause]) -> bool {
use crate::ast::{Ast, Head, Tm, TmRef};
use crate::scope::Clause;
}
}
}
}
}
