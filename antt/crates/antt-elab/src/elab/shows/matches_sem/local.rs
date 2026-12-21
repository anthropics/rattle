




        (self.patterns.iter().zip(&self.bodies)).map(|(p, (body, whole))| (p, *body, *whole))
        bodies: cases.iter().map(whole).collect(),
        patterns: cases.iter().map(ast::Case::pattern).collect(),
        unreachable!("an elim")
        with_a_motive: !motives.is_empty(),
    /// for each case, by its `ClauseId`: its body, and its span
    /// for each case: `c p̄`, as one constructor's pattern. For a refusal's words and place alone ([`Cases::written`]).
    /// What each case writes: its pattern, its body, and its span.
    /// Whether a motive is written: then each case is a match of its own, whose columns are the constructor's fields and dimensions (12.1). For the same.
    bodies: Vec<(TmRef, Span)>,
    Cases {
    let ast::Tm::Elim { motives, cases, .. } = el.ast.get(node) else {
    let whole = |case: &ast::Case| (case.body, case.con_span.join(el.span(case.body)));
    patterns: Vec<ast::Pat>,
    pub(super) fn written(&self) -> impl Iterator<Item = (&ast::Pat, TmRef, Span)> {
    pub(super) with_a_motive: bool,
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The cases of a local `elim`, as text.
/// The cases as clauses of one explicit pattern, the case's constructor pattern (12.5); for each the tokens of the names that it binds; and the table that leads back.
/// What the numbers in a local form's text stand for.
impl Cases {
pub(super) fn cases_as_told(el: &Elab<'_>, node: TmRef) -> Cases {
pub(super) struct Cases {
use crate::ast::{self, TmRef};
use crate::elab::shows::Elab;
use crate::span::Span;
}
}
}
