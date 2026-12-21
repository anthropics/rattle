// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the session reads off a group, and writes into its copy, for the look-up of instances (spec §4.11a).

use crate::ast::{
    ArgLabel, ArgPat, Binder, BinderKind, GlobalId, ImplicitBinder, LamBinder, LetPat, Pat,
    PatHead, Tm,
};
use crate::names::Origin;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::TokIx;

/// The binders of a constructor's fields.
pub(crate) type Fields<'f> = &'f dyn Fn(GlobalId) -> &'f [Option<ImplicitBinder>];

/// The `⦃x⦄` among the fields of the constructors that `head` may be, each with its constructor and its position.
fn instance_fields<'f>(
    head: &PatHead,
    fields: Fields<'f>,
) -> impl Iterator<Item = (&'f ImplicitBinder, (GlobalId, usize))> {
    let candidates = match head {
        PatHead::Con(these) | PatHead::As(_, these) => &these[..],
        PatHead::Sibling(_) | PatHead::Def(_) | PatHead::Rest => &[],
    };
    let of = move |c: &GlobalId| {
        let (c, all) = (*c, fields(*c).iter().enumerate());
        all.filter_map(move |(k, b)| Some((b.as_ref().filter(|b| b.instance)?, (c, k))))
    };
    candidates.iter().flat_map(of)
}

/// Each field `⦃x⦄` that the pattern of `head` passes over, or writes `⦃x = _⦄`, gets a name in `pats` that no text can write, as an argument does
/// ([`Scoped::name_the_instances_passed_over`]). Which constructor the pattern means is not known yet, so each that it may mean has its fields named.
pub(crate) fn name_the_fields(
    (head, at): (&PatHead, Span),
    pats: &mut Vec<ArgPat>,
    tk: Toks<'_>,
    fields: Fields<'_>,
) {
    for pat in pats.iter_mut() {
        if let ArgPat::Named(label, blank @ Pat::Anon(_)) = pat
            && label.instance
        {
            *blank = Pat::Var(tk.tokens().twin_of(tk.src(), label.tok));
        }
    }
    for (field, (c, k)) in instance_fields(head, fields) {
        // (a label is for the first field of its name)
        let first = !fields(c)[..k].iter().flatten().any(|b| b == field);
        let takes = |x: ArgLabel| first && field.takes(x, tk.text(x.tok));
        let (written, _) = ArgPat::written_and_passed_over(pats);
        if !(written.iter()).any(|p| matches!(p, ArgPat::Named(x, _) if takes(*x))) {
            let mut explicit = fields(c)[..k].iter().filter(|b| b.is_none()).count();
            let earlier = |p: &&ArgPat| match p {
                ArgPat::Explicit(_) => explicit.checked_sub(1).map(|it| explicit = it).is_some(),
                ArgPat::Named(x, _) => {
                    (fields(c)[..k].iter().flatten()).any(|b| b.takes(*x, tk.text(x.tok)))
                }
            };
            let before = written.iter().take_while(earlier).count();
            let tok = (tk.tokens()).field_passed_over(&field.name, (c.0, k, before), at);
            let instance = true;
            pats.push(ArgPat::Named(ArgLabel { tok, instance }, Pat::Var(tok)));
        }
    }
}

impl Scoped {
    /// [`name_the_fields`] in each of its own patterns.
    pub(super) fn name_the_fields_passed_over(&mut self, tk: Toks<'_>, fields: Fields<'_>) {
        let (mut args, mut todo): (Vec<&mut Vec<ArgPat>>, Vec<&mut Pat>) = Default::default();
        if let ScopedKind::Function { clauses, .. } = &mut self.kind {
            args.extend(clauses.iter_mut().filter_map(|c| match &mut c.lhs {
                ClauseLhs::Patterns { pats, .. } => Some(pats),
                ClauseLhs::Alias => None,
            }));
        }
        for tm in self.ast.terms_mut() {
            let Tm::Elim { cases, .. } = tm else { continue };
            for case in cases {
                name_the_fields((&case.con, case.con_span), &mut case.pats, tk, fields);
                args.push(&mut case.pats);
            }
        }
        loop {
            let each = args.drain(..).flatten();
            todo.extend(each.map(|(ArgPat::Explicit(p) | ArgPat::Named(_, p))| p));
            match todo.pop() {
                Some(Pat::Con { con, span, pats }) => {
                    name_the_fields((con, *span), pats, tk, fields);
                    args.push(pats);
                }
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {}
                None => return,
            }
        }
    }

    /// Whether it declares something `pub`. A function under a generated name is in no module's table.
    pub(super) fn declares_something_public(&self, tk: Toks<'_>) -> bool {
        let generated = |g: &Scoped| matches!(g.kind, ScopedKind::Function { name, .. } if matches!(tk.origin(name), Origin::Generated { .. }));
        let public = |g: &Scoped| !g.private && !generated(g);
        match &self.kind {
            ScopedKind::Mutual(members) => !self.private && members.iter().any(public),
            _ => public(self),
        }
    }

    /// The terms of its arena that are part of it.
    pub(super) fn terms_in_use(&self) -> Vec<&Tm> {
        let reached = self.ast.reached_from(self.roots());
        let all = self.ast.terms().zip(reached);
        all.filter_map(|(tm, reached)| reached.then_some(tm))
            .collect()
    }

    /// The names that it binds itself in `⦃ ⦄` or by `let instance`, in its parameters and patterns or in the given `terms` of its arena: not those of the groups below it. And whether it matches a constructor that has a field in `⦃ ⦄`.
    pub(super) fn instance_binders<'g>(
        &'g self,
        terms: impl IntoIterator<Item = &'g Tm>,
        fields: Fields<'_>,
    ) -> (Vec<TokIx>, bool) {
        let has_one = |head: &PatHead| instance_fields(head, fields).next().is_some();
        let mut matches_one = false;
        let (mut found, mut args): (Vec<TokIx>, Vec<&ArgPat>) = Default::default();
        let mut telescopes: Vec<&[Binder]> = self.modules.iter().map(|m| &m.1[..]).collect();
        match &self.kind {
            ScopedKind::Data(d) => telescopes.push(&d.params),
            ScopedKind::Record(r) => telescopes.push(&r.params),
            ScopedKind::Function { clauses, .. } => {
                for clause in clauses {
                    if let ClauseLhs::Patterns { pats, .. } = &clause.lhs {
                        args.extend(pats);
