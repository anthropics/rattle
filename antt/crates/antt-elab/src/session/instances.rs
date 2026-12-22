









                        ArgPat::Explicit(_) => None,
                        ArgPat::Named(label, _) => Some(*label),
                        ArgPat::Named(label, Pat::Anon(_)) if label.instance => pattern(label),
                        args.extend(pats);
                        head_parts: Vec::new(),
                        k = binders.len().min(at + 1);
                        pat => pat,
                        pats.extend(instances(k, at).map(pattern));
                        pats: trailing,
                    (binders[*k].1).and_then(|x| ImplicitBinder::of(binders[*k].0, tk.text(x)));
                    (fields(c)[..k].iter().flatten()).any(|b| b.takes(*x, tk.text(x.tok)))
                    *alias = ClauseLhs::Patterns {
                    ..
                    _ => None,
                    ArgPat::Explicit(p) | ArgPat::Named(_, p) => todo.push(p),
                    ArgPat::Named(label, Pat::Var(name)) if label.instance => found.push(*name),
                    args.extend(cases.iter().flat_map(|c| &c.pats));
                    args.extend(pats);
                    args.push(pats);
                    if let ClauseLhs::Patterns { pats, .. } = &clause.lhs {
                    if let Some(at) = taken(k, label) {
                    instance: true,
                    LamBinder::Implicit { field, name } if field.instance => Some(*name),
                    let label = match &pat {
                    matches_one |= cases.iter().any(|c| has_one(&c.con));
                    matches_one |= has_one(con);
                    name_the_fields((con, *span), pats, tk, fields);
                    pat: LetPat::Instance(name),
                    pats.push(match pat {
                    taken(k, Some(field)).or(Some(k))
                    tok,
                    }
                    }
                    }
                    });
                    };
                .find(|k| binders[*k].0 == BinderKind::Explicit)
                .unwrap_or(binders.len())
                _ => None,
                _ => {}
                alias => {
                ArgPat::Explicit(_) => explicit.checked_sub(1).map(|it| explicit = it).is_some(),
                ArgPat::Named(x, _) => {
                args.push(&mut case.pats);
                binder.is_some_and(|it| it.takes(label, tk.text(label.tok)))
                ClauseLhs::Alias => None,
                ClauseLhs::Alias if trailing.is_empty() => {}
                ClauseLhs::Patterns { pats, .. } => pats.extend(trailing),
                ClauseLhs::Patterns { pats, .. } => Some(pats),
                for clause in clauses {
                for pat in std::mem::take(pats) {
                let binder =
                let tok = x.filter(|_| *kind == BinderKind::Instance)?;
                match arg {
                name_the_fields((&case.con, case.con_span), &mut case.pats, tk, fields);
                None => return (found, matches_one),
                None => return,
                Some(ArgLabel {
                Some(Pat::Con { con, pats, .. }) => {
                Some(Pat::Con { con, span, pats }) => {
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {}
                Some(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {}
                Tm::Elim { cases, .. } => {
                Tm::Lam(binders, _) => found.extend(binders.iter().filter_map(|b| match b {
                Tm::Lam(bs, _) if let [LamBinder::Implicit { field, .. }, ..] = bs[..] => {
                Tm::Let {
                Tm::Pi(binders, _) => telescopes.push(binders),
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => found.push(*name),
                })
                })),
            && label.instance
            (k..binders.len())
            *blank = Pat::Var(tk.tokens().twin_of(tk.src(), label.tok));
            .collect()
            _ => public(self),
            args.extend(clauses.iter_mut().filter_map(|c| match &mut c.lhs {
            binders.extend(these.iter().map(|b| (b.kind, b.name)));
            for arg in args.drain(..) {
            for case in cases {
            if let ClauseLhs::Patterns { pats, .. } = &mut clause.lhs {
            let before = written.iter().take_while(earlier).count();
            let by_a_lambda = match ast.get(clause.body) {
            let each = args.drain(..).flatten();
            let earlier = |p: &&ArgPat| match p {
            let for_its_block = last.filter(|_| !clause.where_.is_empty());
            let instance = true;
            let last = (k..until).rfind(|k| binders[*k].0 == BinderKind::Instance);
            let mut explicit = fields(c)[..k].iter().filter(|b| b.is_none()).count();
            let mut k = 0;
            let passed = binders[from.min(to)..to].iter();
            let Tm::Elim { cases, .. } = tm else { continue };
            let tok = (tk.tokens()).field_passed_over(&field.name, (c.0, k, before), at);
            let trailing: Vec<ArgPat> = instances(k, until).map(pattern).collect();
            let until = by_a_lambda.unwrap_or(explicit_from(k));
            let until = until.min(on_the_left.max(before_a_lambda)).max(k);
            match &mut clause.lhs {
            match tm {
            match todo.pop() {
            match todo.pop() {
            None => Some(explicit_from(k)),
            on_the_left = on_the_left.max(for_its_block.map_or(k, |last| last + 1));
            passed.filter_map(|(kind, x)| {
            pats.push(ArgPat::Named(ArgLabel { tok, instance }, Pat::Var(tok)));
            reached.push((k, until));
            rest = *cod;
            return;
            return;
            ScopedKind::Data(d) => telescopes.push(&d.params),
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Mutual(_) | ScopedKind::Open { .. } | ScopedKind::Ruleset { .. } => {}
            ScopedKind::Mutual(members) => !self.private && members.iter().any(public),
            ScopedKind::Record(r) => telescopes.push(&r.params),
            Some(label) => (k..explicit_from(k)).find(|k| {
            todo.extend(each.map(|(ArgPat::Explicit(p) | ArgPat::Named(_, p))| p));
            }
            }
            }
            }
            }
            }
            }
            }
            })
            }));
            }),
            };
            };
        &'g self,
        // (a label is for the first field of its name)
        // (The position that is taken by a label, or by what has none, from `k` on. A label that fits nothing is the elaborator's to refuse.)
        // (What one clause names on its left, or its `where` block is to have, is an argument of them all, which a λ of another can then not name.)
        // per clause: the position after its patterns, and the first after that which is explicit or which its body's λ names
        all.filter_map(move |(k, b)| Some((b.as_ref().filter(|b| b.instance)?, (c, k))))
        all.filter_map(|(tm, reached)| reached.then_some(tm))
        fields: Fields<'_>,
        for (clause, (k, until)) in clauses.iter_mut().zip(reached) {
        for clause in clauses.iter_mut() {
        for tm in self.ast.terms_mut() {
        for tm in terms {
        found.extend(binders.filter_map(|b| b.name.filter(|_| b.kind == BinderKind::Instance)));
        if !(written.iter()).any(|p| matches!(p, ArgPat::Named(x, _) if takes(*x))) {
        if instances(0, binders.len()).next().is_none() {
        if let ArgPat::Named(label, blank @ Pat::Anon(_)) = pat
        if let ScopedKind::Function { clauses, .. } = &mut self.kind {
        let (ast, mut binders, mut rest) = (&self.ast, Vec::new(), *ty);
        let (c, all) = (*c, fields(*c).iter().enumerate());
        let (mut args, mut todo): (Vec<&mut Vec<ArgPat>>, Vec<&mut Pat>) = Default::default();
        let (mut found, mut args): (Vec<TokIx>, Vec<&ArgPat>) = Default::default();
        let (written, _) = ArgPat::written_and_passed_over(pats);
        let all = self.ast.terms().zip(reached);
        let before_a_lambda = reached.iter().map(|it| it.1).min().unwrap_or(0);
        let binders = telescopes.into_iter().flatten();
        let explicit_from = |k: usize| {
        let first = !fields(c)[..k].iter().flatten().any(|b| b == field);
        let generated = |g: &Scoped| matches!(g.kind, ScopedKind::Function { name, .. } if matches!(tk.origin(name), Origin::Generated { .. }));
        let has_one = |head: &PatHead| instance_fields(head, fields).next().is_some();
        let instances = |from: usize, to: usize| {
        let mut matches_one = false;
        let mut on_the_left = 0;
        let mut reached = Vec::with_capacity(clauses.len());
        let mut telescopes: Vec<&[Binder]> = self.modules.iter().map(|m| &m.1[..]).collect();
        let mut todo = Vec::new();
        let pattern = |label: ArgLabel| ArgPat::Named(label, Pat::Var(twin(label)));
        let public = |g: &Scoped| !g.private && !generated(g);
        let reached = self.ast.reached_from(self.roots());
        let ScopedKind::Function { ty, clauses, .. } = &mut self.kind else {
        let taken = |k: usize, label: Option<ArgLabel>| match label {
        let takes = |x: ArgLabel| first && field.takes(x, tk.text(x.tok));
        let twin = |label: ArgLabel| tk.tokens().twin_of(tk.src(), label.tok);
        loop {
        loop {
        match &self.kind {
        match &self.kind {
        PatHead::Con(these) | PatHead::As(_, these) => &these[..],
        PatHead::Sibling(_) | PatHead::Def(_) | PatHead::Rest => &[],
        terms: impl IntoIterator<Item = &'g Tm>,
        while let Tm::Pi(these, cod) = ast.get(rest) {
        {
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
        };
        };
        };
        };
    (head, at): (&PatHead, Span),
    ) -> (Vec<TokIx>, bool) {
    /// [`name_the_fields`] in each of its own patterns.
    /// Each `⦃x⦄` of its signature that a clause's left-hand side passes over, or writes `⦃x = _⦄`, gets a name there that no text can write: so whoever reads the clause binds it, and every reading by one name.
    /// The names that it binds itself in `⦃ ⦄` or by `let instance`, in its parameters and patterns or in the given `terms` of its arena: not those of the groups below it. And whether it matches a constructor that has a field in `⦃ ⦄`.
    /// The terms of its arena that are part of it.
    /// What lies further on is bound where the body is checked.
    /// Whether it declares something `pub`. A function under a generated name is in no module's table.
    ArgLabel, ArgPat, Binder, BinderKind, GlobalId, ImplicitBinder, LamBinder, LetPat, Pat,
    candidates.iter().flat_map(of)
    fields: Fields<'_>,
    fields: Fields<'f>,
    for (field, (c, k)) in instance_fields(head, fields) {
    for pat in pats.iter_mut() {
    head: &PatHead,
    let candidates = match head {
    let of = move |c: &GlobalId| {
    PatHead, Tm,
    pats: &mut Vec<ArgPat>,
    pub(super) fn declares_something_public(&self, tk: Toks<'_>) -> bool {
    pub(super) fn instance_binders<'g>(
    pub(super) fn name_the_fields_passed_over(&mut self, tk: Toks<'_>, fields: Fields<'_>) {
    pub(super) fn name_the_instances_passed_over(&mut self, tk: Toks<'_>) {
    pub(super) fn terms_in_use(&self) -> Vec<&Tm> {
    tk: Toks<'_>,
    }
    }
    }
    }
    }
    }
    }
    };
    };
) -> impl Iterator<Item = (&'f ImplicitBinder, (GlobalId, usize))> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the session reads off a group, and writes into its copy, for the look-up of instances (spec §4.11a).
/// ([`Scoped::name_the_instances_passed_over`]). Which constructor the pattern means is not known yet, so each that it may mean has its fields named.
/// Each field `⦃x⦄` that the pattern of `head` passes over, or writes `⦃x = _⦄`, gets a name in `pats` that no text can write, as an argument does
/// The `⦃x⦄` among the fields of the constructors that `head` may be, each with its constructor and its position.
/// The binders of a constructor's fields.
fn instance_fields<'f>(
impl Scoped {
pub(crate) fn name_the_fields(
pub(crate) type Fields<'f> = &'f dyn Fn(GlobalId) -> &'f [Option<ImplicitBinder>];
use crate::ast::{
use crate::names::Origin;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::TokIx;
}
}
}
};
