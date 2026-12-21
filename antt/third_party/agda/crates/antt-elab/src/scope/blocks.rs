// Modified by Anthropic, 2026-12-15

//! A block of declarations, group by group: marks, `unfolding` lines, and how checking continues after a refused group.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// Scope-check a block's declarations in order, handing each group to `admit` as it completes
    /// so that later declarations see its names. The file is one such block ([`Scoper::file`], which
    /// also has what the session kept admitted at the end). A group
    /// that fails scope checking is recorded and skipped (`recovering`), a `module _` block whose
    /// header is refused is skipped whole and a refused `mutual` block likewise (each of their
    /// declarations reported); a refused `use` or `mod` line, an anonymous module's
    /// fixities clashing at its exit, or the stack probe still stops it.
    pub(super) fn block(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        self.block_decls(decls, admit, true)
    }

    /// For a signature `name` with no clause beneath it: whether a clause further down `decls`
    /// (from `from`, the first declaration after the signature) looks like one of its clauses by
    /// its tokens, is not as well explained as a clause of the signature it stands under, and
    /// comes before any second signature of `name`. If so, what stands between, worded for the
    /// message: the name of the first declaration in between (or "an `import`", "another
    /// declaration") and how many more. A guess for the wording only: nothing is re-grouped.
    fn clauses_apart(&self, decls: &[DeclId], from: usize, name: TokIx) -> Option<String> {
        let cst = self.cst;
        let want = self.text(name);
        // (the signature each later clause stands under, as the grouping will read it)
        let mut under: Option<TokIx> = None;
        let mut m = from;
        while m < decls.len() {
            match cst.decl(self.unwrap_private(decls[m]).1) {
                cst::Decl::Sig { name: n, .. } if self.text(*n) == want => return None,
                cst::Decl::Sig { name: n, .. } => under = Some(*n),
                cst::Decl::Def { .. } => {
                    if self.clause_names(decls[m], name)
                        && !under.is_some_and(|u| self.clause_names(decls[m], u))
                    {
                        break;
                    }
                }
                cst::Decl::Fixity(_) => {}
                _ => under = None,
            }
            m += 1;
        }
        if m == decls.len() || m == from {
            return None;
        }
        let first = match self.group_names(decls[from]) {
            Some(ns) if !ns.is_empty() => format!(
                "`{}`'s declaration",
                crate::names::shown(&self.text(ns[0].0))
            ),
            _ => match cst.decl(self.unwrap_private(decls[from]).1) {
                cst::Decl::Open(..) => "an `open`".to_string(),
                _ => "another declaration".to_string(),
            },
        };
        // (count what stands between by declaration, a signature's own clauses with it)
        let between = (from..m)
            .filter(|&i| {
                !matches!(
                    cst.decl(self.unwrap_private(decls[i]).1),
                    cst::Decl::Def { .. } | cst::Decl::Fixity(_)
                )
            })
            .count();
        Some(match between {
            0 | 1 => first,
            k => format!("{first} and {} more", k - 1),
        })
    }

    /// Whether `d` (under any marks) looks like a clause of `name` by its tokens: in prefix
    /// form its first item, in operator form its name parts in order among the items.
    fn clause_names(&self, d: DeclId, name: TokIx) -> bool {
        let cst = self.cst;
        let mut d = d;
        while let cst::Decl::Marked { inner, .. } = cst.decl(d) {
            d = *inner;
        }
        let cst::Decl::Def { lhs, .. } = cst.decl(d) else {
            return false;
        };
        let cst::Expr::Seq(items) = cst.expr(*lhs) else {
            return false;
        };
        let want = self.text(name);
        if !atoms::has_a_hole(want) {
            return matches!(items.first(), Some(Item::Name(t)) if self.text(*t) == want);
        }
        let names: Vec<&str> = items
            .iter()
            .filter_map(|i| match i {
                Item::Name(t) => Some(self.text(*t)),
                _ => None,
            })
            .collect();
        names.first().is_some_and(|n| *n == want) || {
            let mut it = names.iter();
            atoms::atoms(want).all(|p| it.any(|n| *n == p))
        }
    }

    /// [`Self::block`]; `collect` false when the block's fixity declarations are in its frame
    /// already (a `module _` body: its header collected them before reading the telescope).
    pub(super) fn block_decls(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
        collect: bool,
    ) -> SResult<Vec<Scoped>> {
        let cst = self.cst;
        // fixities may precede what they name, and those written among constructors or fields
        // belong to the enclosing block: collect the block's first
        for &d in if collect { decls } else { &[] } {
            if let Err(e) = self.collect_fixities(d) {
                if self.in_mutual {
                    return Err(e);
                }
                self.errors.push(e);
            }
        }
        // (each member of a `mutual` block sees the constructors of all)
        for &d in if self.in_mutual { decls } else { &[] } {
            if let cst::Decl::Data(dd) = cst.decl(self.unwrap_private(d).1) {
                self.join_those_of_their_names(dd);
            }
        }
        let mut out = Vec::new();
        let mut k = 0;
        let base_private = self.in_private;
        while k < decls.len() {
            // (a group begins. What a refused group, block or `module _` header before it bound is not its own. A `mutual` block
            // is one group.)
            if !self.in_mutual {
                self.rebound.clear();
                self.bound = Default::default();
                self.patterns_read.clear();
                self.if_unused.clear();
            }
            let (marks, inner) = self.marks(decls[k]);
            let private = marks.private;
            self.in_private = base_private || private;
            self.in_unfoldable = marks.unfoldable.is_some();
            if let Some(e) = self.misplaced_mark(&marks, inner) {
                if self.in_mutual {
                    return Err(e);
                }
                // (the declaration is still scoped, without a mark it cannot take and with a repeated mark counted once,
                // so that later declarations can use its names)
                self.errors.push(e);
            }
            // (the header stands above every declaration: the first that is no line of it ends it)
            let header_has_ended = !cst.decl(inner).is_of_the_header();
            if header_has_ended {
                self.read_the_globs(decls)?;
            }
            if !self.header_told && header_has_ended {
                self.shares_names = true;
                self.share_constructors_with_the_header();
                self.tell_of_the_header(decls, true, admit)?;
                self.enter_refused_leaves(decls, admit);
                self.read_the_empty_groups();
            }
            if !self.in_the_body && header_has_ended && !cst.decl(inner).is_the_module_line() {
                self.in_the_body = true;
                out.extend(self.read_the_lines_that_waited(admit)?);
            }
            match cst.decl(inner) {
                cst::Decl::Fixity(_) => k += 1,
                // (one that stands where it belongs is taken with its signature, below)
                cst::Decl::Unfolding { kw, .. } => {
                    let e = ScopeError {
                        span: self.span(*kw),
                        message: match self.in_mutual {
                            true => Plain::UnfoldingLineOfAMember.into(),
                            false => Plain::UnfoldingLineOutOfPlace.into(),
                        },
                        kind: ScopeErrorKind::Scope,
                    };
                    if self.in_mutual {
                        return Err(e);
                    }
                    self.errors.push(e);
                    k += 1;
                }
                cst::Decl::Sig {
                    name, levels, ty, ..
                } => {
                    // the function group: this signature and the clauses after it (a fixity
                    // line in between does not end it)
                    let mut j = k + 1;
                    // (the `unfolding` line stands directly under the signature)
                    let mut on_the_line: Vec<TokIx> = Vec::new();
                    while let Some(cst::Decl::Unfolding { kw, names }) =
                        decls.get(j).map(|d| cst.decl(*d))
                    {
                        // (in a `mutual` block the line is the block's)
                        if self.in_mutual {
                            return self.err(self.span(*kw), Plain::UnfoldingLineOfAMember);
                        }
                        if marks.axiom.is_some() {
                            return self.finds_cold(self.span(*kw), |s| {
                                crate::matter::scope::Finding::UnfoldingLineUnderAnAxiom {
                                    axiom: s.named_at(*name),
                                }
                            });
                        }
                        // (the names of a second line still count, so that the clauses are checked as they were meant)
                        if j > k + 1 {
                            self.errors.push(ScopeError {
                                span: self.span(*kw),
                                message: Plain::SecondUnfoldingLine.into(),
                                kind: ScopeErrorKind::Scope,
                            });
                        }
                        on_the_line.extend(names);
                        j += 1;
                    }
                    // (an axiom stands by itself, so that it has a report of its own, and the run's list names it)
                    if let (true, Some(word)) = (self.in_mutual, marks.axiom) {
                        return self.finds_cold(self.span(word), |_| {
                            crate::matter::scope::Finding::AxiomInAMutualBlock
                        });
                    }
                    // (so is what is said of the bodies)
                    if let (true, Some(word)) =
                        (self.in_mutual, marks.unfoldable.or(marks.abbreviation))
                    {
                        return self.finds_cold(self.span(word), |_| {
                            crate::matter::scope::Finding::MarkOnAMemberOfAMutualBlock {
                                mark: match marks.unfoldable {
                                    Some(_) => crate::matter::scope::MarkOfABody::Unfoldable,
                                    None => crate::matter::scope::MarkOfABody::Abbrev,
                                },
                            }
                        });
                    }
                    let mut clauses = Vec::new();
                    while j < decls.len() {
                        // (a clause under any number of marks is still a clause: below)
                        let mut d = decls[j];
                        let mut marked = Vec::new();
                        while let cst::Decl::Marked { kw, inner, .. } = cst.decl(d) {
                            marked.push(*kw);
                            d = *inner;
                        }
                        match cst.decl(d) {
                            cst::Decl::Def { .. } => {
                                // a mark goes on a signature; on a clause it would mean nothing, so it is
                                // an error there (the clause still counts, or its function would be
                                // missing a case)
                                for kw in marked {
                                    let f = crate::names::shown(&self.text(*name)).into_owned();
                                    let w = self.text(kw);
                                    let message = format!(
                                        "`{w}` goes on a signature (`{w} {f} : …`, once, above the clauses), not on a clause: remove it here"
                                    );
                                    let e = ScopeError {
                                        span: self.span(kw),
                                        message: message.into(),
                                        kind: ScopeErrorKind::Scope,
                                    };
                                    if self.in_mutual {
                                        return Err(e);
                                    }
                                    self.errors.push(e);
                                }
                                clauses.push(d);
                            }
                            cst::Decl::Fixity(_) => {
                                let (marks, inner) = self.marks(decls[j]);
                                if let Some(e) = self.misplaced_mark(&marks, inner) {
                                    if self.in_mutual {
                                        return Err(e);
                                    }
                                    self.errors.push(e);
                                }
                            }
                            _ => break,
                        }
                        j += 1;
                    }
                    let sig_span = self.span(*name).join(cst.expr_span(self.toks, *ty));
                    let names = [(*name, GlobalKind::Def, Some(sig_span))];
                    // no clause under the signature: if this function's clauses appear to stand
                    // further down the block, behind other declarations, say that here (the group
                    // that takes them in says the rest, at the clause)
                    let apart = if clauses.is_empty() && marks.axiom.is_none() {
                        self.clauses_apart(decls, j, *name)
                    } else {
                        None
                    };
                    let may_stand = admit.refused_bodies_stand() && !self.in_mutual;
                    let scoped = self.recovering(admit, &decls[k..j], &names, |s, admit| {
                        s.check_fresh_definition(*name)?;
                        if let (Some(_), Some(cst::Decl::Def { lhs, .. })) =
                            (marks.axiom, clauses.first().map(|c| cst.decl(*c)))
                        {
                            let at = cst.expr_span(s.toks, *lhs);
                            return s.finds_cold(at, |s| {
                                crate::matter::scope::Finding::AxiomWithClauses {
                                    axiom: s.named_at(*name),
                                }
                            });
                        }
                        if let Some(between) = &apart {
                            return s.err(s.span(*name), format!("`{0}`'s clauses stand apart from this signature, after {between}: a definition's clauses go directly below its signature — move those declarations above it{1}", crate::names::shown(&s.text(*name)), if s.in_mutual { ", or these clauses up: in this block a function may call those below it" } else { "; functions that call one another go into a `mutual` block, each with its clauses under its signature" }));
                        }
                        // (before the function's own name is in scope: nothing unfolds itself)
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let unfolding = s.unfolded(after, &on_the_line, &[*name])?;
                        let unfolding = s.with_the_blocks_lines(&marks, *name, unfolding);
                        let (axiom, sealing) = (marks.axiom.is_some(), marks.sealing(unfolding));
                        if !s.in_mutual {
                            s.in_hand = (s.in_private, sealing.clone());
                        }
                        let (header, marked) = ((*name, levels.as_ref(), *ty), (axiom, may_stand));
                        let mut g = s.function(header, &clauses, marked, admit)?;
                        // (an abbreviation with no line unfolds everywhere already)
                        if let (Some(word), Some(_), true) =
                            (marks.unfoldable, marks.abbreviation, on_the_line.is_empty())
                        {
                            return s.finds_cold(s.span(word), |s| {
                                crate::matter::scope::Finding::UnfoldableOnAnAbbreviationWithNoLine {
                                    name: s.named_at(*name),
                                }
                            });
                        }
                        // (a member of a `mutual` block says nothing of its own: the block does. An axiom's group says all that there is
                        // to say, and shows no body: [`crate::build::Group::axiom`])
                        if !s.in_mutual && !axiom {
                            g.sealing = sealing;
                            s.shows_no_private_definition(&mut g, s.in_private)?;
                        }
                        g.sealing.instance = marks.instance.is_some();
                        // (other modules see an axiom's signature as they see a definition's)
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        // (blocks read meanwhile have set it for their own declarations)
                        self.in_unfoldable = marks.unfoldable.is_some() || g.sealing.everywhere();
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k = j;
                }
                cst::Decl::Def { lhs, .. } => {
                    // a clause with no signature before it: say so and go on — naming, when it
                    // looks like a clause of a function declared further up this block, whose it is
                    let t = cst.expr_toks(*lhs).0;
                    let above = (0..k).rev().find_map(|i| {
                        match cst.decl(self.unwrap_private(decls[i]).1) {
                            cst::Decl::Sig { name: n, .. } if self.clause_names(decls[k], *n) => {
                                Some(*n)
                            }
                            _ => None,
                        }
                    });
                    let message = match above {
                        Some(n) => format!("this is a clause of `{0}`, whose signature stands further up with other declarations in between: a definition's clauses go directly below its signature — move those declarations above `{0}`'s signature", crate::names::shown(&self.text(n))),
                        None => "a definition needs its signature first (`f : A` on the line before its clauses)".to_string(),
                    };
                    let e = ScopeError {
                        span: self.span(t),
                        message: message.into(),
                        kind: ScopeErrorKind::Scope,
                    };
                    if self.in_mutual {
                        return Err(e);
                    }
                    self.errors.push(e);
                    k += 1;
                }
                cst::Decl::Data(dd) => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                        let g = s.data(dd)?;
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Record(rd) => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, admit| {
                        let g = s.record_decl(rd, admit)?;
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Ruleset { kw, name, list, .. } => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                        s.ruleset(*name, *list, private)
                    })?;
                    if let Some(mut g) = scoped {
                        (g.private, g.sealing.instance) = (private, self.text(*kw) == "instances");
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Bundle { name, names, .. } => {
                    let declared = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &declared, |s, _| {
                        s.check_fresh_definition(*name)?;
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let listed = s.unfolded(after, names, &[*name])?;
                        let listed = s.with_the_blocks_lines(&marks, *name, listed);
                        s.record_binding(*name, ResKind::Ruleset);
                        let mut g = s.new_group(None, true);
                        (listed.into_iter()).for_each(|(at, it)| g.unfold(it, at));
                        let mut g = (g
                            .bundle(crate::names::NameRef::of_name_tok(*name), s.span(*name)))
                        .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m))
                        .into_scoped();
                        s.shows_no_private_definition(&mut g, private)?;
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        self.in_unfoldable = true;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Mutual(b) => {
                    // a refused `mutual` block (outside another): the member the error is in —
                    // the item starting last at or before it, if that is a named member — carries
                    // it, the other members are reported not checked (naming that member), every
                    // member's names and fixities are entered, the stacks go back, the block goes on
                    let at = (
                        self.frames.len(),
                        self.locals.len(),
                        self.pending.len(),
                        self.levels.len(),
                    );
                    let modes = (
                        self.pattern_mode,
                        self.skip_fresh,
                        self.in_mutual,
                        self.in_private,
                    );
                    let recorded = self.written_so_far();
                    let mut scoped = self.sealed_mutual(&marks, &b.items, admit);
                    if let Ok(g) = &mut scoped
                        && let Err(e) = self
                            .shows_no_private_definition(g, false)
                            .and_then(|()| self.signature_shows_nothing_private(g, false))
                    {
                        scoped = Err(e);
                    }
                    // (as `recovering` does for a group: the block is given up as a refused one is, its first member carrying
                    // the note in place of an error)
                    if scoped.is_ok()
                        && !modes.2
                        && let Some(first) = self.names_one_declared_twice(recorded)
                    {
                        scoped = Err(ScopeError {
                            span: self.span(b.kw),
                            message: self
                                .not_checked_for(
                                    "its `mutual` block",
                                    first,
                                    "the block around it declares twice",
                                )
                                .into(),
                            kind: ScopeErrorKind::NotChecked,
                        });
                    }
                    match scoped {
                        Ok(mut g) => {
                            g.private = private;
                            // (the members have set it for themselves)
                            self.in_unfoldable =
                                marks.unfoldable.is_some() || g.sealing.everywhere();
                            out.extend(self.admit_and_declare(admit, g)?);
                        }
                        Err(e) if modes.2 => return Err(e),
                        Err(e) => {
                            self.frames.truncate(at.0, &mut self.ops);
                            self.truncate_locals(at.1);
                            self.truncate_pending(at.2);
                            self.levels.truncate(at.3);
                            (
                                self.pattern_mode,
                                self.skip_fresh,
                                self.in_mutual,
                                self.in_private,
                            ) = modes;
                            let items = self.mutual_items_flat(&b.items);
                            // the member the error is in: the item starting last at or before
                            // it — a clause counting for the signature above it — if that names
                            // a member (an `import`, a stray clause, a nested block name none)
                            let at_or_before =
                                |m: &DeclId| self.span(self.cst_decl_tok(*m)).start <= e.span.start;
                            let unnamed_item =
                                b.items.iter().rposition(&at_or_before).is_some_and(|j| {
                                    matches!(
                                        cst.decl(self.unwrap_private(b.items[j]).1),
                                        cst::Decl::Mutual(_)
                                            | cst::Decl::Module { .. }
                                            | cst::Decl::Use(_)
                                            | cst::Decl::Mod { .. }
                                            | cst::Decl::Open(_)
                                    )
                                });
                            let mut i = items
                                .iter()
                                .rposition(at_or_before)
                                .filter(|_| !unnamed_item);
                            while let Some(j) = i
                                && j > 0
                                && matches!(
                                    cst.decl(self.unwrap_private(items[j]).1),
                                    cst::Decl::Def { .. }
                                        | cst::Decl::Fixity(_)
                                        | cst::Decl::Unfolding { .. }
                                )
                            {
                                i = Some(j - 1);
                            }
                            let owner = i
                                .map(|j| items[j])
                                .and_then(|m| self.group_names(m).map(|ns| (m, ns)));
                            // (an error at the block's own marks or at its `unfolding` line, which stand before every member, is
                            // the first member's)
                            let first = (items.iter())
                                .find_map(|m| self.group_names(*m).map(|ns| (*m, ns)));
                            let body_begins = (b.items.iter())
                                .find(|d| !matches!(cst.decl(**d), cst::Decl::Unfolding { .. }))
                                .map(|d| self.span(self.cst_decl_tok(*d)).start);
                            let owner = match body_begins {
                                Some(at) if e.span.start < at => first,
                                _ => owner,
                            };
                            let because = match &owner {
                                Some((_, ns)) => format!(
                                    "refused with its `mutual` block: see `{}`",
                                    crate::names::shown(&self.text(ns[0].0))
                                ),
                                None => format!(
                                    "refused with its `mutual` block: {}",
                                    e.message.finding()
                                ),
                            };
                            if e.kind != ScopeErrorKind::NotChecked {
                                self.errors.push(e.clone());
                            }
                            if let Some((o, ns)) = &owner {
                                self.note_a_definition_declared_twice(ns);
                                let its = items.iter().skip_while(|it| *it != o).enumerate();
                                let its = its.take_while(|(k, it)| {
                                    *k == 0 || self.group_names(**it).is_none()
                                });
                                let its = Vec::from_iter(its.map(|it| *it.1));
                                self.may_miss_more(Some(ns[0].0), &its, &e);
                                self.in_private = modes.3 || self.unwrap_private(*o).0;
                                self.enter_failed_group(admit, *o, ns, &e);
                            }
                            for &m in &items {
                                if owner.as_ref().is_some_and(|(o, _)| *o == m) {
                                    continue;
                                }
                                self.in_private = modes.3 || self.unwrap_private(m).0;
                                match cst.decl(self.unwrap_private(m).1) {
                                    // (refused in the name pass, but its names are wanted all the same)
                                    cst::Decl::Module { params, body, .. } => {
                                        self.skip_module_body(
                                            admit,
                                            &mut vec![&params[..]],
                                            (None, &body.items),
                                            None,
                                            &because,
                                        )?;
                                    }
                                    _ => {
                                        let _ = self.skip_group(admit, m, None, &because);
                                    }
                                }
                            }
                            self.in_private = modes.3;
                            // the members' fixity lines join the block as they would have, unless
                            // they already did (an error past the block's name pass): a later use
                            // of a member operator is then "depends on", not "no fixity in scope"
                            self.skipped_fixities(&[], &items, false);
                        }
                    }
                    k += 1;
                }
                it @ cst::Decl::Module {
                    kw,
                    name: Some(name),
                    again,
                    body,
                    ..
                } if !again.is_empty() || self.is_a_later_part(*name) => {
                    self.probe(self.span(*kw))?;
                    let named = (*name, marks.public.is_some());
                    out.extend(self.block_goes_on(named, (it, &body.items), admit)?);
                    k += 1;
                }
                cst::Decl::Module {
                    kw,
                    own,
                    name,
                    levels,
                    params,
                    body,
                    ..
                } => {
                    self.errors
                        .extend(own.and_then(|it| self.not_the_files_name(it)));
                    // `module _` blocks nest, block → module → block: probed per level, located
                    // at the `module` keyword (a refused header skips the block — see `module`;
                    // a refused probe here stops the file)
                    self.probe(self.span(*kw))?;
                    // (a block's parameters are elaborated with a declaration that takes them, never on their own, and a `ruleset` or a bundle takes none)
                    let the_files = cst.decl(inner).is_the_module_line().then(|| self.span(*kw));
                    if !params.is_empty()
                        && the_files.is_none()
                        && name.is_none()
                        && !(body.items.iter()).any(|&d| self.takes_the_parameters(d))
                    {
                        self.errors.push(ScopeError {
                            span: self.span(*kw),
                            message: Plain::ModuleBlockDeclaresNothing.into(),
                            kind: ScopeErrorKind::Scope,
                        });
                    }
                    let head = (levels.as_ref(), &params[..], the_files);
                    out.extend(self.module(head, (*name, &body.items), admit)?);
                    k += 1;
                }
                cst::Decl::Use(u) if header_has_ended => {
                    let marks = (marks.public.is_some(), marks.unfoldable.is_some());
                    out.extend(self.late_line(u, marks, admit)?);
                    k += 1;
                }
                // (a line of the header: one that is refused stops the file, but see `refused_leaves`)
                cst::Decl::Use(u) => {
                    self.use_decl(u, &marks)?;
                    k += 1;
                }
                cst::Decl::Mod { name, .. } => {
                    self.mod_decl(*name, marks.public.is_some())?;
                    k += 1;
                }
                cst::Decl::Open(o) => {
                    // a refused `open` (it was checked whole before binding) is reported as a rejected
                    // group under its first item's name; the block goes on, and the users of its
                    // names are skipped (`enter_failed_open`; where it is the session that refuses, `opened_came_to_nothing`)
                    match self.open_line(o, false) {
                        Ok(OpenLine::OfABlock(g, value)) => {
                            out.extend(self.admit_an_open(admit, o, *g, value)?);
                        }
                        Ok(OpenLine::OfAClause(..)) => unreachable!("not asked for"),
                        Err(e) => {
                            self.enter_failed_open(admit, o, &e);
                            if e.kind != ScopeErrorKind::NotChecked {
                                self.errors.push(e);
                            }
                        }
                    }
                    k += 1;
                }
                cst::Decl::Marked { .. } => unreachable!("`marks` goes through every mark"),
            }
        }
        // (a file that is its header alone)
        self.read_the_globs(decls)?;
        self.read_the_empty_groups();
        if !self.waiting_lines.is_empty() {
            if !self.header_told {
                self.tell_of_the_header(decls, true, admit)?;
            }
            self.in_the_body = true;
            out.extend(self.read_the_lines_that_waited(admit)?);
        }
        self.in_private = base_private;
        Ok(out)
    }

    /// The refusal of `name` on the file's own line, `mod M … where`, if it is not the last name of the module's path, as its own text writes that.
    #[cold]
    fn not_the_files_name(&self, name: TokIx) -> Option<ScopeError> {
        let module = self.as_a_warning_says(self.module_name.as_deref()?);
        let written = Unmarked::of(self.text(name));
        let own = (module.rsplit('.').next()).filter(|it| *it != written.characters())?;
        let (module, own) = (crate::names::written(&module), crate::names::shown(own));
        let why = format!(
            "with nothing indented below it this line is the file's own, and the file is the module `{module}`: write `mod {own} … where`. To begin a named block, indent its declarations below this line"
        );
        self.err::<()>(self.span(name), why).err()
    }

    /// The file: its block of declarations, then the check that every fixity named something. Last, the `use` lines that antt advised on the way are spelled for the text: the
    /// scope checker's own, and through `admit` the session's. It is where the spelling is settled. Whoever advises a line names the module from a
    /// library's name on, and need not know what the file covers. (A text that a front end hands over has its lines as data, which meet no scope.)
    pub fn file(&mut self, decls: &'a [DeclId], admit: &mut dyn Admit) -> SResult<Vec<Scoped>> {
        let mut out = self.file_as_it_is_read(decls, admit);
        if self.mentioned.is_some() {
            admit.refused_too(std::mem::take(&mut self.missed));
            let mut loose = std::mem::take(&mut self.errors);
            let made = std::cell::OnceCell::new();
            let scope = || made.get_or_init(|| self.own_scope());
            for e in loose.iter_mut().chain(out.as_mut().err()) {
                e.message.spell_the_imports(&scope);
            }
            admit.the_advised_lines_go_by(&scope);
            self.errors = loose;
        }
        out
    }

    /// [`Self::file`], but for the last step.
    fn file_as_it_is_read(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        self.scan(decls);
        self.frames.cover(FILE, self.opened_by(decls));
        let out = self.block(decls, admit);
        self.check_all_ops("at the end of the file");
        // (also of a file that stopped: the groups before the stop are admitted all the same)
        admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
        self.tell_what_it_rebinds(admit);
        admit.ends(self.toks_view(), self.globals.for_the_session());
        let behind = |it: OpenedHere| match it.head {
            OpenedFrom::UsedBehind(all) if self.block_named(&it.name).is_some() => {
                all.paths.clone()
            }
            _ => Vec::new(),
        };
        let passed = self.used_in_force().into_iter().flat_map(behind);
        let own = passed.filter(|it| it.2.is_empty() && self.globals.file_of(it.0) == self.file);
        admit.blocks_pass_on(own.map(|it| (it.0, it.1)).collect());
        let out = out?;
        self.errors.append(&mut self.empty_groups_refused);
        self.refuse_unlike_marks();
        if let Err(e) = self.check_fixities_bound() {
            self.errors.push(e);
        }
        Ok(out)
    }

    /// A group that could not be scoped (`e`): enter its names — those not already visible —
    /// through [`Admit::unscoped`], which also reports the group under its head name, and declare
    /// them in the current block so that later declarations referring to them still resolve (but not a constructor whose name a `use` line brings and does not share). `d`: its declaration.
    ///
    /// A record's fields are entered with it ([`Self::fields_written`]), as a data type's constructors are. So whoever names a field of a record that was refused (`R.f`,
    /// `open r use {f}`) is skipped for the record's sake, and draws no error of its own.
    fn enter_failed_group(
        &mut self,
        admit: &mut dyn Admit,
        d: DeclId,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        e: &ScopeError,
    ) {
        // only names not already visible are entered: when the error was a duplicate name, the
        // earlier binding stands (also across an anonymous module's frames, whose names join the
        // enclosing block)
        // (only the file's own blocks count: a session import of that spelling — a prelude name
        // — is shadowable and must not keep this group's names out)
        let visible = |s: &Self, tok, kind: &_| match s.frames.joining(s.text(tok)).next() {
            // an enclosing module's parameter counts as visible too
            None => s.lookup_local(s.text(tok)).is_some(),
            Some(Visible::Cons(_)) => !matches!(kind, GlobalKind::Con { .. }),
            Some(_) => true,
        };
        // … and when the group's own first name is the duplicate (a second `data ℕ`), none of its
        // names is entered: its constructors must not join the first one's
        let mut fresh: Vec<(TokIx, GlobalKind, Option<Span>)> = match names.first() {
            Some((tok, kind, _)) if visible(self, *tok, kind) => Vec::new(),
            _ => names
                .iter()
                .filter(|(tok, kind, _)| !visible(self, *tok, kind))
                .copied()
                .collect(),
        };
        // (a field takes no name in the block, so no name of the block stands in its way)
        if matches!(fresh.first(), Some((_, GlobalKind::Record, _))) {
            fresh.extend(self.fields_written(d));
        }
        let group = names.first().map(|(t, _, _)| *t);
        let (marks, inner) = self.marks(d);
        let a_bundle = matches!(names, [(_, GlobalKind::Bundle, _)]);
        let set = matches!(self.cst.decl(inner), cst::Decl::Ruleset { kw, .. } if self.text(*kw) == "instances");
        let marked = (marks.pattern.is_some(), marks.instance.is_some() || set);
        self.globals.for_the_session().mark_ahead(&fresh, marked);
        let entered = admit.unscoped(
            self.toks_view(),
            self.globals.for_the_session(),
            self.file,
            group,
            &fresh,
            e,
        );
        for (tok, gid) in entered {
            if self.in_private {
                self.private_globals.insert(gid);
            }
            // (the mark is the text's, admitted or not: a line that passes the right on is not told that the mark is wanting)
            if self.in_unfoldable || a_bundle || marks.unfoldable.or(marks.abbreviation).is_some() {
                self.unfoldable_globals.insert(gid);
            }
            // (a constructor's name that a `use` line brings stays the line's: the clash may be what refused the group)
            let name = self.text(tok);
            let asked = |at| self.header().imports.is_asked_for(name, at > HEADER);
            let brought = (self.frames.means(name)).is_some_and(|it| !it.own && asked(it.at))
                && !self.in_a_named_block();
            let a_constructor = matches!(self.globals.get(gid).kind, GlobalKind::Con { .. });
            if !(brought && a_constructor) {
                if a_constructor {
                    self.joins_those_of_its_name(tok);
                }
                let _ = self.declare(tok, gid);
            }
        }
    }

    /// An `open` that was refused (`e`) is reported under its first item's name, as a group is by [`Self::enter_failed_group`]. The
    /// names that it would have brought, those that mean nothing here yet, are bound as the fields of a value that was not
    /// admitted, so that their users are skipped. Bound so, they leave with the block, as what an `open` brings does. The value's
    /// row has the first of those names, which is the name that a skipped user's error cites. The value is bound under no name.
    pub(super) fn enter_failed_open(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        e: &ScopeError,
    ) {
        self.enter_failed_names(admit, &o.using.items, e);
    }

    pub(super) fn enter_failed_names(
        &mut self,
        admit: &mut dyn Admit,
        items: &[cst::UsingItem],
        e: &ScopeError,
    ) {
        self.refused_a_line = true;
        let mut fresh: Vec<&cst::UsingItem> = Vec::new();
        for it in items {
            let name = self.text(it.local());
            if self.frames.joining(name).next().is_none()
                && (self.in_a_named_block() || self.lookup_blocks(name).is_none())
                && self.lookup_local(name).is_none()
                && !fresh.iter().any(|f| self.text(f.local()) == name)
            {
                fresh.push(it);
            }
        }
        let group = items.first().map(cst::UsingItem::local);
        let value: Vec<_> = (fresh.first().map(|it| (it.local(), GlobalKind::Def, None)))
            .into_iter()
            .collect();
        let entered = admit.unscoped(
            self.toks_view(),
            self.globals.for_the_session(),
            self.file,
            group,
            &value,
            e,
        );
        let Some(&(_, value)) = entered.first() else {
            return;
        };
        let bound: Vec<&str> = fresh.iter().map(|it| self.text(it.local())).collect();
        admit.a_refused_open_binds(&bound);
        self.in_force = Default::default();
        self.private_globals.insert(value);
        // (unless the block declares a fixity for it, a use in operator form is not checked: `fixity::Declarable::RefusedOpen`)
        for it in fresh {
            self.opened.push(Opened {
                field: Some(value),
                name: it.name,
                head: OpenedHead::Global(value),
                projs: Vec::new(),
                labels: Vec::new(),
                written: None,
                untyped: true,
                of_a_clause: false,
            });
            let (name, k) = (
                self.text(it.local()).to_string(),
                self.opened.len() as u32 - 1,
            );
            let bound = (self.frames).bind_top(name.clone(), Visible::Opened(k), &mut self.ops);
            if bound.is_ok() {
                let fixity = self.frames.fixity(self.frames.len() - 1, &name);
                self.opened[k as usize].written = Some((name, fixity));
            }
        }
    }

    /// The session refused the value of the `open` `o`, and has reported it: the value is of no record type, say. The names
    /// are bound already: they are `self.opened[first..]`. They are made the fields of a value that was not admitted, as
    /// [`Self::enter_failed_open`] binds them, so that their users are skipped and draw no error of their own.
    pub(super) fn opened_came_to_nothing(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        first: usize,
    ) {
        // (the parser refuses an empty list)
        let Some(item) = o.using.items.first().map(cst::UsingItem::local) else {
            return;
        };
        // (no group is named, so nothing is reported, and the error is never read)
        let unread = ScopeError {
            span: self.span(item),
            message: "".into(),
            kind: ScopeErrorKind::NotChecked,
