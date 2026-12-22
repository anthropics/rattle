



















                        && !left.trim_end().ends_with('×')
                        && right.trim_start().starts_with(')')
                        == self.lookup_local(name).map(|(k, _)| k as u32)
                        name: Self::name_spelling(part),
                        operator: Self::name_spelling(ops.index.name(*op)),
                        the_name_is_refused_here: !usable,
                    && (!relisted || self.ops.is_listed_as_bound(id)),
                    && self.ops.innermost_local(id)
                    && self.ops.is_listed_as_bound(id),
                    (parts.get(k)).is_some_and(|at| names_too.contains_key(&at.start))
                    .bind_top(op.into(), Visible::Where(at), &mut self.ops);
                    .frames
                    .get(..e.span.start as usize)?
                    .last()
                    .split_whitespace()
                    a_name_too(text).map(|usable| (span.start, (text.clone(), usable)))
                    at_the_end
                    crate::matter::scope::Finding::NamePartIsANameToo {
                    declarable: fixity::Declarable::Import,
                    false => declared.is_some() || local || refused,
                    fixity: row.fixity,
                    head,
                    return self.err(at, self.is_not_in_scope(name));
                    rows.push((p, site));
                    true => declared.is_some_and(|it| self.may_head_a_pattern(&it.it)),
                    }
                "antt's list of operators in scope disagrees with the names in scope about `{name}`{}, after `{name}` was bound or went out of scope",
                "antt's list of operators in scope disagrees with the names in scope about `{name}`{}; found by the full check {found}",
                "antt's list of operators in scope is missing `{}`, which is in scope{}; found by the full check {found}",
                && !row.spelling.contains('.')
                && fixity::is_operator_name(&row.spelling)
                && in_scope
                && ops.reads_without(*op, &|k| {
                &mut e.message,
                (self.group_mut()).where_ref(crate::names::NameRef::of_name_tok(f), span)
                ..
                .bind_top_untold("◌⊗◌".into(), Visible::Where(at)),
                .filter(|v| !matches!(v, Visible::Ambiguous(_)))
                .filter(|v| !self.pattern_mode || self.may_head_a_pattern(v))
                .find_map(|at| Some((at, names_too.get(&at.start)?)))
                .frames
                .group_mut()
                .iter()
                .map(|v| self.name_that_a_part_hides(part, &v))
                .proj(t, crate::names::NameRef::of_name_tok(p), span);
                .raw_ast()
                .replace(r, Tm::OpApp { op, parts, args });
                // (a nearer module has the name)
                _ => None,
                _ => None,
                args,
                at_the_end: true,
                begun,
                bound.expect("the innermost block already binds the planted operator");
                continue;
                crate::matter::parse::Note::SlipOfForm { slip },
                fixity::Operators::answer_beneath(&ops, depth.unwrap_or(watermark as u32));
                for &p in parts {
                if self.frames.means(name).is_none() && self.lookup_pending(name).is_none() {
                info: OpInfo {
                item: it.item,
                let (name, at) = (ops.index.name(*op), parts.first().copied().unwrap_or(span));
                let at = parts.first().copied().unwrap_or(span);
                let before = binders.partition_point(|(at, _)| *at < part.start);
                let bound = self
                let depth = binders[..before].last().map(|(_, depth)| *depth);
                let var = self.locals[level].var;
                name.expect("one more is bound than was met"),
                name: format!("{module}{}", row.spelling),
                None => {
                op: Head::Opened { k },
                parts,
                path: (!name.rooted).then(|| format!("{before}{}", row.spelling)),
                pattern,
                return Ok(false);
                return self.argument_or_call(*name);
                return self.err(*at, Plain::GoesOnBehindADoBlock);
                return self.finds_cold(*at, |_| {
                self.group_mut().local(var, span)
                self.in_module()
                self.in_module()
                self.in_module()
                self.is_refused_beside_an_operator(part),
                self.lookup_local(part).is_some(),
                self.ops.is_bound_at(id, self.locals.len() as u32) == here
                self.ops.is_bound_at(id, self.locals.len() as u32) == self.binds_operator(name)
                self.push_local(Some(op), at, self.span(at), LocalKind::Term, false);
                self.refuse_a_bundle(g, parts.first().copied().unwrap_or(span))?;
                self.refuse_for_the_host(Dotted::plain(path), at)?;
                self.refuse_hidden(name, name, at)?;
                self.src
                SeqItem::Part { text, span } => {
                SeqItem::SigmaBinder(_, depth, _, at) => Some((at.start, *depth)),
                site: it.site,
                sites: self.resolutions.drain(recorded..).map(leads_to).collect(),
                Some(_) => left.trim_end().ends_with('('),
                unreachable!("a row is a head");
                |(part, closes, _): &&_| Some(closing.binary_search(part).is_ok()) != *closes;
                || brought.is_some_and(|v| !matches!(v, Visible::Ambiguous(_)))
                || match self.pattern_mode {
                }
                }
                }
                }
                })
                });
                },
                };
            && match for_an_operand {
            (all[from..].iter()).take_while(move |row| row.spelling.starts_with(&begin))
            (ended_within.cloned()).filter(|_| right.trim_start().starts_with('→'));
            (self.lookup_frames(part))
            );
            );
            );
            );
            );
            + self.frames[FILE].names.len()
            + self.locals.len()
            + self.ops.len();
            + self.pending.len()
            .as_mut()
            .collect()
            .collect();
            .expect("a sequence is resolved inside a group");
            .filter(|word| self.ops_at(self.locals.len()).is_part(word));
            .filter_map(|item| match item {
            .filter_map(|item| match item {
            .flatten()
            .group
            .map(|word| word.trim_start_matches('('))
            .then(|| {
            // (a `.f` token is not a name token; only its token number is kept)
            // (the node it replaces was placed by the operator resolver, which still writes the
            // arena directly: the opened value goes in as a raw reference)
            [_, fixity::PatElem::Part(part), ..] => (true, part),
            [fixity::PatElem::Part(part), ..] => (false, part),
            _ => None,
            _ => None,
            _ => None,
            _ => unreachable!("holes and parts alternate"),
            assert!(
            assert!(
            atoms::atoms(&row.spelling).next() == Some(first)
            bound.extend(f.operators());
            bound.extend(l.name.as_deref().filter(|n| is_op(n)));
            bound.extend(Some(p.name.as_str()).filter(|n| is_op(n)));
            counts.then_some(local || !refused)
            crate::parse::noting(
            else {
            f.names.contains_key(name)
            file: self.file,
            file: self.file,
            for site in ops.sites(*op) {
            found::noting(&mut e.message, Note::CutByAnArrow { operators });
            found::noting(&mut e.message, Note::ThePartHidesAName { name });
            frames: &self.frames,
            frames: &self.frames,
            globals: self.globals.looks().for_words_and_the_editor(),
            globals: self.globals.looks().for_words_and_the_editor(),
            if in_scope && !matches!(ops.winner(*op), Winner::Local(..)) {
            if let (false, Some(part)) = (binders.is_empty(), parts.first()) {
            if let Head::Global(g, _) = fixity::Operators::info(&ops, *op).head {
            if let Some((.., name)) = taken.iter().find(misread) {
            if let Some((at, (part, usable))) = parts
            if let Some(at) = behind.iter().find(|at| !later.contains(at)) {
            if let Some(path) = ops.qualified(*op).and_then(|it| it.path.as_deref()) {
            index: &self.ops,
            index: &self.ops,
            items.first(),
            last: Default::default(),
            last: Default::default(),
            let (local, refused) = (
            let asked = |at| (self.header().imports).is_asked_for(part, refused || at > HEADER);
            let at = ast!(self).span(r);
            let at = usize::from(pattern[0] == fixity::PatElem::Hole);
            let brought = f.lines.imports.denotes(name);
            let closing = fixity::closing_among(&ops, &r.uses);
            let counts = self.lookup_pending(part).is_some()
            let declared = self.frames.means(part).filter(|it| asked(it.at));
            let from = all.partition_point(|row| row.spelling < begin);
            let head = grp!(self).raw_ref(&head);
            let here = bound.contains(name);
            let in_scope = op.0 < QUALIFIED;
            let later = r.uses.iter().flat_map(|(_, parts)| parts.iter().skip(1));
            let later: crate::hash::Set<&Span> = later.collect();
            let leads_to = |it: Resolution| LeadsTo {
            let misread =
            let mut pattern = fixity::pattern(&row.spelling);
            let name = bound.sorted().find(|n| !self.ops.has_met(n));
            let name = self.opened[k as usize].name;
            let name = self.ops.name(id);
            let name = self.ops.name(id);
            let Named::Term(head) = self.module_member(table, &row.spelling, span, name)? else {
            let op = Head::ProjOf { of: v, field: name };
            let r = TmRef(i as u32);
            let recorded = self.resolutions.len();
            let slip = crate::habits::Slip::Section;
            let Tm::Head(head) = ast!(self).get(head).clone() else {
            let Tm::OpApp {
            let v = self.group_mut().raw_take(v, at);
            let v = self.openee_term(k, at);
            locals: &self.locals,
            locals: &self.locals,
            met += usize::from(here);
            opened: &self.opened,
            opened: &self.opened,
            OpenedHead::Global(g) => self.group_mut().global(g, span),
            OpenedHead::Local(level) => {
            OpenedHead::Where(f) => {
            OpsFault::AnotherSlot => self.ops.move_innermost_local(op),
            OpsFault::BlockBinds => {
            OpsFault::IndexForgets => self.ops.unbind(op, Frame),
            OpsFault::IndexForgetsUntold => self.ops.forget_untold(op),
            OpsFault::IndexInvents => self.ops.bind(op, Frame),
            OpsFault::LayerDoesNotReport => self
            OpsFault::Listed(key) => self.ops.relist(op, key, true),
            OpsFault::LocalBinds => {
            OpsFault::LocalLeaves => self.truncate_locals(self.locals.len() - 1),
            OpsFault::Unlisted(key) => self.ops.relist(op, key, false),
            panic!(
            pattern[at] = fixity::PatElem::Part(text.to_string());
            pending: &self.pending,
            pending: &self.pending,
            qualified: &self.qualified.0[self.qualified.1..],
            qualified: &self.qualified.0[self.qualified.1..],
            return Ok(false);
            return Ok(true);
            return self.joined_in_a_term(&items, span);
            self.check_all_ops("before an expression");
            self.group_mut()
            self.ops_walked_in_all += self.ops_walked;
            self.ops_walks += 1;
            self.qualified.0.push(Qualified {
            self.record(p, site, ResKind::OperatorPart);
            self.src.get(..at).unwrap_or(""),
            self.src.get(at..).unwrap_or(""),
            Some(crate::matter::Matter::Scope(found)) => Some(&**found),
            Some(Finding::OperandMissingBeforeAPart { part, .. }) => Some(part.text()),
            Some(Finding::PartExpectedToContinue {
            Some(SeqItem::Operand(t)) if matches!(ast!(self).get(*t), Tm::PatVar(_) | Tm::PatAnon(_))
            steps += 1 + f.names.sum(|n, _| cost(n)) + f.lines.imports.sum(cost);
            steps += 1 + l.name.as_deref().map_or(0, cost);
            steps += cost(&p.name);
            steps += cost(name) + self.ops.listing_steps(id);
            t = self
            toks: self.toks,
            toks: self.toks,
            watermark: (watermark as u32).into(),
            watermark: (watermark as u32).into(),
            {
            || self.frames.outward().any(binds)
            || self.lookup_pending(name).is_some()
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
            } = ast!(self).get(r).clone()
            })
            })
            })
            }) => Some(begun),
            });
            };
            };
            };
            };
            };
        #[cfg(test)]
        &mut self,
        &mut self,
        (items.iter().skip(2 * usize::from(begins_with_a_variable)))
        (name, text, span): (Dotted<'_>, &str, Span),
        (self.module_name.as_ref()).map_or(String::new(), |m| format!(" in module {m}"))
        (self.pattern.iter()).any(|it| matches!(it, fixity::PatElem::Part(part) if part == text))
        (table, first): (&ModuleExports, &str),
        );
        );
        // (`while {n = 0}`, and `f y` beside `◌y◌`: the word before the error's place is a part)
        // (a walk visits at least these, whatever the previous one was charged: so the first walk of a
        // (an operator with an operand left out that fills a parenthesis, outside a pattern, may have been meant as a section; `×` has none)
        // (docs/surface-syntax.md §2.2 "record", open). Also after a refusal: a probe leaves its nodes in the arena
        // (not where two modules bring the spelling: the escaped name would be refused as ambiguous)
        // (The parser cuts a text at an arrow before the operators are resolved, so an operator that is begun left of one never meets its closing part.)
        // (where each Σ binder stands, and the depth beneath it)
        // an opened name applied as an operator: the field projected from the opened value
        // arena can be lent beside it
        // scope checker, and the first after a big import, waits until what is read covers a step for each)
        // the resolver writes the group's arena while it reads the scope: the view of the scope is
        // written out here field by field ([`Self::ops_at`] would borrow all of `self`), so that the
        e
        for (id, relisted) in self.ops.take_changed() {
        for (op, parts) in &r.uses {
        for (p, site) in rows {
        for f in self.frames.iter() {
        for i in first..ast!(self).len() {
        for id in (0..self.ops.len() as u32).map(OpId) {
        for l in self.locals.iter() {
        for p in o.projs {
        for p in self.pending.iter() {
        for row in &rows {
        group.raw_synced();
        if !behind.is_empty() {
        if !taken.is_empty() {
        if (self.qualified.0[self.qualified.1..].iter()).any(|it| it.first().1 == text) {
        if first.contains('.') || self.asked.has_a_row(table, first) {
        if items.iter().any(|it| matches!(it, SeqItem::Joins(..))) {
        if let Some(operators) = cut_by_an_arrow {
        if met != bound.len() {
        if self.ops_read.saturating_mul(OPS_CHECK_SHARE) >= self.ops_walked.max(at_least as u64) {
        let (left, right) = (
        let (op, at) = (OpsFault::OPERATOR, TokIx(0));
        let a_name_too = |part: &str| {
        let all = self.asked.all_of(table).some_names().not_on_a_shelf();
        let around = std::mem::replace(&mut self.qualified.1, from);
        let at = e.span.start as usize;
        let at_least = self.header().imports.len()
        let at_the_end = matches!(found, Some(Finding::OperandMissingAtTheEnd));
        let before = &name.names[..name.names.len() - first.len()];
        let before_it = (at_the_end || matches!(found, Some(Finding::BracesBeginAnOperand)))
        let begins_so = |row: &&Import| {
        let begins_with_a_variable = matches!(
        let behind = std::mem::take(&mut self.behind_a_block);
        let binders: Vec<(u32, u32)> = (items.iter())
        let binds = |(_, f): (_, &Frame<'_>)| {
        let cost = |n: &str| 1 + n.len() / 8;
        let cut_by_an_arrow =
        let ended_within = match found {
        let first_new = group.raw_ast_ref().len();
        let for_an_operand = match found {
        let found = match e.message.matter() {
        let from = self.group_mut().nodes();
        let from = self.qualified.0.len();
        let from = |begin: String| {
        let group = self
        let is_op = fixity::is_operator_name;
        let module = &text[..text.len() - first.len()];
        let mut bound: TextSet<&str> = TextSet::default();
        let mut e = ScopeError::from(e);
        let mut met = 0;
        let mut rows = Vec::from_iter(near.filter(begins_so));
        let mut rows = Vec::new();
        let mut steps = 0;
        let mut t = match o.head {
        let named = for_an_operand.or(before_it).and_then(|part| {
        let names_too = self.parts_that_are_names_too(&items);
        let near = from(first.to_string()).chain(from(format!("{}{first}", atoms::HOLE)));
        let o = self.opened[k as usize].clone();
        let ops = OpsHere {
        let ops = self.ops_at(watermark);
        let r = fixity::resolve(group.raw_ast(), &ops, items, span, self.stack);
        let r = r.map_err(|e| self.with_the_name_that_the_part_hides(e))?;
        let read = read(self);
        let section = !self.pattern_mode
        let taken = taken.into_inner();
        match &self.pattern[..] {
        match what {
        Ok(!rows.is_empty())
        Ok(r.tm)
        OpsHere {
        read
        ReadSoFar { items, taken, .. }: ReadSoFar,
        rows.dedup_by_key(|row| &row.spelling);
        self.check_ops(items);
        self.group_mut().made_for_no_text(from);
        self.lookup_local(name).is_some()
        self.ops_read += items as u64;
        self.ops_read = 0;
        self.ops_walked = steps as u64;
        self.qualified.0.truncate(from);
        self.qualified.1 = around;
        self.rewrite_opened(first_new);
        span: Span,
        t
        use crate::matter::scope::{Finding, Note};
        use optable::Layer::Frame;
        watermark: usize,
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(name) = named {
        } else if section {
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cfg(test)]
    #[cfg(test)]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    ) -> SResult<bool> {
    ) -> SResult<TmRef> {
    ///
    /// (by its binder's id) or a global, then its projections.
    /// (not an ambiguous set)? [`Scoper::check_all_ops`] works out the same for every spelling at once;
    /// [`Scoper::check_ops`], run as at the start of a sequence of `items` items.
    /// [`Self::refuse_hidden`] refuses counts; else what the prelude brings unasked does not. In a pattern only a member of the group, a constructor or a `pattern abbrev`
    /// `" in module M"`, for a panic's message.
    /// `X.◌*◌`
    /// applied operator's name parts against its declaration site(s).
    /// binary search is not charged.
    /// change the two, and [`OpIndex`], together.
    /// Check the operator index against the scope where a sequence of `items` items begins: each
    /// Check, in one pass over the layers of the scope and one over the index, that the spellings
    /// Converts the operator parser's error into a scope error. When a name part stands where an operand was expected and a name of that
    /// count of what this walk visits (imported spellings, the names of the text's own block, locals,
    /// counts, and a word right after a leading variable is a part, since a variable takes no arguments.
    /// each check can miss.
    /// Each local, block, name and index entry visited costs a step, plus a step per eight bytes of a
    /// from their opened values (see [`Head::Opened`], [`Head::ProjOf`]).
    /// index as a bug in it might. The text must have a token: bindings are placed at its first.
    /// Is `name`, an operator-shaped spelling, bound right here as an operator, by the layers alone: a
    /// local, a pending member of the group, a block, or imports that denote one global or constructors
    /// name read, plus, for an entry, [`OpIndex::listing_steps`]. The logarithmic cost of sorting and
    /// Otherwise, where the text may have been meant as a section, adds how one is written ([`crate::habits::Slip::Section`]). And where an operator that
    /// pending members, index entries), [`Scoper::check_all_ops`] runs too. Not listed here is what
    /// Plant one event or fault for the tests of [`Scoper::check_ops`]. A fault leaves a layer or the
    /// Resolve a classified sequence that began at `watermark` (spec §2.4), recording each
    /// Rewrite the opened operators among the arena's nodes from `first` on into projections
    /// Runs `read` on one sequence. An operator written behind a module counts in that sequence alone.
    /// scope (see [`OpsHere`]); `self.locals.len()` for right here.
    /// sequence.
    /// spelling bound or unbound since the last call must agree with [`Scoper::binds_operator`], with
    /// spelling is in scope, adds how to write the name (`(part)`; spec §2.4, R1). Such a name can be in scope: a binder of that
    /// spelling is refused where it stands ([`Self::check_bindable`]), but a definition's, a constructor's or an `open` line's name is not.
    /// that the part maps hold just those that are bound; `found` says where, for the message.
    /// the innermost local, and, if the part maps changed for it, with them. When [`OPS_CHECK_SHARE`]
    /// The name parts among `items` that could also be read as names (spec §2.4, R1), by where each begins, each with whether the name can be used here. A name that
    /// The operators usable here, for a sequence that began when `watermark` locals were in
    /// the same as a host may refuse it; none behind `package`
    /// The value an `open` projects from, built afresh in the group's arena: its head as a variable
    /// times the items counted since the previous walk reaches both what that walk was charged and a
    /// was begun ran out of text at an arrow, `⌜ a ≡ b → c ≡ d ⌝`, says that the arrow ends it, and what to write. (Out of line: its caller recurses as deep as the text nests.)
    /// Whether `name` (written `text`, ending at `first` in `table`) begins an operator: the table has no `first`, but has operators that begin so. If so, records them for the rest of the
    /// Whether it begins with a hole, and its first part.
    /// which the index has bound right here are the operator-shaped names that a layer binds, and
    /// with the first part as it is written, `X.*`
    fn in_module(&self) -> String {
    fn parts_that_are_names_too(&self, items: &[SeqItem]) -> crate::hash::Map<u32, (String, bool)> {
    fn rewrite_opened(&mut self, first: usize) {
    fn with_the_name_that_the_part_hides(&self, e: fixity::FixityError) -> ScopeError {
    path: Option<String>,
    pub(crate) fn check_ops_as_at_a_sequence(&mut self, items: usize) {
    pub(crate) fn plant(&mut self, what: OpsFault) {
    pub(super) fn a_sequence<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
    pub(super) fn begins_an_operator(
    pub(super) fn binds_operator(&self, name: &str) -> bool {
    pub(super) fn check_all_ops(&mut self, found: &str) {
    pub(super) fn check_ops(&mut self, items: usize) {
    pub(super) fn first(&self) -> (bool, &str) {
    pub(super) fn has_part(&self, text: &str) -> bool {
    pub(super) fn openee_term(&mut self, k: u32, span: Span) -> crate::build::Node {
    pub(super) fn ops_at(&self, watermark: usize) -> OpsHere<'_, 't> {
    pub(super) fn resolve_seq(
    pub(super) info: OpInfo,
    pub(super) name: String,
    pub(super) pattern: Vec<fixity::PatElem>,
    pub(super) sites: Vec<LeadsTo>,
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
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The operators in scope, and the resolution of an application sequence by them (spec §2.4).
/// [`OpId`]s from here on index the sequence's [`Qualified`] operators, not the [`OpIndex`].
/// An operator whose first part is written behind a module, `a X.* b` (spec §2.4).
impl Qualified {
impl<'a, 't> Scoper<'a, 't> {
pub(super) const QUALIFIED: u32 = 1 << 31;
pub(super) struct Qualified {
use super::*;
use super::means::Dotted;
}
}
}
