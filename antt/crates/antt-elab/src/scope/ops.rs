// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators in scope, and the resolution of an application sequence by them (spec §2.4).

use super::means::Dotted;
use super::*;

/// [`OpId`]s from here on index the sequence's [`Qualified`] operators, not the [`OpIndex`].
pub(super) const QUALIFIED: u32 = 1 << 31;

/// An operator whose first part is written behind a module, `a X.* b` (spec §2.4).
pub(super) struct Qualified {
    /// `X.◌*◌`
    pub(super) name: String,
    /// the same as a host may refuse it; none behind `package`
    path: Option<String>,
    /// with the first part as it is written, `X.*`
    pub(super) pattern: Vec<fixity::PatElem>,
    pub(super) info: OpInfo,
    pub(super) sites: Vec<LeadsTo>,
}

impl Qualified {
    pub(super) fn has_part(&self, text: &str) -> bool {
        (self.pattern.iter()).any(|it| matches!(it, fixity::PatElem::Part(part) if part == text))
    }

    /// Whether it begins with a hole, and its first part.
    pub(super) fn first(&self) -> (bool, &str) {
        match &self.pattern[..] {
            [fixity::PatElem::Part(part), ..] => (false, part),
            [_, fixity::PatElem::Part(part), ..] => (true, part),
            _ => unreachable!("holes and parts alternate"),
        }
    }
}

impl<'a, 't> Scoper<'a, 't> {
    /// Runs `read` on one sequence. An operator written behind a module counts in that sequence alone.
    pub(super) fn a_sequence<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let from = self.qualified.0.len();
        let around = std::mem::replace(&mut self.qualified.1, from);
        let read = read(self);
        self.qualified.0.truncate(from);
        self.qualified.1 = around;
        read
    }

    /// Whether `name` (written `text`, ending at `first` in `table`) begins an operator: the table has no `first`, but has operators that begin so. If so, records them for the rest of the
    /// sequence.
    #[inline(never)]
    pub(super) fn begins_an_operator(
        &mut self,
        (name, text, span): (Dotted<'_>, &str, Span),
        (table, first): (&ModuleExports, &str),
    ) -> SResult<bool> {
        if first.contains('.') || self.asked.has_a_row(table, first) {
            return Ok(false);
        }
        if (self.qualified.0[self.qualified.1..].iter()).any(|it| it.first().1 == text) {
            return Ok(true);
        }
        let all = self.asked.all_of(table).some_names().not_on_a_shelf();
        let from = |begin: String| {
            let from = all.partition_point(|row| row.spelling < begin);
            (all[from..].iter()).take_while(move |row| row.spelling.starts_with(&begin))
        };
        let begins_so = |row: &&Import| {
            atoms::atoms(&row.spelling).next() == Some(first)
                && fixity::is_operator_name(&row.spelling)
                && !row.spelling.contains('.')
        };
        let near = from(first.to_string()).chain(from(format!("{}{first}", atoms::HOLE)));
        let mut rows = Vec::from_iter(near.filter(begins_so));
        rows.dedup_by_key(|row| &row.spelling);
        let module = &text[..text.len() - first.len()];
        let before = &name.names[..name.names.len() - first.len()];
        for row in &rows {
            let recorded = self.resolutions.len();
            let Named::Term(head) = self.module_member(table, &row.spelling, span, name)? else {
                return Ok(false);
            };
            let head = grp!(self).raw_ref(&head);
            let Tm::Head(head) = ast!(self).get(head).clone() else {
                unreachable!("a row is a head");
            };
            let leads_to = |it: Resolution| LeadsTo {
                site: it.site,
                item: it.item,
            };
            let mut pattern = fixity::pattern(&row.spelling);
            let at = usize::from(pattern[0] == fixity::PatElem::Hole);
            pattern[at] = fixity::PatElem::Part(text.to_string());
            self.qualified.0.push(Qualified {
                name: format!("{module}{}", row.spelling),
                path: (!name.rooted).then(|| format!("{before}{}", row.spelling)),
                pattern,
                info: OpInfo {
                    head,
                    fixity: row.fixity,
                    declarable: fixity::Declarable::Import,
                },
                sites: self.resolutions.drain(recorded..).map(leads_to).collect(),
            });
        }
        Ok(!rows.is_empty())
    }

    /// The operators usable here, for a sequence that began when `watermark` locals were in
    /// scope (see [`OpsHere`]); `self.locals.len()` for right here.
    pub(super) fn ops_at(&self, watermark: usize) -> OpsHere<'_, 't> {
        OpsHere {
            index: &self.ops,
            watermark: (watermark as u32).into(),
            locals: &self.locals,
            pending: &self.pending,
            frames: &self.frames,
            opened: &self.opened,
            qualified: &self.qualified.0[self.qualified.1..],
            globals: self.globals.looks().for_words_and_the_editor(),
            toks: self.toks,
            file: self.file,
            last: Default::default(),
        }
    }

    /// The value an `open` projects from, built afresh in the group's arena: its head as a variable
    /// (by its binder's id) or a global, then its projections.
    pub(super) fn openee_term(&mut self, k: u32, span: Span) -> crate::build::Node {
        let o = self.opened[k as usize].clone();
        let from = self.group_mut().nodes();
        let mut t = match o.head {
            OpenedHead::Local(level) => {
                let var = self.locals[level].var;
                self.group_mut().local(var, span)
            }
            OpenedHead::Global(g) => self.group_mut().global(g, span),
            OpenedHead::Where(f) => {
                (self.group_mut()).where_ref(crate::names::NameRef::of_name_tok(f), span)
            }
        };
        for p in o.projs {
            // (a `.f` token is not a name token; only its token number is kept)
            t = self
                .group_mut()
                .proj(t, crate::names::NameRef::of_name_tok(p), span);
        }
        self.group_mut().made_for_no_text(from);
        t
    }

    /// Rewrite the opened operators among the arena's nodes from `first` on into projections
    /// from their opened values (see [`Head::Opened`], [`Head::ProjOf`]).
    fn rewrite_opened(&mut self, first: usize) {
        for i in first..ast!(self).len() {
            let r = TmRef(i as u32);
            let Tm::OpApp {
                op: Head::Opened { k },
                parts,
                args,
            } = ast!(self).get(r).clone()
            else {
                continue;
            };
            let name = self.opened[k as usize].name;
            let at = ast!(self).span(r);
            let v = self.openee_term(k, at);
            // (the node it replaces was placed by the operator resolver, which still writes the
            // arena directly: the opened value goes in as a raw reference)
            let v = self.group_mut().raw_take(v, at);
            let op = Head::ProjOf { of: v, field: name };
            self.group_mut()
                .raw_ast()
                .replace(r, Tm::OpApp { op, parts, args });
        }
    }

    /// Resolve a classified sequence that began at `watermark` (spec §2.4), recording each
    /// applied operator's name parts against its declaration site(s).
    pub(super) fn resolve_seq(
        &mut self,
        watermark: usize,
        ReadSoFar { items, taken, .. }: ReadSoFar,
        span: Span,
    ) -> SResult<TmRef> {
        if items.iter().any(|it| matches!(it, SeqItem::Joins(..))) {
            return self.joined_in_a_term(&items, span);
        }
        // (where each Σ binder stands, and the depth beneath it)
        let binders: Vec<(u32, u32)> = (items.iter())
            .filter_map(|item| match item {
                SeqItem::SigmaBinder(_, depth, _, at) => Some((at.start, *depth)),
                _ => None,
            })
            .collect();
        let names_too = self.parts_that_are_names_too(&items);
        let behind = std::mem::take(&mut self.behind_a_block);
        // the resolver writes the group's arena while it reads the scope: the view of the scope is
        // written out here field by field ([`Self::ops_at`] would borrow all of `self`), so that the
        // arena can be lent beside it
        let ops = OpsHere {
            index: &self.ops,
            watermark: (watermark as u32).into(),
            locals: &self.locals,
            pending: &self.pending,
            frames: &self.frames,
            opened: &self.opened,
            qualified: &self.qualified.0[self.qualified.1..],
            globals: self.globals.looks().for_words_and_the_editor(),
            toks: self.toks,
            file: self.file,
            last: Default::default(),
        };
        let group = self
            .group
            .as_mut()
            .expect("a sequence is resolved inside a group");
        let first_new = group.raw_ast_ref().len();
        let r = fixity::resolve(group.raw_ast(), &ops, items, span, self.stack);
        group.raw_synced();
        // an opened name applied as an operator: the field projected from the opened value
        // (docs/surface-syntax.md §2.2 "record", open). Also after a refusal: a probe leaves its nodes in the arena
        self.rewrite_opened(first_new);
        let r = r.map_err(|e| self.with_the_name_that_the_part_hides(e))?;
        if !behind.is_empty() {
            let later = r.uses.iter().flat_map(|(_, parts)| parts.iter().skip(1));
            let later: crate::hash::Set<&Span> = later.collect();
            if let Some(at) = behind.iter().find(|at| !later.contains(at)) {
                return self.err(*at, Plain::GoesOnBehindADoBlock);
            }
        }
        let ops = self.ops_at(watermark);
        let taken = taken.into_inner();
        if !taken.is_empty() {
            let closing = fixity::closing_among(&ops, &r.uses);
            let misread =
                |(part, closes, _): &&_| Some(closing.binary_search(part).is_ok()) != *closes;
            if let Some((.., name)) = taken.iter().find(misread) {
                return self.argument_or_call(*name);
            }
        }
        let mut rows = Vec::new();
        for (op, parts) in &r.uses {
            if let (false, Some(part)) = (binders.is_empty(), parts.first()) {
                let before = binders.partition_point(|(at, _)| *at < part.start);
                let depth = binders[..before].last().map(|(_, depth)| *depth);
                fixity::Operators::answer_beneath(&ops, depth.unwrap_or(watermark as u32));
            }
            let in_scope = op.0 < QUALIFIED;
            if let Some((at, (part, usable))) = parts
                .iter()
                .find_map(|at| Some((at, names_too.get(&at.start)?)))
                && in_scope
                && ops.reads_without(*op, &|k| {
                    (parts.get(k)).is_some_and(|at| names_too.contains_key(&at.start))
                })
            {
                return self.finds_cold(*at, |_| {
                    crate::matter::scope::Finding::NamePartIsANameToo {
                        name: Self::name_spelling(part),
                        operator: Self::name_spelling(ops.index.name(*op)),
                        the_name_is_refused_here: !usable,
                    }
                });
            }
            if in_scope && !matches!(ops.winner(*op), Winner::Local(..)) {
                let (name, at) = (ops.index.name(*op), parts.first().copied().unwrap_or(span));
                self.refuse_hidden(name, name, at)?;
                // (a nearer module has the name)
                if self.frames.means(name).is_none() && self.lookup_pending(name).is_none() {
                    return self.err(at, self.is_not_in_scope(name));
