// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the names in a text that the editor shows (a goal, a type, a signature, a message) and where each is declared. What antt prints reads back where it is
//! shown, so names are looked up in the file's tables. This is no scope check, and a name may lead to several items.

#![expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for the editor's answers: nothing that is saved goes by it"
)]

mod contents;
pub use contents::Member;

use super::{FILE, SurfaceAnalysis};
use crate::ast::GlobalId;
use crate::elab::{KernelRef, Table};
use crate::hash::{Map, TextMap};
use crate::scope::{Brought, FileId, GlobalKind, LeadsTo, Site};
use crate::session::{self, ModuleReport};
use crate::span::Span;
use crate::token::{Rw, TokKind, Token};
use antt_ide::{Analysis, DefSite, TokenKind};
use antt_terms::globals::ItemRef;
use antt_terms::syntax::Tm;
use std::ops::Range;

/// The session that an analysis was made in ([`super::Surface::keeping_the_session`]).
pub(super) struct Kept {
    pub(super) globals: antt_terms::Globals,
    pub(super) table: Table,
    pub(super) modules: Vec<ModuleReport>,
    pub(super) plugins: crate::plugin::Plugins,
    pub(super) stack: antt_terms::StackBudget,
    /// [`session::Checked::file`]
    pub(super) file: FileId,
    pub(super) header: Vec<Brought>,
    /// the table's rows by name, without escapes; an operator also under each of its parts
    pub(super) rows: std::cell::OnceCell<TextMap<String, Vec<GlobalId>>>,
    pub(super) signatures: std::cell::RefCell<Map<FileId, Map<Site, String>>>,
}

/// A declared thing, for the analysis that gave it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemShown(GlobalId);

/// A name in a text that is shown.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NameShown {
    /// its bytes in that text
    pub span: antt_ide::Span,
    pub kind: TokenKind,
    /// where it is declared or bound; empty if unknown
    pub sites: Vec<DefSite>,
    /// what it may mean, each with its whole name; none for a variable or a module
    pub items: Vec<(ItemShown, String)>,
}

/// What a text's names are looked up against: a place in this file, or the imported item whose signature it is.
#[derive(Clone, Copy)]
enum Among {
    Here(u32),
    Declared(GlobalId),
}

/// A bracket that is open.
#[derive(Default)]
struct Open {
    /// the braces of a record
    has_labels: bool,
    past_a_colon: bool,
    /// the record of the value that heads the group, once that is read
    head: Option<Option<GlobalId>>,
    past_its_head: bool,
}

impl SurfaceAnalysis {
    /// The names in `term`, a term or type that antt shows of the place `offset` of the file: one form of a goal there, the type or value of an entry, a hover's type, the signature of the item there.
    /// Empty unless the session was kept.
    pub fn names_shown(&self, offset: u32, term: &str) -> Vec<NameShown> {
        // (a signature is in the names of its own module)
        let mut declared = (self.items_at(offset).into_iter()).filter_map(|it| self.declared(it));
        if let Some((_, names)) = declared.find(|it| it.0 == term) {
            return names;
        }
        let all = 0..term.len();
        self.read(term, std::slice::from_ref(&all), Among::Here(offset))
    }

    /// The same of what `message` quotes between backticks.
    pub fn names_quoted(&self, offset: u32, message: &str) -> Vec<NameShown> {
        let ticks = Vec::from_iter(message.match_indices('`').map(|it| it.0));
        let one = |[from, to]: &[usize; 2]| {
            let quoted = from + 1..*to;
            self.read(message, std::slice::from_ref(&quoted), Among::Here(offset))
        };
        ticks.as_chunks().0.iter().flat_map(one).collect()
    }

    /// The signature that hover shows for `item`, and the names in it.
    pub fn declared(&self, ItemShown(g): ItemShown) -> Option<(String, Vec<NameShown>)> {
        let kept = self.kept.as_ref()?;
        let site = kept.site(g);
        let text = (self.shown.get(&site).cloned())
            .or_else(|| kept.as_written(site))
            .or_else(|| kept.as_admitted(g))?;
        let among = match site.file == FILE {
            true => Among::Here(site.span.start),
            false => Among::Declared(g),
        };
        let label = (text.strip_prefix('(')).and_then(|it| it.split_once(") "));
        let label = label.filter(|(module, _)| !module.contains(' '));
        let from = label.map_or(0, |(module, _)| module.len() + 3);
        // (the heads of the blocks around it bind names of the signature)
        let (tail, end) = (" -- under ", text.len());
        let cut = text.find(tail).unwrap_or(end);
        let parts = [(cut + tail.len()).min(end)..end, from..cut];
        let mut names = self.read(&text, &parts, among);
        names.sort_by_key(|it| it.span.start);
        Some((text, names))
    }

    /// What the name at `offset` of the file means.
    pub fn items_at(&self, offset: u32) -> Vec<ItemShown> {
        let items = self.refs_at(offset).iter().filter_map(|r| r.item);
        items.map(ItemShown).collect()
    }

    /// The name or operator that heads the type of the term at `offset`, of a function's type the result. `None` where no name does.
    pub fn head_of_the_type(&self, offset: u32) -> Option<NameShown> {
        use super::refine::parts;
        let (kept, hover) = (self.kept.as_ref()?, self.hover(offset)?);
        let (ty, names) = match (hover.instantiated, self.items_at(offset).first()) {
            (None, Some(item)) => self.declared(*item)?,
            (here, _) => {
                let ty = here.unwrap_or(hover.declared);
                let names = self.names_shown(offset, &ty);
                (ty, names)
            }
        };
        let stated = *parts(parts(&ty, " -- ").first()?, " in ").last()?;
        let result = *parts(parts(stated, " : ").last()?, " → ").last()?;
        let at = |part: &str| (part.as_ptr() as usize - ty.as_ptr() as usize) as u32;
        let named = |word: &&str| names.iter().find(|it| it.span.start == at(word));
        let words = parts(result, " ");
        let is_a_part = |it: &&NameShown| it.kind == TokenKind::OperatorPart;
        let level = |it: &&NameShown| {
            let its = |(whole, _): &&(std::sync::Arc<str>, _)| **whole == *it.items[0].1;
            (kept.table.home.fixities.iter().find(its)).map(|(_, fixity)| fixity.level)
        };
        // (a closed operator, `∥ A ∥₁`, is a pair of brackets)
        let mut open: Vec<String> = Vec::new();
        let outside = |it: &&NameShown| {
            let word = &ty[it.span.start as usize..it.span.end as usize];
            let name =
                (it.items.first()).map_or("◌", |it| it.1.rsplit('.').next().unwrap_or("◌"));
            if name.starts_with('◌') || name.ends_with('◌') {
                return open.is_empty();
            }
            if open.last().is_some_and(|it| it == name) && name.ends_with(&format!("◌{word}")) {
                open.pop();
            } else if name.starts_with(&format!("{word}◌")) {
                open.push(name.to_owned());
            }
            false
        };
        let parts = words.iter().filter_map(named).filter(is_a_part);
        let loosest = parts.filter(outside).min_by_key(level);
        let head = loosest.or_else(|| named(words.first()?));
        head.filter(|_| !words.contains(&"×")).cloned()
    }

    /// The names in these `parts` of `text`. What a part binds outside all brackets holds in the later parts.
    fn read(&self, text: &str, parts: &[Range<usize>], among: Among) -> Vec<NameShown> {
        use TokKind::{Dot, LBrace, LInstance, LParen, Name, ProjName, QName, Semi};
        let Some(kept) = &self.kept else {
            return Vec::new();
        };
        let plain = without_marks(text);
        let tokens = Vec::from_iter(parts.iter().flat_map(|it| tokens_of(&plain, it.clone())));
        let (mut all, mut open) = (Vec::new(), Vec::<Open>::new());
        // (each with the depth of brackets at which it holds)
        let mut bound: Vec<(&str, usize)> = Vec::new();
        let (mut under_a_binder, mut in_a_pattern, mut after_record) = (false, false, false);
        // (the record of the value before a projection, if it is known)
        let mut record = None;
        for (k, t) in tokens.iter().enumerate() {
            let kind = |at: usize| tokens.get(at).map(|it| it.kind);
            let (word, depth, before) = (t.span.text(&plain), open.len(), record.take());
            let is_bound = |word: &str| bound.iter().any(|it| it.0 == word);
            match t.kind {
                TokKind::Rw(Rw::Lambda) => under_a_binder = true,
                // (`∀ i. φ`, by whatever name)
                TokKind::Name | TokKind::QName
                    if !under_a_binder
                        && [kind(k + 1), kind(k + 2)] == [TokKind::Name, Dot].map(Some) =>
                {
                    under_a_binder = true;
                }
                Dot | TokKind::Eof => under_a_binder = false,
                TokKind::Rw(Rw::Record) => after_record = true,
                TokKind::Rw(Rw::Colon) => open
                    .last_mut()
                    .into_iter()
                    .for_each(|it| it.past_a_colon = true),
                TokKind::Rw(Rw::MapsTo) => in_a_pattern = false,
                LParen | LBrace | LInstance | TokKind::Rw(Rw::LBrack | Rw::Bar) => {
                    if t.kind == TokKind::Rw(Rw::Bar) {
                        bound.retain(|it| it.1 < depth);
                    } else {
                        let has_labels = t.kind == LBrace && std::mem::take(&mut after_record);
                        open.push(Open {
                            has_labels,
                            ..Open::default()
                        });
                    }
                    // (a case of an `elim`, and no face)
                    let ends = |it: &&Token| {
                        matches!(
                            it.kind,
                            TokKind::Rw(Rw::MapsTo | Rw::Eq | Rw::Bar | Rw::RBrack)
                        )
                    };
                    in_a_pattern |= matches!(t.kind, TokKind::Rw(_))
                        && (tokens[k + 1..].iter().find(ends))
                            .is_some_and(|it| it.kind == TokKind::Rw(Rw::MapsTo));
                    continue;
                }
                TokKind::RParen
                | TokKind::RBrace
                | TokKind::RInstance
                | TokKind::Rw(Rw::RBrack) => {
                    record = open.pop().and_then(|it| it.head).flatten();
                    bound.retain(|it| it.1 <= open.len());
                }
                ProjName => {
                    let label = Span::new(t.span.start as usize + 1, t.span.end as usize);
                    record = self.field(kept, (&word[1..], label), before, &mut all);
                }
                Name => {
                    let (last, next) = (k.checked_sub(1).and_then(kind), kind(k + 1));
                    let is_a_label = matches!(next, Some(TokKind::Rw(Rw::Eq | Rw::Colon)))
                        && matches!(last, Some(LBrace | Semi | LInstance));
                    let (first, after) = (
                        tokens[..k]
                            .iter()
                            .rfind(|it| it.kind != Name)
                            .map(|it| it.kind),
                        tokens[k..]
                            .iter()
                            .find(|it| it.kind != Name)
                            .map(|it| it.kind),
                    );
                    let in_a_group = matches!(first, Some(LParen | LBrace | LInstance))
                        && (after == Some(TokKind::Rw(Rw::Colon))
                            || first == Some(LBrace)
                                && after == Some(TokKind::RBrace)
                                && parts.len() > 1);
                    let is_typed = open.last().is_some_and(|it| it.past_a_colon);
                    let is_a_constructor = || {
                        let items = self.items(kept, word, among);
                        let kind = |g: &GlobalId| kept.table.whether_it_waits_or_not(*g).kind;
                        items
                            .iter()
                            .any(|g| matches!(kind(g), GlobalKind::Con { .. }))
                    };
                    if is_a_label && open.last().is_some_and(|it| it.has_labels) {
                        self.field(kept, (word, t.span), None, &mut all);
                    } else if is_a_label && next == Some(TokKind::Rw(Rw::Eq)) {
                    } else if in_a_group {
                        let names = antt_text::atoms::atoms(word).chain([word]);
                        bound.extend(names.map(|it| (it, depth - 1)));
                    } else if in_a_pattern && !is_a_constructor() {
                        let case = open.iter().rposition(|it| it.head.is_none()).unwrap_or(0);
                        bound.push((word, case.min(depth)));
                    } else if under_a_binder && !is_typed
                        || next == Some(Dot)
                        || last == Some(TokKind::Rw(Rw::Let))
                    {
                        bound.push((word, depth));
                    } else if !is_bound(word) {
                        record = self.path(kept, (word, t.span), among, &mut all);
                    }
                }
                QName => match word.split_once('.') {
                    Some((first, _)) if is_bound(first) => {
                        self.labels(kept, (word, t.span), 1, None, &mut all);
                    }
                    _ => record = self.path(kept, (word, t.span), among, &mut all),
                },
                _ => {}
            }
            if let Some(group) = open.last_mut() {
                group.past_its_head |= group.head.is_some() && t.kind != ProjName;
                if !group.past_its_head {
                    group.head = Some(record);
                }
            }
        }
        all
    }

    /// Adds a plain or dotted name. It returns the record type of the value that it names, if that is known.
    fn path(
        &self,
        kept: &Kept,
        (word, at): (&str, Span),
        among: Among,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        let ends = Vec::from_iter(word.match_indices('.').map(|it| it.0).chain([word.len()]));
        let upto = |end: usize| antt_ide::Span::new(at.start as usize, at.start as usize + end);
        if let Among::Here(offset) = among
            && let Some((site, ty)) = self.variable(&word[..ends[0]], offset)
        {
            all.push(NameShown {
                span: upto(ends[0]),
                kind: TokenKind::Variable,
                sites: site.map(DefSite::ThisFile).into_iter().collect(),
                items: Vec::new(),
            });
            let result = ty.and_then(|ty| super::refine::parts(ty, " → ").pop());
            let head = result.and_then(|ty| ty.split_whitespace().next());
            // (an unnamed record type's labels have no declaration)
            let from = 1 + usize::from(head == Some("record"));
            let record = head.and_then(|head| {
                let items = self.items(kept, head, among);
                items.into_iter().find_map(|g| kept.record_meant(g))
            });
            return self.labels(kept, (word, at), from, record, all);
        }
        let found = (ends.iter().enumerate().rev()).find_map(|(k, &end)| {
            let items = self.items(kept, &word[..end], among);
            (!items.is_empty()).then_some((k, end, items))
        });
        let Some((k, end, items)) = found else {
            let module = kept
                .header
                .iter()
                .find(|it| it.item.is_none() && it.spelling == word)?;
            all.push(NameShown {
                span: at.into(),
                kind: TokenKind::Module,
                sites: Vec::from_iter(self.def_site(module.site.into())),
                items: Vec::new(),
            });
            return None;
        };
        let record = kept.record_of_its_value(items[0]);
        // (a type or a constructor has no fields, so this is more likely a module of the same spelling)
        let kind = kept.table.whether_it_waits_or_not(items[0]).kind;
        let has_none = matches!(
            kind,
            GlobalKind::Sort | GlobalKind::Record | GlobalKind::Con { .. }
        );
        if has_none && end < word.len() {
            return None;
        }
        all.push(self.shown(kept, upto(end), &word[..end], items));
        self.labels(kept, (word, at), k + 1, record, all)
    }

    /// Adds the names of `word` from the `from`-th on, as projections of a value of `record`.
    fn labels(
        &self,
        kept: &Kept,
        (word, at): (&str, Span),
        from: usize,
        mut record: Option<GlobalId>,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        for label in word.split('.').skip(from) {
            let start = at.start as usize + (label.as_ptr() as usize - word.as_ptr() as usize);
            let span = Span::new(start, start + label.len());
            record = self.field(kept, (label, span), record, all);
        }
        record
    }

    /// Adds the field `label`: of `record` if that has it, else of each record that does.
    fn field(
        &self,
        kept: &Kept,
        (label, at): (&str, Span),
        record: Option<GlobalId>,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        let of = |g: &GlobalId| match kept.table.whether_it_waits_or_not(*g).kind {
            GlobalKind::Field { record, .. } => Some(record),
            _ => None,
        };
        let mut fields = Vec::from_iter(
            kept.named(label)
                .iter()
                .copied()
                .filter(|g| of(g).is_some()),
        );
        if fields.iter().any(|g| of(g) == record) {
