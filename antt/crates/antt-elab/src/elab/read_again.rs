// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a printed type back, to find which of its implicit arguments have to be written (`antt_text::copy::Copier::asking`; spec §7.2).
//!
//! The print goes through the parser, the scope checker and the elaborator, as the type of a `let` at the place would.

use super::by_number::ByNumber;
use super::error::Limit;
use super::seen::Seen;
use super::{LevelKind, Place};
use crate::ast::{
    Ast, BinderId, BinderKind, GlobalId, Head, LamBinder, Passes, PatHead, Tm, TmRef,
};
use crate::fillings::tree::{Walk, unrenamed};
use crate::hash::Map;
use crate::scope::{GlobalKind, GlobalTable, Import};
use crate::span::Span;
use antt_terms::syntax::{Tm as K, TmId};
use antt_text::copy::{Reader, Reading, Settled, Site};
use antt_text::show::trial::{LeftOut, Trial, Word};
use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};

/// The steps that one reading may take.
const STEPS: u64 = 100_000;

/// How many readings the goals of one declaration may take. Its hovers have as many, and each context that is read for one counts.
pub(crate) const READINGS: u32 = 1024;

#[cfg(test)]
thread_local! {
    /// no print is read back, so that a test sees the rule
    pub(crate) static BY_THE_RULE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The context of a goal's record or a hover, for another run of the core that elaborates text in it.
#[derive(Clone, Debug)]
pub(crate) struct Around {
    pub kinds: Vec<LevelKind>,
    /// as [`super::NfSpec::assumed`]
    pub assumed: Vec<(TmId, u32)>,
    /// by level: the type, if it is known, and the value, each over the levels below
    pub entries: Vec<Entry>,
    pub ambient: Ambient,
}

pub(crate) type Entry = (Option<TmId>, Option<TmId>);

/// What the elaborator goes by at the place, beside the context.
#[derive(Clone, Debug)]
pub(crate) struct Ambient {
    /// What a look-up of an instance may find: variables, by their levels, and definitions. `None`: a later task cannot repeat it.
    #[allow(clippy::type_complexity)]
    pub(crate) candidates: Option<(Vec<u32>, Vec<(GlobalId, Passes)>)>,
    /// `candidates` are all that a look-up has here
    pub(crate) are_all: bool,
    /// other modules read the text
    pub(crate) public: bool,
    /// what a look-up reads
    pub(crate) instances: crate::records::Read,
    /// the levels of what the `elim`s around match on, which their cases may not use
    pub(crate) matched: Vec<u32>,
}

/// What the readers of one declaration's goals, or of its hovers, share.
pub(crate) struct Shared {
    /// how many of [`READINGS`] are left
    pub(crate) left: Cell<u32>,
    pub(crate) settled: Settled,
    /// the steps that reading entries again has taken
    pub(crate) spent: Cell<u64>,
    /// the entries of the blocks' parameters that were read for hovers, by level
    pub(crate) parameters: RefCell<Map<u32, Entry>>,
}

impl Default for Shared {
    fn default() -> Shared {
        Shared {
            left: READINGS.into(),
            settled: Default::default(),
            spent: Default::default(),
            parameters: Default::default(),
        }
    }
}

/// The reader of the prints in one context.
pub(crate) struct ReadsAgain<'a> {
    pub(crate) seen: Seen<'a>,
    pub(crate) around: Around,
    pub(crate) place: Place,
    pub(crate) level_names: Vec<std::sync::Arc<str>>,
    pub(crate) shared: &'a Shared,
    pub(crate) trees: RefCell<Walk<'a>>,
}

impl<'a> ReadsAgain<'a> {
    pub(crate) fn new(
        (seen, shared): (Seen<'a>, &'a Shared),
        around: Around,
        (place, level_names): (Place, Vec<std::sync::Arc<str>>),
    ) -> ReadsAgain<'a> {
        ReadsAgain {
            seen,
            around,
            place,
            level_names,
            shared,
            trees: RefCell::new(Walk::over(seen.terms(), &ByNumber, &unrenamed)),
        }
    }

    /// Whether `t` is small, and another task can evaluate it.
    pub(crate) fn may_read(&self, t: TmId) -> bool {
        let (ts, mut fit) = (self.seen.terms(), true);
        let mut look = |form| match form {
            K::Meta(_) => fit = false,
            _ => fit &= self.seen.holds_what_it_names(form),
        };
        is_small(ts, t) && {
            ts.for_each_reachable(&[t], |_, form| look(form));
            fit
        }
    }

    /// By level, whether it is one of these variables or one that their types and values name. `None`: the type of one is not known.
    pub(crate) fn with_all_they_name(&self, mut todo: Vec<u32>) -> Option<Vec<bool>> {
        let (ts, mut met) = (self.seen.terms(), vec![false; self.around.kinds.len()]);
        while let Some(l) = todo.pop() {
            let (ty, value) = self.around.entries[l as usize];
            if !std::mem::replace(&mut met[l as usize], true)
                && self.around.kinds[l as usize] == LevelKind::Term
            {
                for t in std::iter::once(ty?).chain(value) {
                    self.may_read(t).then_some(())?;
                    super::derived::free_levels(ts, t, l, &mut |named| todo.push(named));
                }
            }
        }
        Some(met)
    }

    /// What `word`, which is no variable, stands for at the head of a term.
    pub(crate) fn head(&self, word: Word) -> Option<Head> {
        use antt_text::copy::Referent;
        Some(match word {
            Word::Variable(_) => return None,
            Word::Item(it @ Referent::Con(_)) | Word::AtTheBlocks(it @ Referent::Con(_)) => {
                Head::Con(vec![self.seen.row_of(it)?])
            }
            // (twice, so that only the expected type tells which is meant)
            Word::Shared(it) => Head::Con(vec![self.seen.row_of(it)?; 2]),
            Word::Item(it) => Head::FromOutside(self.seen.row_of(it)?),
            Word::AtTheBlocks(it) => Head::global(self.seen.row_of(it)?),
        })
    }

    pub(crate) fn read(&self, trial: &Trial, t: TmId, depth: u32) -> Option<Reading> {
        use crate::message::antt_syntax::{LABELS, NAMES};
        let (body, left_out) = trial.text(NAMES, LABELS)?;
        let mut words = trial.words.clone();
        let ambient = trial.looks_up.then_some(&self.around.ambient);
        ambient.inspect(|it| self.seen.instances_are_read(it.instances.clone()));
        let candidates = match ambient {
            Some(ambient) => Some(ambient.candidates.as_ref()?),
            None => None,
        };
        let instances = candidates
            .iter()
            .flat_map(|it| &it.0)
            .filter(|l| **l < depth);
        let unnamed = instances.clone().map(|l| Word::Variable(*l));
        words.extend(unnamed.filter(|it| !trial.words.contains(it)));
        let mut named = Vec::new();
        super::derived::free_levels(self.seen.terms(), t, depth, &mut |l| named.push(l));
        let variable = |it: &Word| match it {
            Word::Variable(l) => Some(*l),
            _ => None,
        };
        named.extend(words.iter().filter_map(variable));
        // (an item of the blocks is applied to their variables)
        let at_the_blocks = |it: &Word| matches!(it, Word::AtTheBlocks(_) | Word::Shared(_));
        if trial.looks_up || words.iter().any(at_the_blocks) {
            named.extend(0..self.place.blocks.params().min(depth));
        }
        let named = self.with_all_they_name(named)?;
        let heads: Vec<Option<Head>> = words.iter().map(|it| self.head(*it)).collect();
        // A λ in front of the text binds each word, and the prelude's `Path`. Words for items are replaced after scope checking. A constructor can stand in a case, so it is
        // imported from a table with one row for each word instead.
        let (mut src, mut ids) = ("λ Path".to_string(), Vec::new());
        let path = BinderId::at(Span::new("λ ".len(), src.len()));
        let paths = antt_text::copy::Referent::Def(self.seen.definition_met("Prim.Path")?);
        let paths = self.head(Word::Item(paths))?;
        for (k, word) in words.iter().enumerate() {
            let kind = variable(word).map(|l| self.around.kinds[l as usize]);
            let (before, after) = match kind {
                Some(LevelKind::Dim) => (" (", " : 𝕀)"),
                Some(LevelKind::Cof) => (" (", " : 𝔽)"),
                _ => (" ", ""),
            };
            src.push_str(before);
            let name = match heads[k] {
                Some(Head::Con(_)) => "_".to_string(),
                _ => Trial::word(k),
            };
            let from = src.len();
            ids.push(BinderId::at(Span::new(from, from + name.len())));
            src.push_str(&name);
            src.push_str(after);
        }
        src.push_str(". ");
        let begins = src.len();
        src.push_str(&body);
        let levels = (self.level_names.iter().zip(0..))
            .filter_map(|(name, k)| Some((crate::names::Name::of_canonical(name).ok()?, k)));
        let levels: Vec<_> = levels.collect();
        let stack = self.seen.stack();
        crate::names::branded(|brand| {
            let mut names = crate::names::NameTable::new(&src, brand);
            let (stream, lines) = names.tokens_and_lines();
            let (whole, guests) = (
                Span::new(0, src.len()),
                crate::token::Guests::none_on(stack),
            );
            let toks = crate::token::lex_stretch(&src, whole, &[], lines, guests).ok()?;
            let toks = crate::layout::layout_term(&src, toks).ok()?;
            let too_deep = |it: bool| it.then(|| self.seen.limit_felt(Limit::Stack));
            let parsed = crate::parse::parse_term(&src, &toks, stream.end(), stack);
            let unparsed = |no: &crate::error::SyntaxError| {
                too_deep(no.kind == crate::error::SyntaxErrorKind::ResourceLimit);
            };
            let (tree, e) = parsed.inspect_err(unparsed).ok()?;
            stream.grow(toks);
            let (mut rows, file) = (GlobalTable::default(), crate::scope::FileId(u32::MAX));
            for k in 0..words.len() {
                rows.push(crate::scope::GlobalEntry {
                    name: Trial::word(k),
                    kind: GlobalKind::Con {
                        sort: GlobalId(k as u32),
                    },
                    site: crate::scope::Site { file, span: whole },
                });
            }
            let mut scoper = crate::scope::Scoper::new(&src, stream, &tree, file, &mut rows, stack)
                .with_lines(lines);
            scoper.lent_levels = &levels;
            for (k, head) in heads.iter().enumerate() {
                if let Some(Head::Con(_)) = head {
                    let lent = Import::lent_as(Trial::word(k), GlobalId(k as u32), None);
                    scoper.guest_global(&lent, whole).ok()?;
                }
            }
            let group =
                crate::build::Builder::alone(antt_terms::StackBudget::UNLIMITED).group(&[], &[]);
            let (mut group, node) = scoper.guest_term(e, group);
            drop(scoper);
            let unscoped = |no: &crate::scope::ScopeError| {
                too_deep(no.kind == crate::scope::ScopeErrorKind::ResourceLimit);
            };
            let root = group.raw_ref(&node.inspect_err(unscoped).ok()?);
            let ast = group.raw_ast();
            let (mut body, mut bound) = (root, 0);
            while bound <= ids.len() {
                let Tm::Lam(these, under) = ast.get(body) else {
                    return None;
                };
                (body, bound) = (*under, bound + these.len());
            }
            let mut whole_paths = Vec::new();
            for (tm, at) in ast.terms_mut().zip(0..) {
                match tm {
                    Tm::Head(Head::Local(id)) => {
                        let head = match ids.iter().position(|it| it == id) {
                            Some(k) if variable(&words[k]).is_some() => None,
                            Some(k) => Some(heads[k].as_ref()?),
