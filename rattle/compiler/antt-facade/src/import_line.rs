// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an author's import says, from antt's parser alone.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use antt_elab::cst;
use antt_elab::cst::Decl;
use antt_elab::cst::UseLeaf;
use antt_elab::layout::layout;
use antt_elab::names::Name;
use antt_elab::parse::parse;
use antt_elab::plugin::Plugins;
use antt_elab::plugin::names_in_term;
use antt_elab::span::Span;
use antt_elab::token::Guests;
use antt_elab::token::TokKind;
use antt_elab::token::Tokens;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::outline::Names;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::stacks::on_large_stack;
use crate::term::Snippet;

/// Where an operator takes an argument.
pub(crate) const HOLE: char = '◌';

/// What stands for the module, before its arguments. No import can have such a name, and it fits on any line
/// that has a path.
pub(crate) const APPLIED: &str = "M-";

pub(crate) type Words = BTreeSet<String>;

#[derive(Clone, Hash)]
pub(crate) struct Line {
    pub(crate) from: Path,
    /// What it gives to that module, if that is only levels.
    pub(crate) levels: Vec<Level>,
    /// Otherwise `APPLIED` with all the arguments.
    pub(crate) terms: Option<Snippet>,
    /// What the arguments name.
    pub(crate) words: Words,
    /// The levels and the binders among those.
    pub(crate) generics: Vec<String>,
    pub(crate) brings: Brings,
}

/// The greatest of a constant, and of some steps above each of these levels.
#[derive(Clone, Default, Hash)]
pub(crate) struct Level {
    pub(crate) constant: u32,
    pub(crate) above: BTreeMap<String, u32>,
}

#[derive(Clone, Hash)]
pub(crate) enum Brings {
    /// The module itself, under this name.
    Module(String),
    /// Some of its items, each with its name in a snippet.
    Items(Vec<(String, String)>),
    /// It is refused, since its library is an indirect dependency's.
    Nothing,
}

/// An import's module, the text of its `terms`, and each of its `words`. Any other text has no names.
pub fn names_in_import(text: &str) -> Names {
    let Some(line) = Line::read(text) else {
        return Names(Vec::new());
    };
    let terms = line.terms.map(|it| it.text).unwrap_or_default();
    let mut names = vec![line.from.names().join("."), terms];
    names.extend(line.words);
    Names(names)
}

/// What a snippet's path stands for, if an import brings its first name.
pub fn whole_paths(import: &str, path: &str) -> Names {
    let Some(line) = Line::read(import) else {
        return Names(Vec::new());
    };
    let (first, rest) = path.split_at(path.find('.').unwrap_or(path.len()));
    let from = line.from.names().join(".");

    Names(match &line.brings {
        Brings::Module(alias) if alias == first && !rest.is_empty() => vec![from + rest],
        Brings::Module(_) | Brings::Nothing => Vec::new(),
        Brings::Items(items) => {
            let called = items.iter().filter(|(_, alias)| alias == first);
            Vec::from_iter(called.map(|(item, _)| format!("{from}.{item}{rest}")))
        }
    })
}

impl Line {
    /// The text has to be one import, with no mark such as `pub`.
    pub(crate) fn read(text: &str) -> Option<Line> {
        let text = text.to_string();
        on_large_stack(move |stack| read_line(&text, stack))
    }

    pub(crate) fn may_be_used_by(&self, words: &Words) -> bool {
        let is_used = |name: &String| parts(name).all(|it| words.contains(it));
        match &self.brings {
            Brings::Module(alias) => is_used(alias),
            Brings::Items(items) => items.iter().any(|(_, alias)| is_used(alias)),
            Brings::Nothing => true,
        }
    }
}

/// The words of an operator, or else just the name.
pub(crate) fn parts(name: &str) -> impl Iterator<Item = &str> {
    name.split(HOLE).filter(|it| !it.is_empty())
}

/// The parts of each name that a term takes from the scope around it. Any name in a pattern may be one.
pub(crate) fn free_words(term: &Snippet) -> Option<Words> {
    let text = placed(term);
    on_large_stack(move |stack| free_words_in(&text, stack))
