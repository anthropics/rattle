// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names that an author brings into scope for their snippets.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::mem;
use std::sync::Arc;

use crate::import_line::Brings;
use crate::import_line::Line;
use crate::import_line::free_words;
use crate::module::Module;
use crate::module::tactics_module;
use crate::project::Path;
use crate::term::Snippet;

/// Snippets and imports go by their location ids.
#[derive(Clone, Default, Hash)]
pub(crate) struct Imports {
    written: BTreeMap<u32, Line>,
    /// Each snippet's imports, in the order in which they were added.
    served: BTreeMap<u32, Vec<u32>>,
}

impl Imports {
    pub(crate) fn add_snippet(&mut self, snippet: u32) {
        self.served.entry(snippet).or_default();
    }

    pub(crate) fn refuse(&mut self, is_indirect: impl Fn(&Path) -> bool) {
        for line in self.written.values_mut() {
            if is_indirect(&line.from) {
                line.brings = Brings::Nothing;
            }
        }
    }

    /// Of an import of this module.
    pub(crate) fn location_id(&self, module: &Path) -> Option<u32> {
        let mut all = self.written.iter();
        all.find_map(|(id, line)| (line.from == *module).then_some(*id))
    }

    pub(crate) fn serving(&self, snippet: u32) -> impl Iterator<Item = (&u32, &Line)> {
        let all = self.served.get(&snippet).into_iter().flatten();
        all.filter_map(|import| self.written.get_key_value(import))
    }

    /// Those whose names it may use, by itself or through a later one's arguments.
    pub(crate) fn used_by(
        &self,
        snippet: &Snippet,
        is_hidden: impl Fn(&str) -> bool,
    ) -> BTreeMap<u32, &Line> {
        let (mut words, mut used) = (free_words(snippet).unwrap_or_default(), BTreeMap::new());
        words.retain(|word| !is_hidden(word));

        let serving = Vec::from_iter(self.serving(snippet.location_id));
        for (&id, line) in serving.into_iter().rev() {
            if line.may_be_used_by(&words) {
                words.extend(line.words.iter().cloned());
                used.insert(id, line);
            }
        }
        used
    }

    /// Whether a snippet may use a name that is imported at the logic's level.
    pub(crate) fn give_logic_level(&self, snippet: &Snippet) -> bool {
