// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holds antt to the bytes of a folder that the caller has hashed.

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;
use std::sync::OnceLock;

use antt_elab::message::WhyNot;
use antt_elab::plugin::Plugins;
use antt_elab::project as antt;
use antt_elab::session::Child;
use antt_elab::session::Kept;
use antt_elab::session::ModuleText;
use antt_elab::session::Modules;
use antt_elab::session::ProjectModules;
use antt_text::show::Mounts;

/// A library's files, one after another.
pub(crate) struct Texts {
    all: String,
    modules: BTreeMap<String, Range<usize>>,
}

impl Texts {
    /// `paths` has blanks between them, and `bytes` a zero after each file.
    pub(crate) fn new(library: &str, paths: &str, bytes: &[u8]) -> Option<Texts> {
        let (mut modules, mut start) = (BTreeMap::new(), 0);
        for path in paths.split_ascii_whitespace() {
            let end = start + bytes[start..].iter().position(|it| *it == 0)?;
            let name = format!("{library}.{}", path.strip_suffix(".antt")?.replace('/', "."));
            let name = name.strip_suffix(".Lib").unwrap_or(&name);
            if modules.insert(name.to_string(), start..end).is_some() {
                return None;
            }
            start = end + 1;
        }
        let all = std::str::from_utf8(bytes).ok()?.to_string();
        (start == all.len()).then_some(Texts { all, modules })
    }

    pub(crate) fn modules(&self) -> impl Iterator<Item = &String> {
        self.modules.keys()
    }

    fn of(&self, module: &str) -> Option<&str> {
        Some(&self.all[self.modules.get(module)?.clone()])
    }
}

#[derive(Clone, Default)]
pub(crate) struct Hashed {
    pub(crate) libraries: BTreeMap<String, Arc<Texts>>,
    /// The first module whose file has changed. antt may go on without one, so this fails the check.
    changed: Arc<OnceLock<String>>,
}

impl Hashed {
    pub(crate) fn intact(&self) -> Result<(), String> {
        self.changed.get().map_or(Ok(()), |name| Err(has_changed(name)))
    }

    pub(crate) fn over(&self, inner: ProjectModules) -> Over {
        let hashed = self.clone();
        Over { inner, hashed }
    }

    /// The module's text, if it is a hashed file's. It fails unless the folder still has a file for just those.
    fn text(&self, name: &str, has_file: bool) -> Result<Option<&str>, String> {
        let Some(texts) = name.split('.').next().and_then(|it| self.libraries.get(it)) else {
            return Ok(None);
        };
        let text = texts.of(name);
        if text.is_some() != has_file {
            return Err(self.note_change(name));
        }
        Ok(text)
