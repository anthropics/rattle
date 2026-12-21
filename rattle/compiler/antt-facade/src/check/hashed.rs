


























                return None;
            if modules.insert(name.to_string(), start..end).is_some() {
            let end = start + bytes[start..].iter().position(|it| *it == 0)?;
            let name = format!("{library}.{}", path.strip_suffix(".antt")?.replace('/', "."));
            let name = name.strip_suffix(".Lib").unwrap_or(&name);
            return Err(self.hashed.note_change(name));
            return Err(self.note_change(name));
            return Ok(None);
            start = end + 1;
            }
        (start == all.len()).then_some(Texts { all, modules })
        _ = self.changed.set(name.to_string());
        for path in paths.split_ascii_whitespace() {
        has_changed(name)
        if hashed.is_some_and(|it| *it != *text.src) {
        if text.is_some() != has_file {
        let (mut modules, mut start) = (BTreeMap::new(), 0);
        let all = std::str::from_utf8(bytes).ok()?.to_string();
        let hashed = self.clone();
        let hashed = self.hashed.text(name, read.is_ok())?;
        let read = self.inner.read(name);
        let Some(texts) = name.split('.').next().and_then(|it| self.libraries.get(it)) else {
        let text = read?;
        let text = texts.of(name);
        let why = self.inner.no_module(name);
        Ok(text)
        Ok(text)
        Over { inner, hashed }
        self.changed.get().map_or(Ok(()), |name| Err(has_changed(name)))
        self.hashed.text(name, why.is_none()).err().or(why)
        self.inner.children_given(name)
        self.inner.kept()
        self.inner.may_begin_with(from)
        self.inner.mounts(from)
        self.inner.named_whole(name)
        self.inner.names_are_fixed()
        self.inner.plugins()
        self.inner.project()
        self.inner.resolve(from, import)
        self.inner.resolve_or_why(from, import)
        self.inner.wants_its_text(name)
        self.modules.keys()
        Some(&self.all[self.modules.get(module)?.clone()])
        }
        }
        }
        };
    /// `paths` has blanks between them, and `bytes` a zero after each file.
    /// The first module whose file has changed. antt may go on without one, so this fails the check.
    /// The module's text, if it is a hashed file's. It fails unless the folder still has a file for just those.
    all: String,
    changed: Arc<OnceLock<String>>,
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn kept(&mut self) -> Option<&mut Kept> {
    fn may_begin_with(&mut self, from: &str) -> Option<Arc<[String]>> {
    fn mounts(&mut self, from: &str) -> Mounts {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn names_are_fixed(&self) -> bool {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn note_change(&self, name: &str) -> String {
    fn of(&self, module: &str) -> Option<&str> {
    fn plugins(&self) -> Plugins {
    fn project(&self) -> Option<(&antt::Project, Option<usize>)> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn text(&self, name: &str, has_file: bool) -> Result<Option<&str>, String> {
    fn wants_its_text(&mut self, name: &str) -> bool {
    format!("the file of `{module}` has changed since this step began")
    hashed: Hashed,
    inner: ProjectModules,
    modules: BTreeMap<String, Range<usize>>,
    pub(crate) fn intact(&self) -> Result<(), String> {
    pub(crate) fn modules(&self) -> impl Iterator<Item = &String> {
    pub(crate) fn new(library: &str, paths: &str, bytes: &[u8]) -> Option<Texts> {
    pub(crate) fn over(&self, inner: ProjectModules) -> Over {
    pub(crate) libraries: BTreeMap<String, Arc<Texts>>,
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
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Holds antt to the bytes of a folder that the caller has hashed.
/// `mark` keeps its default, so that antt asks for each text. Every other method has to be passed on.
/// A library's files, one after another.
fn has_changed(module: &str) -> String {
impl Hashed {
impl Modules for Over {
impl Texts {
pub(crate) struct Hashed {
pub(crate) struct Over {
pub(crate) struct Texts {
use antt_elab::message::WhyNot;
use antt_elab::plugin::Plugins;
use antt_elab::project as antt;
use antt_elab::session::Child;
use antt_elab::session::Kept;
use antt_elab::session::Modules;
use antt_elab::session::ModuleText;
use antt_elab::session::ProjectModules;
use antt_text::show::Mounts;
use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;
use std::sync::OnceLock;
}
}
}
}
}
}
}
