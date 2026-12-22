













                return Err(refusal(&report.name));
            if !is_taken || !report.checked_file_at.as_ref().is_some_and(is_there) {
            let is_taken = report.origin.taken_from_its_file().is_some();
            let is_there = |at: &PathBuf| self.caches.iter().any(|it| *at == it.path_of(&report.name));
            return Err(refusal(&axiom.module));
            return Err(refusal(name));
            return Ok(Filed::default());
            }
        "an axiom needs `{module}` as the logic step checked it, but `--checked-logic` lacks that, or none was given; remove each step's output and cache, and rebuild every step"
        for report in reports.iter().filter(|it| self.modules.contains(&it.name)) {
        if !project.whole.is_empty() || axioms().next().is_none() {
        if let Some(axiom) = axioms().find(|it| !modules.contains(&it.module)) {
        if let Some(name) = modules.iter().find(|it| own.path_of(it).exists()) {
        let axioms = || project.axioms.keys().filter(|it| !is_built_in(&it.module));
        let caches = project.caches.iter().map(|it| cache(it)).collect();
        let modules = BTreeSet::from_iter(project.caches.iter().flat_map(|it| listed_in(it)));
        let own = cache(own);
        Ok(())
        Ok(Filed { modules, caches })
        }
        }
        }
        }
    )
    /// This comes before the check, which writes to `own`. antt prefers a file there, and may not report it.
    Cache { dir, threads: 0 }
    caches: Vec<Cache>,
    format!(
    let all = BTreeSet::from_iter(listed_in(folder).into_iter().chain(own));
    let dir = folder.to_path_buf();
    let lines = all.iter().map(String::as_str).chain([END]);
    let own = names.into_iter().filter(|it| !is_built_in(it));
    let text = std::fs::read_to_string(folder.join(LIST)).unwrap_or_default();
    let whole = text.strip_suffix(&format!("\n{END}\n")).unwrap_or_default();
    module.split('.').next() == Some(BUILT_IN)
    modules: BTreeSet<String>,
    pub(super) fn needed_by(project: &Project, own: &Path) -> Result<Filed, String> {
    pub(super) fn were_taken(&self, reports: &[ModuleReport]) -> Result<(), String> {
    std::fs::write(folder.join(LIST), String::from_iter(lines.flat_map(|it| [it, "\n"])))
    whole.lines().map(String::from).collect()
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! accepts a folder's axiom takes each module that the check of the whole folders had from that check's files.
//! What antt infers in or beneath an axiom's statement may differ from one check to the next. So a check that
/// It keeps those of an earlier check, which may not be reported again.
/// Where a check of whole folders lists its modules, in its cache. The last line shows that it is whole.
const END: &str = ".";
const LIST: &str = "filed-modules";
fn cache(folder: &Path) -> Cache {
fn is_built_in(module: &str) -> bool {
fn listed_in(folder: &Path) -> Vec<String> {
fn refusal(module: &str) -> String {
impl Filed {
pub(super) fn add(folder: &Path, names: Vec<String>) -> std::io::Result<()> {
pub(super) struct Filed {
use antt_elab::session::Cache;
use antt_elab::session::ModuleReport;
use crate::check::BUILT_IN;
use crate::project::Project;
use std::collections::BTreeSet;
use std::path::Path;
use std::path::PathBuf;
}
}
}
}
}
}
}
