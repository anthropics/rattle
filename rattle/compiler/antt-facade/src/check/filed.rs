// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt infers in or beneath an axiom's statement may differ from one check to the next. So a check that
//! accepts a folder's axiom takes each module that the check of the whole folders had from that check's files.

use std::collections::BTreeSet;
use std::path::Path;
use std::path::PathBuf;

use antt_elab::session::Cache;
use antt_elab::session::ModuleReport;

use crate::check::BUILT_IN;
use crate::project::Project;

/// Where a check of whole folders lists its modules, in its cache. The last line shows that it is whole.
const LIST: &str = "filed-modules";
const END: &str = ".";

#[derive(Default)]
pub(super) struct Filed {
    modules: BTreeSet<String>,
    caches: Vec<Cache>,
}

impl Filed {
    /// This comes before the check, which writes to `own`. antt prefers a file there, and may not report it.
    pub(super) fn needed_by(project: &Project, own: &Path) -> Result<Filed, String> {
        let axioms = || project.axioms.keys().filter(|it| !is_built_in(&it.module));
        if !project.whole.is_empty() || axioms().next().is_none() {
            return Ok(Filed::default());
        }

        let modules = BTreeSet::from_iter(project.caches.iter().flat_map(|it| listed_in(it)));
        if let Some(axiom) = axioms().find(|it| !modules.contains(&it.module)) {
            return Err(refusal(&axiom.module));
        }
        let own = cache(own);
        if let Some(name) = modules.iter().find(|it| own.path_of(it).exists()) {
            return Err(refusal(name));
        }
        let caches = project.caches.iter().map(|it| cache(it)).collect();
