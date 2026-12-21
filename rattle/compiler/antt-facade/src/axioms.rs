














                ..Accepted::default()
                axioms: described.map_err(|message| vec![Error::without_location(message)])?,
            && let Some(place) = self.place_of(module)
            let (module, name) = (module.to_string(), name.to_string());
            let described = describe(project, cache, threads, stack);
            Ok(Accepted {
            return Some("antt itself".to_string());
            self.axioms.insert(RestedOn { module, name }, place);
            self.problems.push(undeclared(whole_name));
            })
        .map_err(|refusal| format!("can't print the axiom `{name}`: {refusal}"))
        descriptions.push(format!("axiom {name}, in {place}\n    {lines}\n"));
        if let Some((module, name)) = whole_name.rsplit_once('.')
        if module == CLASSICAL {
        let (_, folder) = self.folders.iter().find(|(library, _)| library == root)?;
        let (project, cache) = (self.folders_alone(), PathBuf::from(cache));
        let lines = statement.trim_end().replace('\n', "\n    ");
        let name = axiom.whole_name();
        let root = module.split('.').next()?;
        let statement = statement_of(&loaded.globals, &name, stack)?;
        report_of(move |stack| {
        return Err(problem.clone());
        return Err(undeclared(name));
        return Ok(Vec::new());
        Some(folder.display().to_string())
        {
        }
        }
        } else {
        })
    /// Gives [`Report::axioms`], or fails if an accepted name isn't an axiom's. It checks no proof.
    /// Lets the check rest on an axiom that is built into antt, or is in a folder that was added. No other
    /// library's names begin as those do, by [`Project::find_shadowing_folder`].
    cache: PathBuf,
    fn place_of(&self, module: &str) -> Option<String> {
    for (axiom, place) in &axioms {
    format!("the logic declares no axiom `{name}`")
    if let Some(problem) = project.problems.first() {
    if project.axioms.is_empty() {
    let axioms = project.axioms.clone();
    let is_axiom = |id: &_| globals.def(*id).is_some_and(|it| it.body.is_assumed());
    let loaded = load(project, &Vec::from_iter(modules), cache, threads, stack)?;
    let mut descriptions = Vec::new();
    let mut modules = BTreeSet::from_iter(axioms.keys().map(|it| it.module.clone()));
    let Some(axiom) = globals.lookup(name).filter(is_axiom) else {
    modules.remove(CLASSICAL);
    Ok(descriptions)
    print_items(globals, &[ItemRef::Def(axiom)], stack)
    project: Project,
    pub fn accept_axiom(&mut self, whole_name: &str) {
    pub fn describe_axioms(&self, cache: &str, threads: usize) -> Report {
    stack: StackBudget,
    threads: usize,
    }
    }
    }
    }
    }
    }
    };
) -> Result<Vec<String>, String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The axioms that a check accepts.
/// or hidden argument. Its source could read as another statement.
/// The axiom as antt's kernel holds it: with whole names and its module's parameters, and with no operator
/// The one module of antt's own that declares axioms. Every session holds it.
const CLASSICAL: &str = "Prim.Axiom";
fn describe(
fn statement_of(globals: &Globals, name: &str, stack: StackBudget) -> Result<String, String> {
fn undeclared(name: &str) -> String {
impl Project {
use antt_elab::session::RestedOn;
use antt_terms::globals::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::StackBudget;
use antt_text::session::print_items;
use crate::check::load;
use crate::check::report_of;
use crate::project::Project;
use crate::report::Accepted;
use crate::report::Error;
use crate::report::Report;
use std::collections::BTreeSet;
use std::path::PathBuf;
}
}
}
}
