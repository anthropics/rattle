// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a file's named modules become antt modules, and where the file's declarations stand then.
//!
//! An antt module is a file, and of a module and its child only one can use the other (docs/packaging.md §1).
//! A named module 'S' of the file 'F' that has [`AT_LEAST`] declarations, or a folder of overrides, becomes:
//! - 'F.S', which uses 'F', if no declaration outside it needs it and it is no record's;
//! - else 'F.Defs.S', which 'F' passes on as 'F.S'. What it needs of 'F' moves to the private module 'F.Defs',
//!   and 'F' passes that on too. A record that is called like the module goes into it.
//!
//! Any other named module keeps its names in 'F', as 'S-x'. So does one for which neither place will do ([`Plan::lines`]).

use super::{Emitter, cites, collect_refs, module_units, needs, unit_of, use_group, words_cited};
use crate::antt_library::{AnttLibrary, Import};
use crate::names::{Layout, Named};
use crate::syntax::{Defn, QName};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// One or two names read well enough with a dash.
const AT_LEAST: usize = 3;

pub struct Plan {
    pub layouts: Vec<Layout>,
    /// the declarations that an override's '-- drops:' line leaves out
    pub dropped: HashSet<QName>,
    /// for emit-summary.txt: the named modules that keep their dashes though they are large enough, and why
    pub lines: Vec<String>,
    /// the overrides that lie where the other form of a named module would have them, with where they belong
    pub misplaced: Vec<(String, String)>,
}

/// The plan for every file, over names that have not been placed yet.
pub fn plan(em: &Emitter<'_>, library: &AnttLibrary) -> Plan {
    let mut plan = Plan {
        layouts: Vec::new(),
        dropped: HashSet::new(),
        lines: Vec::new(),
        misplaced: Vec::new(),
    };
    let files: BTreeSet<&str> = em.names.all().map(|(_, n)| &*n.file).collect();
    for file in &files {
        let is_file = |child: &str| {
            let child = format!("{file}.{child}");
            (files.iter()).any(|f| *f == child || f.starts_with(&format!("{child}.")))
        };
        let generated = module_units(em, file);
        let of_file: Vec<_> = (em.lib.order.iter())
            .filter_map(|q| Some((q, em.names.get(q).filter(|n| n.file == *file)?)))
            .collect();
        let mut sizes: BTreeMap<&str, usize> = BTreeMap::new();
        for n in generated.iter().map(|q| named(em, q)) {
            if let Some((s, _)) = n.inner.as_ref().filter(|(s, _)| *s != n.local) {
                *sizes.entry(s).or_default() += 1;
            }
        }
        // (so that dumps which hold a part of a module find its overrides)
        let has_overrides = |s: &str| {
            (em.overrides.as_ref()).is_some_and(|dir| dir.join(format!("{file}.{s}")).is_dir())
        };
        let mut modules: BTreeSet<&str> = BTreeSet::new();
        let mut dashed = |s: &str, why: &str| {
            let line = format!("{file}: the names of its module {s} are written {s}-x: {why}");
            plan.lines.push(line);
        };
        for (s, _) in sizes
            .into_iter()
            .filter(|(s, size)| *size >= AT_LEAST || has_overrides(s))
        {
            let namesake = of_file.iter().find(|(_, n)| n.local == s);
            let no_child = |q: &QName| {
                matches!(
                    em.lib.entries[q].defn,
                    Defn::Data { .. } | Defn::DataCons { .. }
                )
            };
            if s == library.name() || s == "Prim" || is_file(s) {
                dashed(s, "a library, or a module below the file, has that name");
            } else if namesake.is_some_and(|(q, _)| no_child(q)) {
                dashed(s, "a data type or a constructor of the file has that name");
            } else {
                modules.insert(s);
            }
        }
        let (units, dropped, (zone, down, low)) = loop {
            let dropped = dropped(em, &generated, &modules);
            let kept = generated.iter().filter(|q| !dropped.contains(q));
            let units: Vec<QName> = kept.cloned().collect();
            match lay(em, library, file, &units, &modules) {
                Ok(laid) => break (units, dropped, laid),
                Err(s) => {
                    dashed(s, "it and the declarations outside it need each other");
                    modules.remove(s);
                }
            }
        };
        plan.dropped.extend(dropped);
        for n in generated.iter().map(|q| named(em, q)) {
            let Some((s, _)) = &n.inner else { continue };
            let (here, other) = (key(n, &modules), key(n, &BTreeSet::from([&**s])));
            let other = if other == here {
                key(n, &[].into())
            } else {
                other
            };
            if read(em, &other).is_some() {
                let path = |(folder, name)| format!("overrides/{folder}/{name}.antt");
                plan.misplaced.push((path(other), path(here)));
            }
        }
        if modules.is_empty() {
            continue;
        }
        let taken = |name: &String| {
            is_file(name)
                || modules.contains(&**name)
                || of_file.iter().any(|(_, n)| n.local == *name)
        };
        let private = (!down.is_empty())
            .then(|| Emitter::primed("Defs").find(|name| !taken(name)))
            .flatten()
            .map(|name| format!("{file}.{name}"));
        let home = |s: &str| match &private {
            Some(private) if down.contains(s) => format!("{private}.{s}"),
            _ => format!("{file}.{s}"),
        };
        let index: HashMap<&QName, usize> = units.iter().zip(0..).collect();
        let moved: Vec<(QName, Option<String>)> = (of_file.iter())
            .filter_map(|(q, n)| {
                let to = match index.get(&unit_of(em, q)) {
                    Some(&i) if low.contains(&i) => None,
                    Some(&i) => Some(zone[i]?),
                    // (no declaration: written where it is used, or dropped)
                    None => Some(*modules.get(&*n.inner.as_ref()?.0)?),
                };
                Some(((*q).clone(), to.map(str::to_string)))
            })
            .collect();
        plan.layouts.push(Layout {
            file: file.to_string(),
            modules: modules.iter().map(|s| (s.to_string(), home(s))).collect(),
            private,
            moved,
        });
    }
    plan
}

fn named<'a>(em: &Emitter<'a>, q: &QName) -> &'a Named {
    em.names.get(q).expect("a unit has a name")
}

/// The folder and the name under which the override of 'n' lies, if 'modules' are antt modules.
fn key<'a>(n: &'a Named, modules: &BTreeSet<&str>) -> (String, &'a str) {
    match &n.inner {
        Some((s, there)) if modules.contains(&**s) => (format!("{}.{s}", n.file), there),
        _ => (n.file.clone(), &n.local),
    }
}

fn read(em: &Emitter<'_>, (folder, name): &(String, &str)) -> Option<String> {
    let folder = em.overrides.as_ref()?.join(folder);
    super::read_override(&folder.join(format!("{name}.antt")))
}

fn drops(text: &str) -> impl Iterator<Item = &str> {
