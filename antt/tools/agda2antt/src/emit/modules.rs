











                        .filter(|(name, _)| listed.iter().any(|(l, _)| l == name))
                        .map(|(_, j)| *j),
                    (declares.iter())
                    .filter_map(|c| Some((&*em.names.get(c)?.local, i))),
                    // (no declaration: written where it is used, or dropped)
                    dashed(s, "it and the declarations outside it need each other");
                    Defn::Data { .. } | Defn::DataCons { .. }
                    em.lib.entries[q].defn,
                    modules.remove(s);
                    None => Some(*modules.get(&*n.inner.as_ref()?.0)?),
                    Some(&i) => Some(zone[i]?),
                    Some(&i) if low.contains(&i) => None,
                && let Some(e) = em.lib.entries.get(&u)
                )
                ),
                *sizes.entry(s).or_default() += 1;
                .collect()
                .filter(|p| p.extension().is_some_and(|x| x == "antt"))
                .filter_map(|p| std::fs::read_to_string(p).ok())
                .flat_map(|text| drops(&text).map(str::to_string).collect::<Vec<_>>())
                collect_refs(e, em, &mut refs);
                cons.iter()
                continue;
                dashed(s, "a data type or a constructor of the file has that name");
                dashed(s, "a library, or a module below the file, has that name");
                Err(s) => {
                key(n, &[].into())
                let path = |(folder, name)| format!("overrides/{folder}/{name}.antt");
                let to = match index.get(&unit_of(em, q)) {
                matches!(
                modules.insert(s);
                None => {}
                Ok(laid) => break (units, dropped, laid),
                other
                plan.misplaced.push((path(other), path(here)));
                Some("") => need[i].extend(
                Some(((*q).clone(), to.map(str::to_string)))
                Some(below) => into[i].extend(below.strip_prefix('.').and_then(|s| modules.get(s))),
                stack.extend(next(i));
                || modules.contains(&**name)
                || of_file.iter().any(|(_, n)| n.local == *name)
                }
                };
            (em.overrides.as_ref()).is_some_and(|dir| dir.join(format!("{file}.{s}")).is_dir())
            (files.into_iter().flatten().flatten().map(|f| f.path()))
            (files.iter()).any(|f| *f == child || f.starts_with(&format!("{child}.")))
            (text.lines()).filter(|l| !l.starts_with([' ', '-']) && Import::read(l).is_none());
            );
            .collect();
            .collect();
            .collect();
            .filter(|(s, size)| *size >= AT_LEAST || has_overrides(s))
            .filter_map(|(q, n)| {
            .filter_map(|i| zone[i])
            .filter_map(|q| Some((q, em.names.get(q).filter(|n| n.file == *file)?)))
            .flatten()
            .into_iter()
            .map(|name| format!("{file}.{name}"));
            .then(|| Emitter::primed("Defs").find(|name| !taken(name)))
            _ => format!("{file}.{s}"),
            continue;
            declares.extend(
            file: file.to_string(),
            if !seen.insert(r.clone()) {
            if em.is_face_function(&u)
            if let Some((s, _)) = n.inner.as_ref().filter(|(s, _)| *s != n.local) {
            if read(em, &other).is_some() {
            if s == library.name() || s == "Prim" || is_file(s) {
            if seen.insert(i) {
            into[i].remove(own);
            is_file(name)
            let (here, other) = (key(n, &modules), key(n, &BTreeSet::from([&**s])));
            let (path, listed) = use_group(line).unwrap_or((import.path(), Vec::new()));
            let child = format!("{file}.{child}");
            let cited = declares.iter().filter(|(name, _)| cites(&words, name));
            let dropped = dropped(em, &generated, &modules);
            let files = dir.and_then(|dir| std::fs::read_dir(dir).ok());
            let kept = generated.iter().filter(|q| !dropped.contains(q));
            let line = format!("{file}: the names of its module {s} are written {s}-x: {why}");
            let namesake = of_file.iter().find(|(_, n)| n.local == s);
            let no_child = |q: &QName| {
            let other = if other == here {
            let perhaps = perhaps[i].iter().copied().filter(free);
            let Some((s, _)) = &n.inner else { continue };
            let u = unit_of(em, &r);
            let units: Vec<QName> = kept.cloned().collect();
            let words = words_cited(text);
            match lay(em, library, file, &units, &modules) {
            match library.module_at(path).and_then(|m| m.strip_prefix(file)) {
            modules.contains(local(**i)) && !down.contains(local(**i)) && !namesakes.contains(i)
            modules: modules.iter().map(|s| (s.to_string(), home(s))).collect(),
            moved,
            need[i].iter().copied().chain(perhaps).collect()
            None => break (down, low),
            out.remove(&u);
            perhaps[i].extend(cited.map(|(_, j)| *j));
            plan.lines.push(line);
            private,
            Some(&i) => namesakes.push(i),
            Some(private) if down.contains(s) => format!("{private}.{s}"),
            {
            }
            }
            }
            }
            }
            }
            }
            }
            } else if namesake.is_some_and(|(q, _)| no_child(q)) {
            } else {
            } else {
            })
            };
            };
        (reach(&mut from, &needed_members).into_iter()).any(|i| zone[i] == Some(**s))
        .collect();
        .collect::<Vec<_>>()
        .filter(|_| !out.is_empty())
        .filter_map(|line| line.trim_start().strip_prefix("-- drops:"))
        .flat_map(str::split_whitespace)
        .into_iter()
        .map(|q| modules.get(&*named(em, q).inner.as_ref()?.0).copied())
        // (so that dumps which hold a part of a module find its overrides)
        _ => (n.file.clone(), &n.local),
        below.into_iter().all(|k| into[k].is_empty())
        collect_refs(&em.lib.entries[q], em, &mut refs);
        declares.extend(heads.chain(drops(text)).map(|name| (name, i)));
        declares.push((local(i), i));
        dropped: HashSet::new(),
        for (line, import) in text.lines().filter_map(|l| Some((l, Import::read(l)?))) {
        for (s, _) in sizes
        for n in generated.iter().map(|q| named(em, q)) {
        for n in generated.iter().map(|q| named(em, q)) {
        generated.partition(|q| is_asked(key(q)));
        if let Defn::Data { cons, .. } = &em.lib.entries[&units[i]].defn {
        if let Some(own) = zone[i] {
        if modules.is_empty() {
        if zone[i].is_none() {
        into[i].extend(need[i].iter().filter_map(|&j| zone[j]));
        layouts: Vec::new(),
        let (mut seen, mut stack) = (HashSet::new(), from.collect::<Vec<_>>());
        let (units, dropped, (zone, down, low)) = loop {
        let below = reach(&mut std::iter::once(*j), &|k| need[k].clone());
        let dir = em.overrides.as_ref().map(|dir| dir.join(&folder));
        let down: BTreeSet<&str> = (reach(&mut from, &needed_members).into_iter())
        let generated = module_units(em, file);
        let has_overrides = |s: &str| {
        let heads =
        let heads = heads.filter_map(|l| super::without_marks(l).split(' ').next());
        let home = |s: &str| match &private {
        let index: HashMap<&QName, usize> = units.iter().zip(0..).collect();
        let is_file = |child: &str| {
        let moved: Vec<(QName, Option<String>)> = (of_file.iter())
        let mut dashed = |s: &str, why: &str| {
        let mut from = all().filter(|&i| down.contains(zone[i].unwrap_or(local(i))));
        let mut from = members(s).into_iter().flat_map(needed_members);
        let mut from = outside.chain(namesakes.iter().flat_map(|&i| members(local(i))));
        let mut low = reach(&mut from, &|i| {
        let mut modules: BTreeSet<&str> = BTreeSet::new();
        let mut refs = Vec::new();
        let mut seen: HashSet<QName> = HashSet::new();
        let mut sizes: BTreeMap<&str, usize> = BTreeMap::new();
        let names = asked.entry(folder).or_insert_with(|| {
        let of_file: Vec<_> = (em.lib.order.iter())
        let outside = all().filter(|&i| zone[i].is_none());
        let parted = |i: &&usize| {
        let private = (!down.is_empty())
        let Some(text) = text else { continue };
        let taken = |name: &String| {
        let text = texts[i].as_deref().unwrap_or_default();
        lines: Vec::new(),
        low.retain(|&i| zone[i].is_none());
        match low.iter().find(parted) {
        misplaced: Vec::new(),
        names.contains(name)
        need[i].clear();
        need[i].retain(|&j| zone[j].is_none());
        None => Ok((zone, down, low)),
        plan.dropped.extend(dropped);
        plan.layouts.push(Layout {
        return Ok((vec![None; units.len()], BTreeSet::new(), HashSet::new()));
        seen
        Some((s, there)) if modules.contains(&**s) => (format!("{}.{s}", n.file), there),
        Some(s) => Err(s),
        while let Some(i) = stack.pop() {
        while let Some(r) = refs.pop() {
        {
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
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
    (text.lines())
    // An override needs what its text names. Its header says so for certain. A word that is spelled like a declaration
    // beside it may be a variable: it takes that declaration along only if the declaration needs no module ('perhaps', 'free').
    // Down go the modules that a declaration outside the modules needs, those that hold a record which the file passes on, and
    // what these need. A definition and a module of one name go down together, since either would hide the other from above.
    /// for emit-summary.txt: the named modules that keep their dashes though they are large enough, and why
    /// the declarations that an override's '-- drops:' line leaves out
    /// the overrides that lie where the other form of a named module would have them, with where they belong
    em.names.get(q).expect("a unit has a name")
    em: &Emitter<'_>,
    file: &str,
    for (i, text) in texts.iter().enumerate() {
    for file in &files {
    for i in all() {
    for i in all().filter(|&i| zone[i].is_none()) {
    for q in stay
    if modules.is_empty() {
    let (down, low) = loop {
    let (mut out, stay): (HashSet<&QName>, HashSet<&QName>) =
    let all = || 0..units.len();
    let files: BTreeSet<&str> = em.names.all().map(|(_, n)| &*n.file).collect();
    let folder = em.overrides.as_ref()?.join(folder);
    let free = |j: &usize| {
    let generated = units.iter().filter(|q| read(em, &key(q)).is_none());
    let in_a_circle = modules.iter().filter(|s| {
    let key = |q: &QName| key(named(em, q), modules);
    let local = |i: usize| &*named(em, &units[i]).local;
    let members = |s: &str| all().filter(|&i| zone[i] == Some(s)).collect::<Vec<_>>();
    let mut asked: HashMap<String, HashSet<String>> = HashMap::new();
    let mut declares: Vec<(&str, usize)> = Vec::new();
    let mut into: Vec<BTreeSet<&str>> = vec![BTreeSet::new(); units.len()];
    let mut is_asked = |(folder, name): (String, &str)| {
    let mut namesakes: Vec<usize> = all().filter(|&i| zone[i] == Some(local(i))).collect();
    let mut need = needs(em, units);
    let mut perhaps: Vec<Vec<usize>> = vec![Vec::new(); units.len()];
    let mut plan = Plan {
    let needed_members = |i: usize| into[i].iter().flat_map(|s| members(s)).collect();
    let reach = |from: &mut dyn Iterator<Item = usize>, next: &dyn Fn(usize) -> Vec<usize>| {
    let text = |q: &QName| read(em, &key(named(em, q), modules));
    let texts: Vec<Option<String>> = units.iter().map(text).collect();
    let woven = all().filter(|i| low.contains(i)).flat_map(|i| &into[i]);
    let zone: Vec<Option<&str>> = (units.iter())
    library: &AnttLibrary,
    match &n.inner {
    match woven.chain(in_a_circle).next() {
    modules: &BTreeSet<&'a str>,
    out.into_iter().cloned().collect()
    plan
    pub dropped: HashSet<QName>,
    pub layouts: Vec<Layout>,
    pub lines: Vec<String>,
    pub misplaced: Vec<(String, String)>,
    super::read_override(&folder.join(format!("{name}.antt")))
    units: &[QName],
    {
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
    };
) -> Result<Laid<'a>, &'a str> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!   and 'F' passes that on too. A record that is called like the module goes into it.
//! - 'F.S', which uses 'F', if no declaration outside it needs it and it is no record's;
//! - else 'F.Defs.S', which 'F' passes on as 'F.S'. What it needs of 'F' moves to the private module 'F.Defs',
//! A named module 'S' of the file 'F' that has [`AT_LEAST`] declarations, or a folder of overrides, becomes:
//! An antt module is a file, and of a module and its child only one can use the other (docs/packaging.md §1).
//! Any other named module keeps its names in 'F', as 'S-x'. So does one for which neither place will do ([`Plan::lines`]).
//! Which of a file's named modules become antt modules, and where the file's declarations stand then.
/// For each unit the module that holds it; the modules that stand below the private module; the other units that do.
/// longer uses), unless they have an override, or a generated declaration that stays still mentions them.
/// One or two names read well enough with a dash.
/// The declarations that a line '-- drops: a b c' of an override in their folder names (helpers that a replacement no
/// The folder and the name under which the override of 'n' lies, if 'modules' are antt modules.
/// The plan for every file, over names that have not been placed yet.
/// Where 'units' stand if 'modules' are antt modules. Err: one of them that cannot be.
const AT_LEAST: usize = 3;
fn dropped(em: &Emitter<'_>, units: &[QName], modules: &BTreeSet<&str>) -> HashSet<QName> {
fn drops(text: &str) -> impl Iterator<Item = &str> {
fn key<'a>(n: &'a Named, modules: &BTreeSet<&str>) -> (String, &'a str) {
fn lay<'a>(
fn named<'a>(em: &Emitter<'a>, q: &QName) -> &'a Named {
fn read(em: &Emitter<'_>, (folder, name): &(String, &str)) -> Option<String> {
pub fn plan(em: &Emitter<'_>, library: &AnttLibrary) -> Plan {
pub struct Plan {
type Laid<'a> = (Vec<Option<&'a str>>, BTreeSet<&'a str>, HashSet<usize>);
use crate::antt_library::{AnttLibrary, Import};
use crate::names::{Layout, Named};
use crate::syntax::{Defn, QName};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use super::{Emitter, cites, collect_refs, module_units, needs, unit_of, use_group, words_cited};
}
}
}
}
}
}
}
}
