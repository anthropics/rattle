// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The antt library that the converter writes modules into, and the lines that name its modules.
//!
//! Everywhere else the converter names a module by its path under the library's source folder,
//! 'Cubical.Foundations.Prelude', which is also its Agda name. A line of a header writes the library's
//! name in front: 'from cubical.Cubical.Foundations.Prelude use …'. A path's first name is to be looked
//! up in the scope of the module that writes it, and below a library's root module the modules at
//! the library's top are not in that scope.

use std::fmt;
use std::path::Path;

/// A 'use' or 'from' line behind its marks (docs/packaging.md §1.1). The first field is the path, with the arguments if it has any.
#[derive(Debug, PartialEq)]
pub enum Import<'l> {
    /// 'use L.M', or 'use L.M as A'
    Module(&'l str, Option<&'l str>),
    /// 'from L.M use *', or 'use L.M.*'
    All(&'l str),
    /// 'from L.M use a, b as c', or 'use L.M.{a, b as c}'
    Names(&'l str, Vec<&'l str>),
}

impl<'l> Import<'l> {
    /// Reads one line. Names on further lines of a list are not seen.
    pub fn read(line: &'l str) -> Option<Import<'l>> {
        let line = line.split(" -- ").next()?.trim_end();
        let names = |path, list: &'l str| {
            let names = list.split(',').map(str::trim).filter(|n| !n.is_empty());
            let bare = |name| if name == "«*»" { "*" } else { name };
            Import::Names(path, names.map(bare).collect())
        };
        let Some(tree) = line.strip_prefix("use ") else {
            return match from_line(line)? {
                (path, "*") => Some(Import::All(path)),
                (path, list) => Some(names(path, list)),
            };
        };
        let group = tree.split_once(".{");
        Some(
            match (group, tree.strip_suffix(".*"), tree.split_once(" as ")) {
                (Some((path, list)), ..) => names(path, list.trim_end_matches('}')),
                (_, Some(path), _) => Import::All(path),
                (.., Some((path, alias))) => Import::Module(path, Some(alias)),
                _ => Import::Module(tree, None),
            },
        )
    }

    pub fn path(&self) -> &'l str {
        match self {
            Import::Module(path, _) | Import::All(path) | Import::Names(path, _) => path,
        }
    }
}

impl fmt::Display for Import<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Import::Module(path, None) => write!(f, "use {path}"),
            Import::Module(path, Some(alias)) => write!(f, "use {path} as {alias}"),
            Import::All(path) => write!(f, "from {path} use *"),
            Import::Names(path, names) => {
                let escaped = names.iter().map(|&n| if n == "*" { "«*»" } else { n });
                write!(f, "from {path} use {}", Vec::from_iter(escaped).join(", "))
            }
        }
    }
}

/// What stands before and behind the 'use' of 'from L.M t use a, b'. On a line with a ':' or '=' before it, outside brackets, 'from' is a name.
fn from_line(line: &str) -> Option<(&str, &str)> {
    let rest = line.strip_prefix("from ")?;
    let no_name_yet = || Some((rest.strip_suffix(" use")?, ""));
    let (given, list) = rest.split_once(" use ").or_else(no_name_yet)?;
    let mut open = 0;
    let declares = given.split(' ').any(|word| {
        let outside = open == 0;
        open += word.matches(['(', '{']).count();
        open -= word.matches([')', '}']).count().min(open);
        outside && matches!(word, ":" | "=")
    });
    (!declares).then_some((given, list.trim()))
}

pub struct AnttLibrary {
    name: String,
}

impl AnttLibrary {
    /// The library whose modules lie in the folder 'src', as 'antt-project.json' in the folder
    /// above 'src' names it.
    pub fn at(src: &Path) -> Result<AnttLibrary, Box<dyn std::error::Error>> {
        let tree = src.parent().unwrap_or(Path::new(""));
        let file = tree.join("antt-project.json");
        let what_to_write = format!(
            "Every 'use' path that the converter writes begins with the library's name, which it takes from this file. For a library NAME, the file holds {{\"name\": \"NAME\", \"src\": \"{}\"}}",
            src.file_name().unwrap_or_default().to_string_lossy()
