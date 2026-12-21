// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree of modules of a generated library (docs/packaging.md §1). In antt a file under 'src' is
//! a module because a line 'mod B' or 'pub mod B' in its parent's header says so: 'src/A/B.antt' is
//! declared in 'src/A.antt', and 'src/A.antt' in the library's root module, 'src/Lib.antt'. A
//! 'mod' line with no file is refused, and so is a file that no 'mod' line names.
//!
//! Agda has no such lines, and which modules the tree holds changes with every run (and with
//! every round of 'prune'). So the lines are a function of the files that are there: [`lay`]
//! writes them anew, for the generated modules and the hand-written ones alike. Each is 'pub', but for a
//! child from which its parent passes names on (emit/modules.rs).

use crate::antt_library::Import;
use crate::residue::passed_on;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The file name, without its ending, of a library's root module.
pub const ROOT: &str = "Lib";

/// The child that a 'mod' line declares.
fn mod_line(line: &str) -> Option<&str> {
    let child = line
        .strip_prefix("pub ")
        .unwrap_or(line)
        .strip_prefix("mod ")?;
    (!child.is_empty() && !child.contains(' ')).then_some(child)
}

/// `text` without the license lines at its top, which end at a blank line.
pub fn below_the_license(text: &str) -> &str {
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        false => text,
    }
}

/// Whether a file's text, below its license lines, says nothing but which children it has: such a file is [`lay`]'s own, made
/// because a module below it wants a parent. (An empty text is none: it was not made here.)
pub fn only_mod_lines(text: &str) -> bool {
    let lines = below_the_license(text).lines();
    let mut lines = lines.filter(|l| !l.trim().is_empty()).peekable();
    lines.peek().is_some() && lines.all(|l| mod_line(l).is_some())
}

fn files_under(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let p = entry?.path();
        if p.is_dir() {
            files_under(&p, out)?;
        } else if p.extension().is_some_and(|x| x == "antt") {
            out.push(p);
        }
    }
    Ok(())
}

/// 'text' with 'children' as its 'mod' lines, in place of whatever 'mod' lines it had: after the
/// last 'use' or 'from' line of its header; where it has none, above its first declaration and below the
/// comments that lead it, with a blank line after them.
fn with_children(module: &str, text: &str, children: &BTreeSet<String>) -> String {
    // (a 'mod' line that goes on below is the file's own, or begins a block)
    let below = text.lines().skip(1).chain([""]);
    let mut lines: Vec<&str> = (text.lines().zip(below))
        .filter(|(l, below)| mod_line(l).is_none() || below.starts_with(' '))
        .map(|(l, _)| l)
        .collect();
    if children.is_empty() {
        return lines.join("\n") + "\n";
    }
    let passes_on = |child: &str| {
        let below = format!(".{module}.{child}.");
        (lines.iter().filter_map(|l| passed_on(l))).any(|it| match it {
            Import::Module(path, _) => path.contains(&below),
            _ => format!("{}.", it.path()).contains(&below),
        })
    };
    let mark = |child: &str| if passes_on(child) { "" } else { "pub " };
    let mods: Vec<String> = (children.iter())
        .map(|c| format!("{}mod {c}", mark(c)))
        .collect();
    let is_use = |l: &str| {
        let l = l.strip_prefix("unfoldable ").unwrap_or(l);
        Import::read(l.strip_prefix("pub ").unwrap_or(l)).is_some()
    };
    let at = match lines.iter().rposition(|l| is_use(l)) {
        // (a list may run over several lines, which are indented, or end in its closing brace)
        Some(last) => {
            let opened = |l: &str| l.matches('{').count() as i64 - l.matches('}').count() as i64;
            let (mut end, mut depth) = (last, opened(lines[last]));
            while end + 1 < lines.len() && (depth > 0 || lines[end + 1].starts_with(' ')) {
                end += 1;
                depth += opened(lines[end]);
            }
            end + 1
        }
        None => {
            let first = |l: &&str| !l.trim().is_empty() && !l.starts_with("--");
            let at = lines.iter().position(first).unwrap_or(lines.len());
            if at < lines.len() {
                lines.insert(at, "");
            }
            at
        }
    };
    let mut out: Vec<&str> = lines[..at].to_vec();
    out.extend(mods.iter().map(String::as_str));
    out.extend(&lines[at..]);
    out.join("\n") + "\n"
}

/// Write the 'mod' lines of the library under 'src' anew from the files that are there. A file that held nothing
/// else goes first, so that none outlives its last child; then each module's parents are made
/// where they are missing, up to the root, and every file gets exactly the lines of the
/// children that it has.
pub fn lay(src: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let mut files = Vec::new();
    files_under(src, &mut files)?;
    files.sort();
    // the modules that say something of their own, by name ("A.B"), with their texts
    let mut modules: BTreeMap<String, (PathBuf, String)> = BTreeMap::new();
    // (a file that is made again keeps its license lines)
    let mut licenses: BTreeMap<PathBuf, String> = BTreeMap::new();
    for p in files {
        let text = std::fs::read_to_string(&p)?;
