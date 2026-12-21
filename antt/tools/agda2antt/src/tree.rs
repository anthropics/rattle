












                "-- M\n\nuse X.{a}\nuse Y.{\n  b,\n}\n\npub f : T\nf = a\n",
                "mod M\n  where\npub from l.M.A use\n  a\n\nfrom : T\n",
                &both
                &both
                .entry(parent.to_string())
                .insert(child.to_string());
                .or_default()
                break;
                depth += opened(lines[end]);
                end += 1;
                lines.insert(at, "");
            "-- M\n\npub mod A\npub mod B\n\npub f : T\nf = a\n"
            "-- M\n\nuse X.{a}\nuse Y.{\n  b,\n}\npub mod A\npub mod B\n\npub f : T\nf = a\n"
            "mod M\n  where\npub from l.M.A use\n  a\nmod A\npub mod B\n\nfrom : T\n"
            "unfoldable pub use l.M.A.*\nmod A\npub mod B\n"
            "{}: a module named '{ROOT}' stands where the library's root module goes",
            ),
            ),
            .collect();
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            _ => format!("{}.", it.path()).contains(&below),
            at
            children
            continue;
            end + 1
            files_under(&p, out)?;
            if at < lines.len() {
            if parent == ROOT {
            Import::Module(path, _) => path.contains(&below),
            let (mut end, mut depth) = (last, opened(lines[last]));
            let (parent, child) = m.rsplit_once('.').unwrap_or((ROOT, m));
            let at = lines.iter().position(first).unwrap_or(lines.len());
            let first = |l: &&str| !l.trim().is_empty() && !l.starts_with("--");
            let license = &text[..text.len() - below_the_license(&text).len()];
            let license = licenses.remove(&path).unwrap_or_default();
            let opened = |l: &str| l.matches('{').count() as i64 - l.matches('}').count() as i64;
            let p = dir.join(at);
            let path = src.join(parent.replace('.', "/")).with_extension("antt");
            licenses.insert(p, license.to_string());
            m = parent;
            out.push(p);
            read("A/B.antt").as_deref(),
            Some("use X.{a}\npub mod C\n\npub b : T\n")
            src.join(ROOT).with_extension("antt").display()
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::remove_file(&p)?;
            std::fs::write(p, text).unwrap();
            std::fs::write(path, fitted)?;
            std::fs::write(path, license + &with_children(parent, "", its))?;
            while end + 1 < lines.len() && (depth > 0 || lines[end + 1].starts_with(' ')) {
            with_children(
            with_children(
            with_children("-- M\n\npub f : T\nf = a\n", &both),
            with_children("unfoldable pub use l.M.A.*\n", &both),
            }
            }
            }
        (lines.iter().filter_map(|l| passed_on(l))).any(|it| match it {
        )
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .filter(|(l, below)| mod_line(l).is_none() || below.starts_with(' '))
        .into());
        .map(|(l, _)| l)
        .map(|c| format!("{}mod {c}", mark(c)))
        .strip_prefix("mod ")?;
        .strip_prefix("pub ")
        .unwrap_or(line)
        // (a list may run over several lines, which are indented, or end in its closing brace)
        // a module goes: its line goes, and the parent that was made for it alone
        // the lines that were there go: written again it is the same text, and with no child none is left
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(read("A.antt"), None);
        assert_eq!(read("A.antt").as_deref(), Some("pub mod B\n"));
        assert_eq!(read("Lib.antt").as_deref(), Some("pub mod A\npub mod D\n"));
        assert_eq!(read("Lib.antt").as_deref(), Some("pub mod D\n"));
        assert_eq!(read("Lib.antt").as_deref(), Some(kept));
        assert_eq!(with_children("", &both), "pub mod A\npub mod B\n");
        assert_eq!(with_children(&once, &both), once);
        assert_eq!(with_children(&once, &set(&[])), "use X.{a}\n\npub f : T\n");
        false => text,
        if !modules.contains_key(parent) {
        if fitted != *text {
        if only_mod_lines(&text) {
        if p.is_dir() {
        Import::read(l.strip_prefix("pub ").unwrap_or(l)).is_some()
        lay(&dir).unwrap();
        lay(&dir).unwrap();
        lay(&dir).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let below = format!(".{module}.{child}.");
        let both = set(&["B", "A"]);
        let dir = std::env::temp_dir().join(format!("agda2antt-tree-{}", std::process::id()));
        let fitted = with_children(module, text, children.get(module).unwrap_or(&none));
        let kept = "-- Copyright X\n\npub mod D\n";
        let l = l.strip_prefix("unfoldable ").unwrap_or(l);
        let mut m = module.as_str();
        let once = with_children("use X.{a}\n\npub f : T\n", &both);
        let p = entry?.path();
        let parts: Vec<String> = (rel.components())
        let read = |at: &str| std::fs::read_to_string(dir.join(at)).ok();
        let rel = p.strip_prefix(src)?.with_extension("");
        let text = std::fs::read_to_string(&p)?;
        let with_children = |text: &str, children| with_children("M", text, children);
        let write = |at: &str, text: &str| {
        loop {
        modules.insert(parts.join("."), (p, text));
        names.iter().map(|n| n.to_string()).collect()
        None => {
        return Err(format!(
        return lines.join("\n") + "\n";
        Some(last) => {
        std::fs::remove_file(dir.join("A/B.antt")).unwrap();
        std::fs::remove_file(dir.join("A/B/C.antt")).unwrap();
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        write("A/B.antt", "use X.{a}\n\npub b : T\n");
        write("A/B/C.antt", "pub c : T\n");
        write("D.antt", "pub d : T\n");
        write("Lib.antt", "-- Copyright X\n\npub mod A\n");
        }
        }
        }
        }
        }
        }
        }
        } else if p.extension().is_some_and(|x| x == "antt") {
        })
        };
    #[test]
    #[test]
    (!child.is_empty() && !child.contains(' ')).then_some(child)
    // (a 'mod' line that goes on below is the file's own, or begins a block)
    // (a file that is made again keeps its license lines)
    // by parent (the root: ROOT), its children
    // the modules that say something of their own, by name ("A.B"), with their texts
    files.sort();
    files_under(src, &mut files)?;
    fn set(names: &[&str]) -> BTreeSet<String> {
    fn the_lines_stand_after_the_last_use_line_or_above_the_first_declaration() {
    fn the_tree_follows_the_files() {
    for (module, (path, text)) in &modules {
    for (parent, its) in &children {
    for entry in std::fs::read_dir(dir)? {
    for module in modules.keys() {
    for p in files {
    if children.is_empty() {
    if modules.contains_key(ROOT) {
    let at = match lines.iter().rposition(|l| is_use(l)) {
    let below = text.lines().skip(1).chain([""]);
    let child = line
    let is_use = |l: &str| {
    let lines = below_the_license(text).lines();
    let mark = |child: &str| if passes_on(child) { "" } else { "pub " };
    let mods: Vec<String> = (children.iter())
    let mut children: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut files = Vec::new();
    let mut licenses: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut lines = lines.filter(|l| !l.trim().is_empty()).peekable();
    let mut lines: Vec<&str> = (text.lines().zip(below))
    let mut modules: BTreeMap<String, (PathBuf, String)> = BTreeMap::new();
    let mut out: Vec<&str> = lines[..at].to_vec();
    let none = BTreeSet::new();
    let passes_on = |child: &str| {
    lines.peek().is_some() && lines.all(|l| mod_line(l).is_some())
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
    Ok(())
    Ok(())
    out.extend(&lines[at..]);
    out.extend(mods.iter().map(String::as_str));
    out.join("\n") + "\n"
    use super::*;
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
    };
    };
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! 'mod' line with no file is refused, and so is a file that no 'mod' line names.
//! a module because a line 'mod B' or 'pub mod B' in its parent's header says so: 'src/A/B.antt' is
//! Agda has no such lines, and which modules the tree holds changes with every run (and with
//! child from which its parent passes names on (emit/modules.rs).
//! declared in 'src/A.antt', and 'src/A.antt' in the library's root module, 'src/Lib.antt'. A
//! every round of 'prune'). So the lines are a function of the files that are there: [`lay`]
//! The tree of modules of a generated library (docs/packaging.md §1). In antt a file under 'src' is
//! writes them anew, for the generated modules and the hand-written ones alike. Each is 'pub', but for a
/// 'text' with 'children' as its 'mod' lines, in place of whatever 'mod' lines it had: after the
/// `text` without the license lines at its top, which end at a blank line.
/// because a module below it wants a parent. (An empty text is none: it was not made here.)
/// children that it has.
/// comments that lead it, with a blank line after them.
/// else goes first, so that none outlives its last child; then each module's parents are made
/// last 'use' or 'from' line of its header; where it has none, above its first declaration and below the
/// The child that a 'mod' line declares.
/// The file name, without its ending, of a library's root module.
/// where they are missing, up to the root, and every file gets exactly the lines of the
/// Whether a file's text, below its license lines, says nothing but which children it has: such a file is [`lay`]'s own, made
/// Write the 'mod' lines of the library under 'src' anew from the files that are there. A file that held nothing
fn files_under(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
fn mod_line(line: &str) -> Option<&str> {
fn with_children(module: &str, text: &str, children: &BTreeSet<String>) -> String {
mod tests {
pub const ROOT: &str = "Lib";
pub fn below_the_license(text: &str) -> &str {
pub fn lay(src: &Path) -> Result<(), Box<dyn std::error::Error>> {
pub fn only_mod_lines(text: &str) -> bool {
use crate::antt_library::Import;
use crate::residue::passed_on;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
