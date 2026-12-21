







                (path.to_str()).is_some_and(|p| p.ends_with(".antt") && !p.ends_with(".core.antt"))
                children.insert(name.to_string());
                || l.ends_with(" where")
                || named(l).is_some_and(|x| children.contains(&x))
            !l.starts_with("pub mod ")
            && !(root && stem == "Lib")
            && !stem.contains('.')
            // (a folder with a project file of its own is another project's)
            // (no core text, and no file whose name is not one segment of a module's name)
            children.insert(stem.to_string());
            continue;
            continue;
            continue;
            false => {
            found.push(&value[..end]);
            if !path.join("antt-project.json").exists() && holds_a_module(&path) {
            lay_tree(&dir.join(src));
            now.push('\n');
            now.push_str(&format!("pub mod {child}\n"));
            now.push_str(line);
            return false;
            true => !path.join("antt-project.json").exists() && holds_a_module(&path),
            }
            }
        (line.strip_prefix("mod ")).map(|x| x.trim().trim_matches(['«', '»']).to_string())
        .collect();
        .filter(|l| {
        // (a name may be written escaped: `mod «in»`)
        // (a symbolic link is passed over: a test that plants one writes its headers by hand)
        // (a value may itself be "src": what is read as a value is not looked at again)
        // (put in place whole: another test's antt may be reading it)
        for child in missing {
        for line in kept {
        found.push("src");
        if !src.starts_with("..") && !std::path::Path::new(src).is_absolute() {
        if !value[..end].contains('\\') {
        if entry.file_type().is_ok_and(|t| t.is_symlink()) {
        if entry.file_type().is_ok_and(|t| t.is_symlink()) {
        if path.is_dir() {
        lay_children(&dir.join(child), &dir.join(format!("{child}.antt")), false);
        let (path, name) = (entry.path(), entry.file_name());
        let line = line.strip_prefix("pub ").unwrap_or(line);
        let mut now = String::new();
        let path = entry.path();
        let Some(end) = value.find('"') else { break };
        let Some(name) = name.to_str() else { continue };
        let Some(value) = rest.trim_start().strip_prefix(':') else {
        let Some(value) = value.trim_start().strip_prefix('"') else {
        let whole = parent.with_extension(format!("laid-{:?}", std::thread::current().id()));
        match path.is_dir() {
        rest = &rest[at + "\"src\"".len()..];
        rest = &value[end + 1..];
        return;
        return;
        return;
        std::fs::rename(&whole, parent).expect("a module's file");
        std::fs::write(&whole, now).expect("a module's file");
        {
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(stem) = name.strip_suffix(".antt")
        })
        };
        };
    (std::fs::read_dir(dir).into_iter().flatten().flatten()).any(|entry| {
    // (the source root of a project that names none)
    // (the tests of one process may share a folder)
    else {
    for child in &children {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
    for src in sources_listed(&text) {
    found
    if !missing.is_empty() || kept.len() != was.lines().count() {
    if !project.contains("\"src\"") && project.contains("\"name\"") {
    if was.is_none() && children.is_empty() {
    lay_children(src, &src.join("Lib.antt"), true);
    lay_trees_above(path.as_ref());
    lay_trees_above(path.as_ref());
    let (mut found, mut rest) = (Vec::new(), project);
    let _held = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let kept: Vec<&str> = (was.lines())
    let missing: Vec<&String> = children.iter().filter(|c| !there.contains(c)).collect();
    let mut children = std::collections::BTreeSet::new();
    let named = |line: &str| {
    let Ok(text) = std::fs::read_to_string(dir.join("antt-project.json")) else {
    let Some(dir) = (path.ancestors().skip(1)).find(|d| d.join("antt-project.json").is_file())
    let there: Vec<String> = kept.iter().filter_map(|l| named(l)).collect();
    let was = std::fs::read_to_string(parent).ok();
    let was = was.unwrap_or_default();
    Ok(())
    Ok(())
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
    std::fs::remove_file(&path)?;
    std::fs::write(&path, contents)?;
    while let Some(at) = rest.find("\"src\"") {
    }
    }
    }
    }
    }
    }
    }
    })
    };
    };
    };
#![allow(dead_code)] // (each test crate uses some of these)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! For tests that lay out a project on disk: the `mod` lines that make its files modules. Also taken in, by its path, by the
//! tests of other crates of this workspace.
///
/// [`lay_tree`] for each library of the nearest project file at or above `path` whose `src` lies under that file's
/// [`std::fs::remove_file`], after which the parent's `pub mod` line for the file is gone too.
/// [`std::fs::write`] for a test that lays out a project on disk. After the write, every `.antt` file under the `src` of
/// A test of what antt says of a file that no `mod` line names, of a `mod` line with no file or of a private module
/// above `path` yet, nothing more is done: writing the project file through this function lays the tree too.
/// down ([`lay_tree`]): antt checks no file that no `mod` line names (docs/packaging.md §2.2). With no project file
/// each library of the project above `path` is named by a `pub mod` line of its parent, from the root `src/Lib.antt`
/// folder (a dependency listed from another tree is not written to).
/// if it has neither that nor `mod X`, at the top, and a parent or a root `Lib.antt` that is missing is made, holding
/// Makes every `.antt` file under `src`, a library's source root, a module: its parent's header gets the line `pub mod X`
/// needs no change is not written.
/// such lines alone. A `pub mod X` line whose `X` has neither a file nor a folder any more is taken out. A file that
/// test may lay one on purpose): antt itself then says what is wrong with the file.
/// tests can take this file in. A value with an escape in it is passed over, and so is a text that is no JSON (a
/// The children of the module whose file is `parent` are the modules of the folder `dir`.
/// What stands after each `"src":` of a project file's text, read with the standard library alone, so that every crate's
/// writes those files with `std::fs::write`, and its headers by hand.
fn holds_a_module(dir: &std::path::Path) -> bool {
fn lay_children(dir: &std::path::Path, parent: &std::path::Path, root: bool) {
fn sources_listed(project: &str) -> Vec<&str> {
pub fn lay_tree(src: &std::path::Path) {
pub fn lay_trees_above(path: &std::path::Path) {
pub fn remove_file(path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
pub fn write(path: impl AsRef<std::path::Path>, contents: impl AsRef<[u8]>) -> std::io::Result<()> {
}
}
}
}
}
}
}
