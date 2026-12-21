// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For tests that lay out a project on disk: the `mod` lines that make its files modules. Also taken in, by its path, by the
//! tests of other crates of this workspace.
#![allow(dead_code)] // (each test crate uses some of these)

/// [`std::fs::write`] for a test that lays out a project on disk. After the write, every `.antt` file under the `src` of
/// each library of the project above `path` is named by a `pub mod` line of its parent, from the root `src/Lib.antt`
/// down ([`lay_tree`]): antt checks no file that no `mod` line names (docs/packaging.md §2.2). With no project file
/// above `path` yet, nothing more is done: writing the project file through this function lays the tree too.
///
/// A test of what antt says of a file that no `mod` line names, of a `mod` line with no file or of a private module
/// writes those files with `std::fs::write`, and its headers by hand.
pub fn write(path: impl AsRef<std::path::Path>, contents: impl AsRef<[u8]>) -> std::io::Result<()> {
    std::fs::write(&path, contents)?;
    lay_trees_above(path.as_ref());
    Ok(())
}

/// [`std::fs::remove_file`], after which the parent's `pub mod` line for the file is gone too.
pub fn remove_file(path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
    std::fs::remove_file(&path)?;
    lay_trees_above(path.as_ref());
    Ok(())
}

/// [`lay_tree`] for each library of the nearest project file at or above `path` whose `src` lies under that file's
/// folder (a dependency listed from another tree is not written to).
pub fn lay_trees_above(path: &std::path::Path) {
    let Some(dir) = (path.ancestors().skip(1)).find(|d| d.join("antt-project.json").is_file())
    else {
        return;
    };
    let Ok(text) = std::fs::read_to_string(dir.join("antt-project.json")) else {
        return;
    };
    for src in sources_listed(&text) {
        if !src.starts_with("..") && !std::path::Path::new(src).is_absolute() {
            lay_tree(&dir.join(src));
        }
    }
}

/// What stands after each `"src":` of a project file's text, read with the standard library alone, so that every crate's
/// tests can take this file in. A value with an escape in it is passed over, and so is a text that is no JSON (a
/// test may lay one on purpose): antt itself then says what is wrong with the file.
fn sources_listed(project: &str) -> Vec<&str> {
    let (mut found, mut rest) = (Vec::new(), project);
    while let Some(at) = rest.find("\"src\"") {
        rest = &rest[at + "\"src\"".len()..];
        // (a value may itself be "src": what is read as a value is not looked at again)
        let Some(value) = rest.trim_start().strip_prefix(':') else {
            continue;
        };
        let Some(value) = value.trim_start().strip_prefix('"') else {
            continue;
        };
        let Some(end) = value.find('"') else { break };
        if !value[..end].contains('\\') {
            found.push(&value[..end]);
        }
        rest = &value[end + 1..];
    }
    // (the source root of a project that names none)
    if !project.contains("\"src\"") && project.contains("\"name\"") {
        found.push("src");
    }
    found
}

/// Makes every `.antt` file under `src`, a library's source root, a module: its parent's header gets the line `pub mod X`
/// if it has neither that nor `mod X`, at the top, and a parent or a root `Lib.antt` that is missing is made, holding
/// such lines alone. A `pub mod X` line whose `X` has neither a file nor a folder any more is taken out. A file that
/// needs no change is not written.
pub fn lay_tree(src: &std::path::Path) {
    // (the tests of one process may share a folder)
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _held = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
