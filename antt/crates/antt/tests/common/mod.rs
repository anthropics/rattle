














            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos()),
            .parse()
            .unwrap_or_else(|_| panic!("no number before `{needle}` in: {hay}")),
        "{}-{}-{}",
        .expect("a path that is text")
        .find(|l| l.contains(": library `"))
        .find(|l| l.contains(": library `"))
        .find(|l| l.contains(&tag))
        .into_os_string()
        .into_string()
        .lines()
        .lines()
        .lines()
        .next()
        .rev()
        .rev()
        .rev()
        .rsplit(|c: char| !c.is_ascii_digit())
        .trim_end()
        .unwrap_or("");
        .unwrap_or_else(|| panic!("no library summary line in:\n{stderr}"));
        .unwrap_or_else(|| panic!("no library summary line in:\n{stderr}"));
        .unwrap_or_else(|| panic!("no summary line of library `{lib}` in:\n{stderr}"));
        admitted,
        admitted: always(" declaration(s) admitted"),
        CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        deps: 0,
        deps: num_before(deps, " module(s) of its dependencies").unwrap_or(0),
        deps_loaded: 0,
        deps_loaded: num_before(deps, " loaded from the cache").unwrap_or(0),
        digits
        let folder = dir.join(folder.as_str().expect("a folder"));
        let named = serde_json::json!({ "name": name, "src": "." }).to_string();
        loaded,
        loaded: num_before(this, " unchanged, loaded from the cache").unwrap_or(0),
        modules,
        modules: always(" module(s)"),
        num_before(line, " declaration(s) admitted").unwrap_or(0),
        num_before(line, " module(s)").unwrap_or(0),
        num_before(line, " unchanged, loaded from the cache").unwrap_or(0),
        num_before(this, needle).unwrap_or_else(|| panic!("no `{needle}` in: {line}"))
        rejected: 0,
        rejected: always(" not"),
        std::fs::create_dir_all(&folder).expect("a folder");
        std::process::id(),
        std::time::SystemTime::now()
        write(folder.join("antt-project.json"), named).expect("a project file");
    &PROGRAM
    (
    )
    )
    )
    // (every summary line says these three; the other phrases are there only when not zero)
    // (put in place whole: the tests of one process may share a folder, and another's antt may be reading it)
    // (the library's own part, then what is said of its dependencies' modules)
    for (name, folder) in said["mounts"].as_object().into_iter().flatten() {
    format!(
    lay_tree(dir);
    let (this, deps) = rest.split_once(", with ").unwrap_or((rest, ""));
    let always = |needle: &str| {
    let at = hay.find(needle)?;
    let digits = hay[..at]
    let line = stderr
    let line = stderr
    let line = stderr
    let project = r#"{"name": "scratch", "src": "."}"#;
    let rest = &line[line.find(&tag).unwrap() + tag.len()..];
    let said: serde_json::Value = serde_json::from_str(project).unwrap_or_default();
    let tag = format!(": library `{lib}`: ");
    let whole = dir.join(format!(".project-{:?}", std::thread::current().id()));
    let whole = std::path::absolute(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    LibSummary {
    LibSummary {
    num_before(line, needle).unwrap_or(0)
    pub admitted: usize,
    pub deps: usize,
    pub deps_loaded: usize,
    pub loaded: usize,
    pub modules: usize,
    pub rejected: usize,
    Some(
    static CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    static PROGRAM: LazyLock<String> = LazyLock::new(|| whole(env!("CARGO_BIN_EXE_antt")));
    std::env::var("PYTHON3").map_or_else(|_| "python3".to_string(), |path| whole(&path))
    std::fs::rename(&whole, dir.join("antt-project.json")).expect("a project file");
    std::fs::write(&whole, project).expect("a project file");
    whole
    write(dir.join("antt-project.json"), project).expect("a project file");
    }
    }
    }
    };
#![allow(dead_code)] // (each test crate uses some of these)
#[allow(unused_imports)] // (each test crate uses some of these)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! summary line, so that a test compares those and not the sentence.
//! What the command-line tests of `antt check DIR` share: reading the numbers out of a library's
/// `library \`…\`: M module(s)…, N declaration(s) admitted…` → (M, loaded, N), where `loaded` is
/// `path` made whole. Cargo gives tests whole paths, and Bazel gives them paths from the folder in which it starts the test.
/// A summary with nothing rejected and no dependencies.
/// and how many of those it loaded. The tests compare these and not the sentence.
/// antt checks no file that no project file governs, and none that no `mod` line names (docs/packaging.md §2.2).
/// cache, its declarations admitted and not, and the modules of its dependencies its session met
/// Makes every `.antt` file in `dir`, and below it, a module of a library `scratch`: by the one-line project file, and by
/// one process, and two of them have been seen to get one folder by it.)
/// the "k unchanged, loaded from the cache" count (0 when absent).
/// The `antt` program under test. Its path is whole, so it can be started in another folder.
/// the `mod` lines that [`write`] lays for each file that is written afterward ([`lay_tree`] for those that stand already).
/// The end of a scratch folder's name, which no other call in this process gets: the process id, the clock, and a count. (The clock is not enough: a program's tests run as threads of
/// The number standing before `needle` in `hay`; `None` only when `needle` is not there.
/// The number standing before `needle` in the library summary line (0 when absent).
/// The Python that runs antt's tools: the one that `PYTHON3` names, as under Bazel, or else the one on the path.
/// What a library's summary line says: its modules and how many of them were loaded from the
/// Writes `project` as the project file of `dir`, and into each folder that it mounts the project file of a library whose sources lie there.
fn whole(path: &str) -> String {
mod tree;
pub fn antt_program() -> &'static str {
pub fn lay_project(dir: &std::path::Path, project: &str) {
pub fn lib_summary(stderr: &str, lib: &str) -> LibSummary {
pub fn num_before(hay: &str, needle: &str) -> Option<usize> {
pub fn own(modules: usize, loaded: usize, admitted: usize) -> LibSummary {
pub fn python3() -> String {
pub fn scratch_project(dir: &std::path::Path) {
pub fn summary(stderr: &str) -> (usize, usize, usize) {
pub fn summary_num(stderr: &str, needle: &str) -> usize {
pub fn unique() -> String {
pub mod consumer;
pub mod edited;
pub struct LibSummary {
pub use tree::{lay_tree, lay_trees_above, remove_file, write};
use std::sync::LazyLock;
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
}
