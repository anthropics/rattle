// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group's saved record, and a cached module's file, go into the kernel whole or not at all.
//! Where the kernel refuses a later item of one, nothing of it stays, and the group or
//! the module is elaborated instead: the check then holds, and says, what a check without the cache does.
//!
//! No byte is forged: the size of the stack is in no cache key. A text is checked on a large stack,
//! then over the same cache on a small one, where the kernel cannot follow a deeply nested type.
//! Which sizes are small enough depends on the build, so each test looks for them.

mod common;

use antt_elab::session::{CheckOptions, Checked, DeclReport, check_path};
use std::path::{Path, PathBuf};

/// `N` under `depth` applications of `W`.
fn deep(depth: usize) -> String {
    (0..depth).fold("N".to_string(), |t, _| format!("W ({t})"))
}

/// A folder of one test's own, removed when dropped.
struct Scratch(PathBuf);
impl Scratch {
    fn new(tag: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("antt-part-way-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("the folder is made");
        Scratch(dir)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("the folder is made");
    for entry in std::fs::read_dir(from).expect("the folder is read") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("its type").is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).expect("the file is copied");
        }
    }
}

/// A check of `text` as `file` under `--allow-holes` over the cache in `cache`, or without one, on a
/// thread whose stack is large. antt is told that it has `stack` bytes of it, or all of it.
fn check(file: &Path, text: &str, cache: Option<&Path>, stack: Option<usize>) -> Checked {
    let (file, text, dir) = (
        file.to_path_buf(),
        text.to_string(),
        cache.map(Path::to_path_buf),
    );
    antt_terms::with_large_stack(move |all| {
        let stack = stack.map_or(all, antt_terms::StackBudget::at_thread_entry);
        let options = CheckOptions {
            allow_holes: true,
            cache: dir.map(|dir| antt_elab::session::Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        check_path(&file, &text, options)
    })
}

/// Check `text` over copies of the cache `cold`, on stacks from 2 MiB up in steps of half a MiB, and
/// hand each check to `look` with a phrase that tells the size and with a check of the same text on
/// the same stack without the cache, as far as the first that takes from the cache what the test
/// is about (`done` says so).
fn on_small_stacks(
    scratch: &Scratch,
    (file, text, cold): (&Path, &str, &Path),
    done: &dyn Fn(&Checked) -> bool,
    look: &mut dyn FnMut(&str, &Checked, &Checked),
) {
    for half_mib in 4..128 {
        let warm = scratch.0.join(format!("warm-{half_mib}"));
        copy_dir(cold, &warm);
        let c = check(file, text, Some(&warm), Some(half_mib << 19));
        if done(&c) {
            return;
        }
        let fresh = check(file, text, None, Some(half_mib << 19));
        look(&format!("on {half_mib} half-MiB of stack"), &c, &fresh);
    }
    panic!("64 MiB of stack are still too few");
}

/// What a check came to: where it stopped, each report's name, status and what it says that it
/// depends on, of the file and of the modules it read, and the name of every item that the kernel holds,
/// with whether it has a body.
fn came_to(c: &Checked) -> impl PartialEq + std::fmt::Debug {
    let said = |d: &DeclReport| {
        let (on, holes) = (d.depends_on_unadmitted.clone(), d.depends_on_holes.clone());
        (d.name.clone(), d.status.name(), d.assumed, on, holes)
    };
    let stopped =
        |e: &Option<antt_elab::elab::error::ElabError>| e.as_ref().map(|e| e.kind.clone());
    let g = &c.globals;
    let mut held: Vec<(String, bool)> = (g.defs().iter().flatten())
        .map(|d| (d.name.to_string(), d.body.is_assumed()))
        .chain((g.datas().iter().flatten()).map(|d| (d.sorts[0].name.to_string(), false)))
        .chain((g.records().iter().flatten()).map(|r| (r.name.to_string(), false)))
        .collect();
    held.sort();
    (
        stopped(&c.stopped),
        c.decls.iter().map(said).collect::<Vec<_>>(),
        (c.modules.iter())
            .map(|m| (m.name.clone(), stopped(&m.stopped)))
            .collect::<Vec<_>>(),
        held,
    )
}

fn report<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no report of {name}"))
}

/// The kernel's definitions with no body, and those that its trust report lists, each sorted, without the built-in axioms.
fn with_no_body(c: &Checked) -> (Vec<String>, Vec<String>) {
    let mut held: Vec<String> = (c.globals.defs().iter().flatten())
        .filter(|d| d.body.is_assumed() && !antt_elab::session::BUILT_IN_AXIOMS.contains(&&*d.name))
        .map(|d| d.name.to_string())
        .collect();
    let mut told: Vec<String> = (antt_elab::session::trust_but_for_idle_axioms(&c.globals)
        .assumed
        .iter())
    .map(|name| name.to_string())
    .collect();
    held.sort();
    told.sort();
    (held, told)
}

fn both(names: &[&str]) -> (Vec<String>, Vec<String>) {
    let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
    (names.clone(), names)
}

/// Every member of a `mutual` block with a hole is admitted with no body, so the block's record holds
/// several such items: here `f`, then `g`, whose type is deep. It is deep as a term and not as a
/// text (a numeral is as many constructors), so that there are stacks on which antt reads the text and
/// the kernel's scope pass, all that an installed item gets, cannot follow the term.
#[test]
fn a_record_that_the_kernel_refuses_part_way_leaves_nothing() {
    let scratch = Scratch::new("record");
    // (checked as module `Blocks` of the `incr` fixture library)
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/surface/libraries/incr/src/Blocks.antt")
