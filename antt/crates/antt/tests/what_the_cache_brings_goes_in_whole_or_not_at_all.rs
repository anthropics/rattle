















                "{at}"
                "{at}"
                "{at}"
                "{at}"
                "{at}"
                "{at}"
                ("admitted", &["h".to_string()][..]),
                ("admitted", 0),
                ("skipped", &["f".to_string()][..]),
                (after.status.name(), after.depends_on_holes.len()),
                (report(c, "after"), report(c, "uses-f"), report(c, "uses-h"));
                (uses_f.status.name(), &*uses_f.depends_on_unadmitted),
                (uses_h.status.name(), &*uses_h.depends_on_holes),
                d.record.word() == "declined" && why.contains("`incr.Blocks.g`")
                format!("{:?}", came_to(c)),
                format!("{:?}", came_to(c)),
                format!("{:?}", came_to(fresh)),
                format!("{:?}", came_to(fresh)),
                let why = d.record.sentence().unwrap_or_default();
                loaded_whole(c, "probe.C") && !loaded_whole(c, "probe.A"),
                return;
                return;
             abbrev pub h : N\nh = ?\n\nabbrev deep : {}\ndeep = z\n",
            "pub data N : Type 0 where\n  z : N\n\nabbrev W : Type 0 → Type 0\nW A = A\n\n\
            );
            );
            );
            );
            );
            );
            ..CheckOptions::on(stack)
            .collect::<Vec<_>>(),
            .map(|m| (m.name.clone(), stopped(&m.stopped)))
            // (on the smallest stacks antt cannot read the text either, or cannot resolve its names)
            // `C`'s file is loaded and `A`'s is not: `A` is elaborated from its source instead
            // `f`, which went in before `g` was refused, is not there
            // each list of what rests on a hole is right
            // where the block, elaborated instead, is refused for its depth there too:
            allow_holes: true,
            assert!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(with_no_body(c), both(&["incr.Blocks.h"]), "{at}");
            cache: dir.map(|dir| antt_elab::session::Cache { dir, threads: 0 }),
            copy_dir(&entry.path(), &target);
            deep(3000)
            if block.status.name() != "rejected" {
            let (after, uses_f, uses_h) =
            let refused = |d: &&DeclReport| {
            let Some(block) = c.decls.iter().find(refused) else {
            part_way += 1;
            part_way += 1;
            refused_again += 1;
            return;
            std::fs::copy(entry.path(), target).expect("the file is copied");
            }
            };
            };
         abbrev after : N\nafter = z\n\n\
         abbrev h : N\nh = ?\n\n\
         abbrev mutual\n  f : E → N\n  f ez = ?\n  f (es y) = z\n  g : O → P 20000\n  g (os x) = f x\n\n\
         abbrev P : N → Type 0\nP n = N\n\n\
         abbrev pub uses-k : M\nuses-k = k\n\nabbrev pub uses-h : N\nuses-h = h\n",
         abbrev uses-f : N\nuses-f = f ez\n\n\
         abbrev uses-h : N\nuses-h = h\n",
         mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\n\
        "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
        "from probe.C use M, k\nfrom probe.A use N, h\n\n\
        "on no stack could antt read the text and the kernel not follow `g`'s type"
        "on no such stack was the block refused when it was elaborated"
        "probe.A"
        "pub data M : Type 0 where\n  m : M\n\nabbrev pub k : M\nk = ?\n",
        "the kernel follows `deep`'s type on 2 MiB of stack"
        &check(&file, text, Some(&again), None),
        &format!(
        &installed,
        &loaded,
        &mut |at, c, fresh| {
        &mut |at, c, fresh| {
        &scratch,
        &scratch,
        (&file, &text, &cold),
        (&file, text, &cold),
        (c.modules.iter())
        (d.name.clone(), d.status.name(), d.assumed, on, holes)
        ),
        .assumed
        .canonicalize()
        .chain((g.datas().iter().flatten()).map(|d| (d.sorts[0].name.to_string(), false)))
        .chain((g.records().iter().flatten()).map(|r| (r.name.to_string(), false)))
        .collect();
        .collect();
        .expect("Blocks.antt");
        .filter(|d| d.body.is_assumed() && !antt_elab::session::BUILT_IN_AXIOMS.contains(&&*d.name))
        .iter())
        .join("../../fixtures/surface/libraries/incr/src/Blocks.antt")
        .map(|d| (d.name.to_string(), d.body.is_assumed()))
        .map(|d| d.name.to_string())
        both(&["incr.Blocks.f", "incr.Blocks.g", "incr.Blocks.h"])
        c.decls.iter().any(of_the_block)
        c.decls.iter().map(said).collect::<Vec<_>>(),
        cache.map(Path::to_path_buf),
        check_path(&file, &text, options)
        copy_dir(cold, &warm);
        file.to_path_buf(),
        held,
        if done(&c) {
        if entry.file_type().expect("its type").is_dir() {
        let (on, holes) = (d.depends_on_unadmitted.clone(), d.depends_on_holes.clone());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let c = check(file, text, Some(&warm), Some(half_mib << 19));
        let dir = std::env::temp_dir().join(format!("antt-part-way-{tag}-{}", std::process::id()));
        let entry = entry.expect("an entry");
        let fresh = check(file, text, None, Some(half_mib << 19));
        let m = (c.modules.iter().find(|m| m.name == name)).expect(name);
        let of_the_block = |d: &DeclReport| d.name == "f" && d.record.word() == "installed";
        let options = CheckOptions {
        let stack = stack.map_or(all, antt_terms::StackBudget::at_thread_entry);
        let target = to.join(entry.file_name());
        let warm = scratch.0.join(format!("warm-{half_mib}"));
        look(&format!("on {half_mib} half-MiB of stack"), &c, &fresh);
        matches!(m.origin, antt_elab::session::ModuleOrigin::Artifact { .. })
        part_way > 0,
        part_way > 0,
        r#"{ "name": "probe" }"#,
        refused_again > 0,
        Scratch(dir)
        scratch.0.join("project/antt-project.json"),
        src.join("A.antt"),
        src.join("B.antt"),
        src.join("C.antt"),
        std::fs::create_dir_all(&dir).expect("the folder is made");
        stopped(&c.stopped),
        text.to_string(),
        with_no_body(&c),
        |e: &Option<antt_elab::elab::error::ElabError>| e.as_ref().map(|e| e.kind.clone());
        }
        }
        } else {
        },
        },
        };
    (
    (0..depth).fold("N".to_string(), |t, _| format!("W ({t})"))
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no report of {name}"))
    (file, text, cold): (&Path, &str, &Path),
    (held, told)
    (names.clone(), names)
    )
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .collect();
    .map(|name| name.to_string())
    // (checked as module `Blocks` of the `incr` fixture library)
    // (the control: on a large stack the cache's file of `A` is loaded)
    antt_terms::with_large_stack(move |all| {
    assert!(
    assert!(
    assert!(
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(loaded_whole(
    assert_eq!(
    assert_eq!(report(&c, "uses-h").depends_on_holes, ["probe.A.h"]);
    assert_eq!(with_no_body(&c), both(&["probe.A.h", "probe.C.k"]));
    copy_dir(&cold, &again);
    done: &dyn Fn(&Checked) -> bool,
    fn drop(&mut self) {
    fn new(tag: &str) -> Scratch {
    for entry in std::fs::read_dir(from).expect("the folder is read") {
    for half_mib in 4..128 {
    held.sort();
    held.sort();
    let (file, text) = (
    let (file, text, dir) = (
    let (mut part_way, mut refused_again) = (0, 0);
    let again = scratch.0.join("again");
    let c = check(&file, &text, Some(&cold), None);
    let c = check(&file, text, Some(&cold), None);
    let cold = scratch.0.join("cold");
    let cold = scratch.0.join("cold");
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
    let g = &c.globals;
    let installed = |c: &Checked| {
    let loaded = |c: &Checked| loaded_whole(c, "probe.A");
    let loaded_whole = |c: &Checked, name: &str| {
    let mut held: Vec<(String, bool)> = (g.defs().iter().flatten())
    let mut held: Vec<String> = (c.globals.defs().iter().flatten())
    let mut part_way = 0;
    let mut told: Vec<String> = (antt_elab::session::trust_but_for_idle_axioms(&c.globals)
    let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
    let said = |d: &DeclReport| {
    let scratch = Scratch::new("module");
    let scratch = Scratch::new("record");
    let src = scratch.0.join("project/src");
    let stopped =
    let text = String::from(
    let write = |path: PathBuf, text: &str| common::write(path, text).expect("a file is written");
    look: &mut dyn FnMut(&str, &Checked, &Checked),
    on_small_stacks(
    on_small_stacks(
    panic!("64 MiB of stack are still too few");
    scratch: &Scratch,
    std::fs::create_dir_all(&src).expect("the project's folder");
    std::fs::create_dir_all(to).expect("the folder is made");
    told.sort();
    write(
    write(
    write(
    write(file.clone(), text);
    }
    }
    }
    }
    })
    };
    };
    };
#[test]
#[test]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A group's saved record, and a cached module's file, go into the kernel whole or not at all.
//! No byte is forged: the size of the stack is in no cache key. A text is checked on a large stack,
//! the module is elaborated instead: the check then holds, and says, what a check without the cache does.
//! then over the same cache on a small one, where the kernel cannot follow a deeply nested type.
//! Where the kernel refuses a later item of one, nothing of it stays, and the group or
//! Which sizes are small enough depends on the build, so each test looks for them.
/// `N` under `depth` applications of `W`.
/// A check of `text` as `file` under `--allow-holes` over the cache in `cache`, or without one, on a
/// A folder of one test's own, removed when dropped.
/// An imported module's file holds all its items: here `h`, which has a hole, then `deep`. A check that
/// Check `text` over copies of the cache `cold`, on stacks from 2 MiB up in steps of half a MiB, and
/// depends on, of the file and of the modules it read, and the name of every item that the kernel holds,
/// Every member of a `mutual` block with a hole is admitted with no body, so the block's record holds
/// hand each check to `look` with a phrase that tells the size and with a check of the same text on
/// is about (`done` says so).
/// loads the file does not read the module's source first, so every small stack comes to this.
/// several such items: here `f`, then `g`, whose type is deep. It is deep as a term and not as a
/// text (a numeral is as many constructors), so that there are stacks on which antt reads the text and
/// The kernel's definitions with no body, and those that its trust report lists, each sorted, without the built-in axioms.
/// the kernel's scope pass, all that an installed item gets, cannot follow the term.
/// the same stack without the cache, as far as the first that takes from the cache what the test
/// thread whose stack is large. antt is told that it has `stack` bytes of it, or all of it.
/// What a check came to: where it stopped, each report's name, status and what it says that it
/// with whether it has a body.
fn a_modules_file_that_the_kernel_refuses_part_way_leaves_nothing() {
fn a_record_that_the_kernel_refuses_part_way_leaves_nothing() {
fn both(names: &[&str]) -> (Vec<String>, Vec<String>) {
fn came_to(c: &Checked) -> impl PartialEq + std::fmt::Debug {
fn check(file: &Path, text: &str, cache: Option<&Path>, stack: Option<usize>) -> Checked {
fn copy_dir(from: &Path, to: &Path) {
fn deep(depth: usize) -> String {
fn on_small_stacks(
fn report<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn with_no_body(c: &Checked) -> (Vec<String>, Vec<String>) {
impl Drop for Scratch {
impl Scratch {
mod common;
struct Scratch(PathBuf);
use antt_elab::session::{CheckOptions, Checked, DeclReport, check_path};
use std::path::{Path, PathBuf};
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
