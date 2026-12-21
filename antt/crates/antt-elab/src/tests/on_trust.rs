// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run took on trust, told by module ([`on_trust_of`]), held to the kernel's own list over each way in: a module's
//! checked file and a group's record here; a record that is declined after its items came in (`tests::faults`), a part (`tests::carried`)
//! and a module that was opened for nothing (`tests::modules`) where those have their harnesses, through [`by_module`]. Then what stands
//! with no body ([`assumed_of`]), and the maker of a module's report.

use super::axioms::{Room, over, run_over};
use crate::elab::Table;
use crate::session::{
    CheckOptions, CheckedFile, DeclReport, LibraryChecked, ListedAxiom, ModuleOrigin, ModuleReport,
    OnTrust, Status, Verdict, assumed_of, axioms_of, on_trust_of,
};
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};

/// [`on_trust_of`] as pairs of a module and a name. It is held to the kernel's own list name by name, to the kernel's own count, and each
/// entry's item to what the kernel holds under the entry's whole name.
pub(super) fn by_module(globals: &Globals, table: &Table) -> Vec<(String, String)> {
    let listed = on_trust_of(globals, table);
    let whole: Vec<String> = listed.iter().map(OnTrust::whole_name).collect();
    let mut kernels = globals.trust_report().on_trust;
    kernels.sort();
    let kernels: Vec<String> = kernels.iter().map(|name| name.to_string()).collect();
    assert_eq!(whole, kernels);
    assert_eq!(listed.len(), globals.admitted_on_trust());
    for on in &listed {
        let so_named = antt_text::session::items_named(globals, &on.whole_name());
        assert!(so_named.contains(&on.item), "{on:?}: {so_named:?}");
    }
    (listed.into_iter().map(|on| (on.module, on.name))).collect()
}

/// The name of `lib.Low` begins that of its child `lib.Low.Kid`, and the names of its own items hold dots. `proved` stands between two other
/// declarations, so that with it edited the records around it come in apart.
const LOW: &str = "pub mod Kid\n\npub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\npub record R : Type 0 where\n  pub x : Two\n\npub proved : Two\nproved = tt\n\npub keep : Two → Two\nkeep t = go t\n  where\n    go : Two → Two\n    go u = u\n";
const KID: &str = "from lib.Low use Two, tt\n\npub y : Two\ny = tt\n";
const TOP: &str = "from lib.Low use Two, keep\nfrom lib.Low.Kid use y\n\npub z : Two\nz = keep y\n";
const ALL: [&str; 3] = ["lib.Low", "lib.Low.Kid", "lib.Top"];

fn texts() -> [(&'static str, &'static str); 3] {
    [("lib.Low", LOW), ("lib.Low.Kid", KID), ("lib.Top", TOP)]
}

fn told(c: &LibraryChecked) -> Vec<(String, String)> {
    by_module(&c.globals, &c.table)
}

/// The names that are told as `module`'s.
fn of<'t>(told: &'t [(String, String)], module: &str) -> Vec<&'t str> {
    let its = told.iter().filter(|(m, _)| m == module);
    its.map(|(_, name)| name.as_str()).collect()
}

/// A run that loads every module from its checked file. Each item is told as its own module's: as many as the module's report says came in,
/// those with dots in their names too, and the child's are not the parent's. A run that checks everything tells of nothing.
#[test]
fn what_a_checked_file_brings_is_told_as_its_modules() {
    let room = Room::new("on-trust-file");
    let cold = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    assert!(cold.accepted(), "PREMISE");
    assert_eq!(told(&cold), []);
    let warm = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let told = told(&warm);
    for m in &warm.modules {
        let ModuleOrigin::Artifact { items, .. } = m.origin else {
            panic!("PREMISE: {} was not loaded: {:?}", m.name, m.origin)
        };
        assert_eq!(of(&told, &m.name).len(), items, "{}: {told:?}", m.name);
    }
    let modules: Vec<&str> = warm.modules.iter().map(|m| &*m.name).collect();
    assert_eq!(modules, ALL, "PREMISE");
    for name in [
        "Two",
        "Two.NoConfusion",
        "R",
        "R.x",
        "proved",
        "keep",
        "keep.@where.go",
    ] {
        assert!(of(&told, "lib.Low").contains(&name), "{name}: {told:?}");
    }
    assert!(of(&told, "lib.Low.Kid").contains(&"y") && of(&told, "lib.Top").contains(&"z"));
    assert!(!of(&told, "lib.Low").contains(&"Kid.y"), "{told:?}");
}

/// An edit in the middle of a module. What stands before and after it comes from the records, in two loads with this run's own check
/// between them, and is told as the module's. What this run checked is not told.
#[test]
fn what_a_record_brings_is_told_as_its_modules() {
    let room = Room::new("on-trust-record");
    run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let low = LOW.replace("proved = tt", "proved = ff");
    let mut edited = texts();
    edited[0].1 = &low;
    let c = run_over(&edited, &ALL, over(room.0.join("c"), true));
    assert!(c.accepted(), "PREMISE");
    let report = c.module("lib.Low").expect("reported");
    let reused: Vec<(&str, bool)> = (report.decls.iter().map(|d| (&*d.name, d.reused))).collect();
    assert_eq!(
        reused,
        [
            ("Two", true),
            ("R", true),
            ("proved", false),
            ("keep", true)
        ],
        "PREMISE"
    );
    let told = told(&c);
    let lows = of(&told, "lib.Low");
    for name in [
        "Two",
        "Two.NoConfusion",
        "R",
        "R.x",
        "keep",
        "keep.@where.go",
    ] {
        assert!(lows.contains(&name), "{name}: {told:?}");
    }
    assert!(!lows.iter().any(|name| name.contains("proved")), "{told:?}");
