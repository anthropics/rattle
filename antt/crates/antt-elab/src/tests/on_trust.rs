














            ("keep", true)
            ("proved", false),
            ("R", true),
            ("Two", true),
            .assumed
            .is_empty(),
            panic!("PREMISE: {} was not loaded: {:?}", m.name, m.origin)
        "keep",
        "keep",
        "keep.@where.go",
        "keep.@where.go",
        "PREMISE"
        "PREMISE: nothing is opened"
        "proved",
        "R",
        "R",
        "R.x",
        "R.x",
        "Two",
        "Two",
        "Two.NoConfusion",
        "Two.NoConfusion",
        "{anothers}"
        "{unnoted}"
        (&m.origin, &m.checked_file, &m.checked_file_at),
        (&ModuleOrigin::Source, &CheckedFile::NotFound, &None)
        *said.downcast::<String>().expect("words")
        ..ModuleReport::new("lib.M".to_string())
        ..opts
        .collect();
        .map(|d| table.taken_on_trust_with(ItemRef::Def(DefId(d))))
        [
        ],
        allow_holes: true,
        anothers.contains("brought by the module `lib.Else`, whose name does not begin its own"),
        assert!(lows.contains(&name), "{name}: {told:?}");
        assert!(of(&told, "lib.Low").contains(&name), "{name}: {told:?}");
        assert!(so_named.contains(&on.item), "{on:?}: {so_named:?}");
        assert_eq!(of(&told, &m.name).len(), items, "{}: {told:?}", m.name);
        crate::session::trust_but_for_idle_axioms(&warm.globals)
        decls: vec![DeclReport::new("x".to_string(), kind, at, Status::Rejected)],
        let asked = std::panic::AssertUnwindSafe(|| on_trust_of(&warm.globals, table));
        let ModuleOrigin::Artifact { items, .. } = m.origin else {
        let said = std::panic::catch_unwind(asked).expect_err("it panics");
        let so_named = antt_text::session::items_named(globals, &on.whole_name());
        owned(&[("lib.M", "a"), ("lib.M", "h"), ("lib.N", "b")])
        owned(&[("lib.M", "a"), ("lib.N", "b")])
        owned(&[("lib.M", "a"), ("lib.N", "b")])
        pairs(assumed),
        pairs(assumed_of(&warm.modules)),
        pairs(axioms_of(&c.modules)),
        reused,
        unnoted.contains("no module's checked file, record or part is noted as having brought it"),
        };
    (listed.into_iter().map(|on| (on.module, on.name))).collect()
    (pairs.iter().map(|(m, n)| (m.to_string(), n.to_string()))).collect()
    );
    );
    );
    );
    );
    );
    );
    );
    // over a cache, with nothing opened
    [("lib.Low", LOW), ("lib.Low.Kid", KID), ("lib.Top", TOP)]
    ] {
    ] {
    anothers.took_on_trust("lib.Else", &warm.globals.item_refs().collect::<Vec<_>>());
    assert!(
    assert!(
    assert!(
    assert!(!lows.iter().any(|name| name.contains("proved")), "{told:?}");
    assert!(!of(&told, "lib.Low").contains(&"Kid.y"), "{told:?}");
    assert!(!told(&warm).is_empty(), "PREMISE");
    assert!(c.accepted(), "PREMISE");
    assert!(c.globals.lookup("lib.Low.proved").is_some(), "PREMISE");
    assert!(cold.accepted(), "PREMISE");
    assert!(m.caught.is_empty() && m.walked.is_empty() && m.unused.is_empty());
    assert!(m.decls.is_empty() && m.group_records.is_empty() && m.stopped.is_none());
    assert!(m.handles.is_empty());
    assert!(m.path.is_none() && m.library.is_none() && m.plugin.is_none() && m.src.is_empty());
    assert!(of(&told, "lib.Low.Kid").contains(&"y") && of(&told, "lib.Top").contains(&"z"));
    assert!(of(&told, "lib.Low.Kid").contains(&"y") && of(&told, "lib.Top").contains(&"z"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((&*m.name, m.file), ("lib.M", crate::scope::FileId(0)));
    assert_eq!((&*refused.name, refused.accepted()), ("lib.M", false));
    assert_eq!((m.accepted(), m.verdict()), (true, Verdict::Accepted));
    assert_eq!(datas, [None, a, None]);
    assert_eq!(defs, [None, a, a, a, a, None, None, None, a, b, None]);
    assert_eq!(listed, told.len(), "{told:?}");
    assert_eq!(listed.len(), globals.admitted_on_trust());
    assert_eq!(modules, ALL, "PREMISE");
    assert_eq!(records, [a, None]);
    assert_eq!(told(&cold), []);
    assert_eq!(whole, kernels);
    assert_eq!(whole, kernels);
    by_module(&c.globals, &c.table)
    CheckOptions, CheckedFile, DeclReport, LibraryChecked, ListedAxiom, ModuleOrigin, ModuleReport,
    edited[0].1 = &low;
    for m in &warm.modules {
    for name in [
    for name in [
    for on in &listed {
    its.map(|(_, name)| name.as_str()).collect()
    kernels.sort();
    let (a, b) = (Some("A"), Some("B"));
    let (kind, at) = (crate::report::DeclKind::Definition, Default::default());
    let anothers = said(&anothers);
    let assumed = assumed_of(&c.modules);
    let both = ["lib.M", "lib.N"];
    let c = run_over(&[("lib.M", m), ("lib.N", n)], &both, |opts| CheckOptions {
    let c = run_over(&edited, &ALL, over(room.0.join("c"), true));
    let cold = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let datas = [0, 1, 2].map(|x| table.taken_on_trust_with(ItemRef::Data(DataId(x))));
    let def = |d| ItemRef::Def(DefId(d));
    let defs: Vec<Option<&str>> = (4..=14)
    let its = told.iter().filter(|(m, _)| m == module);
    let kernels = crate::session::trust_but_for_idle_axioms(&c.globals).assumed;
    let kernels: Vec<String> = kernels.iter().map(|name| name.to_string()).collect();
    let kernels: Vec<String> = kernels.iter().map(|name| name.to_string()).collect();
    let listed = ALL.iter().map(|m| of(&told, m).len()).sum::<usize>();
    let listed = on_trust_of(globals, table);
    let low = LOW.replace("proved = tt", "proved = ff");
    let lows = of(&told, "lib.Low");
    let m = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub a : Two\n\npub h : Two\nh = ?\n\npub whole : Two\nwhole = tt\n";
    let m = m.replace("h = ?", "h = ff");
    let m = ModuleReport::new("lib.M".to_string());
    let modules: Vec<&str> = warm.modules.iter().map(|m| &*m.name).collect();
    let mut anothers = Table::default();
    let mut edited = texts();
    let mut kernels = globals.trust_report().on_trust;
    let mut table = Table::default();
    let n = "from lib.M use Two\n\naxiom pub b : Two\n";
    let records = [0, 1].map(|r| table.taken_on_trust_with(ItemRef::Record(RecordId(r))));
    let refused = ModuleReport {
    let report = c.module("lib.Low").expect("reported");
    let reused: Vec<(&str, bool)> = (report.decls.iter().map(|d| (&*d.name, d.reused))).collect();
    let room = Room::new("on-trust-assumed");
    let room = Room::new("on-trust-file");
    let room = Room::new("on-trust-record");
    let room = Room::new("on-trust-unnoted");
    let said = |table: &Table| {
    let texts = [("lib.M", &*m), ("lib.N", n)];
    let told = told(&c);
    let told = told(&warm);
    let unnoted = said(&Table::default());
    let warm = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let warm = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let warm = run_over(&texts, &both, over(room.0.join("c"), false));
    let whole: Vec<String> = assumed.iter().map(ListedAxiom::whole_name).collect();
    let whole: Vec<String> = listed.iter().map(OnTrust::whole_name).collect();
    listed.into_iter().map(|a| (a.module, a.name)).collect()
    OnTrust, Status, Verdict, assumed_of, axioms_of, on_trust_of,
    run_over(&texts(), &ALL, over(room.0.join("c"), true));
    run_over(&texts(), &ALL, over(room.0.join("c"), true));
    run_over(&texts, &both, over(room.0.join("c"), false));
    table.took_on_trust("A", &[def(12), ItemRef::Record(RecordId(0))]);
    table.took_on_trust("A", &[def(5), def(6), def(7)]);
    table.took_on_trust("A", &[def(8), ItemRef::Data(DataId(1))]);
    table.took_on_trust("B", &[]);
    table.took_on_trust("B", &[def(13)]);
    }
    }
    }
    }
    });
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and a module that was opened for nothing (`tests::modules`) where those have their harnesses, through [`by_module`]. Then what stands
//! checked file and a group's record here; a record that is declined after its items came in (`tests::faults`), a part (`tests::carried`)
//! What a run took on trust, told by module ([`on_trust_of`]), held to the kernel's own list over each way in: a module's
//! with no body ([`assumed_of`]), and the maker of a module's report.
/// [`on_trust_of`] as pairs of a module and a name. It is held to the kernel's own list name by name, to the kernel's own count, and each
/// A report that is made by hand has its module's name and says nothing else; what it is to say is set afterward.
/// a row, or apart; a load that brought nothing.
/// A run that loads every module from its checked file. Each item is told as its own module's: as many as the module's report says came in,
/// An edit in the middle of a module. What stands before and after it comes from the records, in two loads with this run's own check
/// An item on trust of which no module is noted, or a module whose name does not begin the item's, is a panic, in every build.
/// between them, and is told as the module's. What this run checked is not told.
/// declarations, so that with it edited the records around it come in apart.
/// entry's item to what the kernel holds under the entry's whole name.
/// the kernel's list. Of a module that is left unopened the kernel holds nothing, and the reports still tell.
/// The name of `lib.Low` begins that of its child `lib.Low.Kid`, and the names of its own items hold dots. `proved` stands between two other
/// The names that are told as `module`'s.
/// The notes by themselves: an item is found by the load between whose two readings its id lies, of its own kind of item; loads of one module in
/// those with dots in their names too, and the child's are not the parent's. A run that checks everything tells of nothing.
/// What stands with no body, by module: the axioms, and under the flag what has holes and stands in by its signature. Its whole names are
const ALL: [&str; 3] = ["lib.Low", "lib.Low.Kid", "lib.Top"];
const KID: &str = "from lib.Low use Two, tt\n\npub y : Two\ny = tt\n";
const LOW: &str = "pub mod Kid\n\npub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\npub record R : Type 0 where\n  pub x : Two\n\npub proved : Two\nproved = tt\n\npub keep : Two → Two\nkeep t = go t\n  where\n    go : Two → Two\n    go u = u\n";
const TOP: &str = "from lib.Low use Two, keep\nfrom lib.Low.Kid use y\n\npub z : Two\nz = keep y\n";
fn a_report_made_by_hand_has_its_modules_name_and_nothing_else() {
fn an_item_is_found_by_the_load_that_brought_it() {
fn an_item_on_trust_with_no_module_noted_is_a_panic() {
fn of<'t>(told: &'t [(String, String)], module: &str) -> Vec<&'t str> {
fn owned(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
fn pairs(listed: Vec<ListedAxiom>) -> Vec<(String, String)> {
fn texts() -> [(&'static str, &'static str); 3] {
fn told(c: &LibraryChecked) -> Vec<(String, String)> {
fn what_a_checked_file_brings_is_told_as_its_modules() {
fn what_a_record_brings_is_told_as_its_modules() {
fn what_stands_with_no_body_is_told_by_module() {
pub(super) fn by_module(globals: &Globals, table: &Table) -> Vec<(String, String)> {
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::syntax::{DataId, DefId, RecordId};
use crate::elab::Table;
use crate::session::{
use super::axioms::{Room, over, run_over};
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
};
