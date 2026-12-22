
















            "the standard library is admitted in full"
            "{what}: {name} stands after an item that the kernel closed later"
            "{what}: {name}"
            (2, d.admission, vec![hash.0], (d.block.start, d.block.end))
            (3, r.admission, vec![hash.0], (r.block.start, r.block.end))
            (kind, admission, &digests),
            (read.kinds[k], read.admissions[k], &read.digests[k]),
            Admission::Assumed => 2,
            Admission::Checked => 1,
            Admission::Trusted => 3,
            assert_eq!(s.sort, 0, "{name}: an item is named by its first sort");
            checked.accepted(),
            last < Some(block) || (last == Some(block) && block.0 == block.1 && kind == 1),
            let d = g.data(s.data).expect("looked up");
            let hash = g.data_hash(s.data).expect("looked up");
            let hash = g.record_hash(r).expect("looked up");
            let r = g.record(r).expect("looked up");
        "{what}: the file holds every item, once"
        );
        );
        );
        .count();
        .item_refs()
        // (several definitions can close empty at one place; nothing else can share a pair)
        ask(&checked.globals, "lib/src")
        assert!(
        assert!(
        assert_eq!(
        g.datas().iter().any(|row| row.is_none()),
        g.defs().iter().any(|row| row.is_none()),
        g.item_refs().count(),
        g.records().iter().any(|row| row.is_none()),
        last = Some(block);
        let (kind, admission, digests, block) = the_kernel_says(g, name);
        let admission = match admission {
        let checked = check_library(&project, 0, options).expect("checked");
        let d = g.def(id).expect("looked up");
        let digests = [g.iface_hash(id), g.body_hash(id)].map(|h| h.expect("looked up").0);
        let digests = digests.to_vec();
        let options = CheckOptions::on(stack);
        let project = antt_elab::project::Project::read(&file).expect("the project file");
        None => panic!("the kernel knows no {name}"),
        read.names.len(),
        return (1, d.admission, digests, (d.block.start, d.block.end));
        Some(DataName::Record(r)) => {
        Some(DataName::Sort(s)) => {
        }
        }
        };
    );
    ];
    ask(&g, "an assumed definition");
    ask(&s.into_globals(), "on trust");
    assert!(items > 2000, "only {items} items");
    assert!(items > 5000, "only {items} items");
    assert!(s.load(stops).is_err(), "`bad` is ill typed");
    assert_eq!(
    assert_eq!(a_gap, [true; 3], "or this test says nothing");
    assert_eq!(ask(&g, "numbers that hold nothing"), built_in + 4);
    assert_eq!(read.clean, is_clean(&g.trust_report()), "{what}");
    const TEXT: &str = "\
    for (k, name) in read.names.iter().enumerate() {
    g.add_assumed_definition("axiom", &[], ty).expect("a type");
    if let Some(id) = g.lookup(name) {
    let a_gap = [
    let built_in = Globals::on(antt_terms::StackBudget::UNLIMITED)
    let file = common::written(g);
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
    let g = s.into_globals();
    let goes_on = "\
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let items = antt_terms::with_large_stack(move |stack| {
    let items: usize = common::sessions().map(|(path, g)| ask(&g, &path)).sum();
    let level = g.terms().level(antt_terms::level::Level::constant(0));
    let mut g = s.into_globals();
    let mut last = None;
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let read = common::reader::read(&file, "a build", "a test");
    let stops = "\
    let ty = g.terms().add(antt_terms::syntax::Tm::Type(level));
    match g.lookup_data(name) {
    read.names.len()
    s.load(goes_on).expect("admitted");
    s.load(TEXT).expect("admitted");
    s.load_trusted(TEXT, grant).expect("in scope");
    use antt_elab::session::{CheckOptions, check_library};
    }
    }
    }
    });
  f : N
  f : N
  gone : Type 0
  lost : Lost
  z : N
  z : N
";
";
";
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! checked"), held to the kernel: each exported file is read back, and the kernel is asked about each
//! item BY ITS NAME, which is another road than the writer's, who goes through the kernel's lists by
//! position.
//! What no reader of a file can check (`docs/export-format.md`, "What is believed and what is
///
///
///
///
/// (Every item of these sessions is checked: admissions are the next test's.)
/// definition's interface, gives an item another's name, leaves an item out, adds or moves one:
/// for that name; every item is there once; and they stand in the order in which the kernel closed
/// In the file, each name stands with the kind, the admission and the digests that the kernel has
/// item, and what stood after it was not installed.
/// pieces on the way.
/// Read `g`'s file back and ask the kernel about every item in it.
/// slips that leave every digest genuine, so that a reader of the file cannot in general see them.
/// terms begins and ends.
/// The kind, the admission and the digests that the kernel has for `name`, and where its block of
/// The same of a session in which numbers of each kind hold nothing: a load stopped at an ill-typed
/// The same of a session that the ELABORATOR made: the standard library, `lib/src`, from source.
/// The same of a session with an assumed definition and of one whose items, one of each kind among
/// their blocks of terms.
/// them, are on trust.
/// This fails if the lister, or the loop that writes the file, puts a body under another
/// This fails, besides, if an elaborated item is not as the page says: the reader takes the file to
/// This fails, besides, if an item is given another's admission, or one kind's is a constant.
/// This fails, besides, if the lister counts a number that holds nothing, or stops at one.
a : Type 1
a = Type 0
b : Type 2
b = Type 1
bad : Type 0
bad = Type 0
data Lost : Type 0 where
data N : Type 0 where
data N : Type 0 where
first : Type 1
first = Type 0
fn and_of_a_library_elaborated_from_source() {
fn and_of_a_session_with_numbers_that_hold_nothing() {
fn and_of_items_that_were_not_checked() {
fn ask(g: &Globals, what: &str) -> usize {
fn the_kernel_says(g: &Globals, name: &str) -> (u8, Admission, Vec<[u8; 32]>, (u32, u32)) {
fn what_the_file_says_of_a_name_is_what_the_kernel_says() {
last : N
last = z
mod common;
record Gone : Type 1 where
record R : Type 0 where
record R : Type 0 where
use antt_elab::session::kernel::{core_session, is_clean};
use antt_terms::globals::DataName;
use antt_terms::Globals;
use antt_terms::trust::Admission;
use antt_text::digest::Hashed as _;
}
}
}
}
}
}
