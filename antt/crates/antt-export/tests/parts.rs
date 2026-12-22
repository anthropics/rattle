














            (options.session_wanted, options.by_statement) = (true, by_statement);
            assert!(checked.accepted());
            assert_eq!(named[0], there[0], "{path}: {name}");
            BTreeSet::from_iter(read.map(|(name, digests)| (name, digests[0])))
            bytes(g, &Vec::from_iter(g.item_refs().filter(has_its_body)))
            let (_, there) = &session[at.expect("an item of the session")];
            let (dir, threads) = (dir.clone(), 0);
            let at = session.binary_search_by(|it| it.0.cmp(&name));
            let checked = check_library(&project, 0, options).expect("checked");
            let g = &checked.globals;
            let has_its_body = |it: &ItemRef| Part::of(g, &[*it], &|_| true).is_ok();
            let mut options = CheckOptions::on(stack);
            let read = digests(read_a_part(part, "a build", "a test")).into_iter();
            options.cache = cache.then_some(Cache { dir, threads });
            options.places = Some(std::sync::Arc::new(Threads::new(jobs, || None)));
        .admit_trusted(grant, one)
        .expect("in scope");
        assert!(alone == cold);
        assert!(firsts(&stated).is_subset(&firsts(&alone)));
        assert_eq!(digests(whole), session, "{path}");
        assert_eq!(refused.as_deref(), Some(name));
        bytes(&a, &definitions(&a, &["top", "unused", "one"])),
        bytes(&b, &definitions(&b, &["one", "unused", "top"]))
        bytes(&g, &[ItemRef::Def(same)])
        false => s.load(&parts.concat()).map(drop),
        for (name, named) in digests(last) {
        let [alone, cold, stated] = runs.map(|(jobs, cache, by_statement)| {
        let all = Vec::from_iter(antt_export::lister::list(&g).iter().map(|it| it.item));
        let body = g.terms().add(Tm::Def(one, g.terms().level_args(&[])));
        let firsts = |part: &[u8]| {
        let last = read_a_part(&bytes(&g, &all[all.len() - 1..]), "a build", "a test");
        let one = g.lookup("one").expect("admitted");
        let project = antt_elab::project::Project::read(&file).expect("the project file");
        let refused = Part::of(&g, &definitions(&g, &["unused", name]), &|_| is_axiom).err();
        let runs = [(1, false, false), (8, true, false), (8, true, true)];
        let same = g.add_definition("same", &[], ty, body).expect("checked");
        let session = digests(read(&write(&g, &HEADER), "a build", "a test"));
        let ty = g.def(one).expect("held").ty;
        let whole = read_a_part(&bytes(&g, &all), "a build", "a test");
        std::fs::remove_dir_all(dir).expect("removable");
        true => s.load_trusted(&parts.concat(), grant).map(drop),
        }
        });
        };
    "axiom any : N\n\n",
    "data N : Type 0 where\n  z : N\n  s : N → N\n\n",
    "data U : Type 0 where\n  tt : U\n\n",
    "one : N\none = s z\n\n",
    "unused : U\nunused = tt\n\n",
    (checking.worker(antt_terms::StackBudget::UNLIMITED))
    );
    .expect("admitted");
    antt_terms::with_large_stack(move |stack| {
    assert!(!part.clean);
    assert!(*names == ["A", "a", "B", "b"] && *said == [1], "{names:?}");
    assert_eq!(
    assert_eq!(part.admissions, [4, 2, 4, 4, 4, 3]);
    assert_eq!(part.names, ["N", "any", "U", "drop", "one", "top"]);
    assert_eq!(part.names, ["U", "top", "a", "N", "one"]);
    assert_eq!(without, with);
    assert_ne!(write(&a, &HEADER), write(&b, &HEADER), "PREMISE");
    for (name, is_axiom) in [("one", true), ("any", false)] {
    for (path, g) in common::sessions() {
    g.finish_checking(checking);
    items
    items.sort();
    let (a, b) = (in_order(), session(&turned, true));
    let (names, said) = &read_a_part(&part, "a build", "a test").said["id"];
    let [without, with] = [g, in_order()].map(|mut g| {
    let above = "a : U\na = top\n";
    let any = g.lookup("any").expect("admitted");
    let checking = g.begin_checking(&[&one]);
    let definition = |name: &&str| ItemRef::Def(g.lookup(name).expect("a definition"));
    let dir = std::env::temp_dir().join(format!("antt-export-parts-{}", std::process::id()));
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
    let g = in_order();
    let g = session(&[&TYPES[..], &LEMMAS, &[TOP, above]].concat(), false);
    let g = session(&[id], false);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let id = "id : (A : Type 0) → (a : A) → A\nid = λ B b. b\n";
    let mut g = session(&[&TYPES[..], &LEMMAS[1..]].concat(), false);
    let mut items = Vec::from_iter(read.names.into_iter().zip(read.digests));
    let mut out = Vec::new();
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let one = antt_terms::globals::PreparedItem::Def(one);
    let one = g.prepare_withheld_definition("one", &[], ty, &[]);
    let part = bytes(&g, &definitions(&g, &["a", "one"]));
    let part = bytes(&g, &definitions(&g, &["id"]));
    let part = bytes(&g, &definitions(&g, &["top", "any"]));
    let part = Part::of(g, whole, &|_| true).expect("each body is there");
    let part = read_a_part(&part, "a build", "a test");
    let part = read_a_part(&part, "a build", "a test");
    let said = |item| vec![antt_export::lister::kind_byte(item)];
    let turned = [TYPES[1], TYPES[0], LEMMAS[2], LEMMAS[1], LEMMAS[0], TOP];
    let ty = g.def(any).expect("held").ty;
    match trusted {
    names.iter().map(definition).collect()
    out
    part.write(&HEADER, &said, &mut out).expect("written");
    s.into_globals()
    session(&[&TYPES[..], &LEMMAS, &[TOP]].concat(), false)
    use antt_elab::session::{Cache, CheckOptions, Threads, check_library};
    }
    }
    }
    });
    });
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A part of a session (`part::Part`): what it holds, in which order, and that its bytes go by names and terms alone.
/// A definition whose body the session was not given is refused whole, as is one with no body that is no axiom. The first is named
/// A whole item stands after what it mentions. Nothing is followed from an item that is only named, so it can stand before a
/// as where the body is there.
/// Beside a whole item stand the names of its binders, the type's before the body's, and the caller's bytes.
/// cache. Loaded from the cache by statements alone, it names each item under the same digest.
/// change no byte.
/// Each item's name with its digests, in the order of the names.
/// last item alone names the others under the first of theirs.
/// Over the accept fixtures: a part with every item whole has the session's items under the session's digests, and one with the
/// The order in which the items came in, the order in which they are asked for, and whether an item was checked or taken on trust
/// The standard library, as the elaborator makes it, is the same part on one thread with no cache and on eight over an empty
/// whole one that it mentions. An axiom that is whole says so.
];
];
const LEMMAS: [&str; 3] = [
const TOP: &str = "drop : N → N → U\ndrop = λ _ _. tt\n\ntop : U\ntop = drop one any\n";
const TYPES: [&str; 2] = [
fn a_librarys_part_is_the_same_on_threads_and_over_a_cache() {
fn a_part_has_the_sessions_digests() {
fn a_part_holds_its_items_and_names_what_they_mention() {
fn a_parts_bytes_go_by_names_and_terms_alone() {
fn a_whole_item_has_its_binders_names() {
fn a_withheld_body_can_only_be_named() {
fn bytes(g: &Globals, whole: &[ItemRef]) -> Vec<u8> {
fn definitions(g: &Globals, names: &[&str]) -> Vec<ItemRef> {
fn digests(read: Read) -> Vec<(String, Vec<[u8; 32]>)> {
fn in_order() -> Globals {
fn session(parts: &[&str], trusted: bool) -> Globals {
mod common;
use antt_elab::session::kernel::core_session;
use antt_export::file::write;
use antt_export::part::Part;
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::syntax::Tm;
use common::HEADER;
use common::reader::{Read, read, read_a_part};
use std::collections::BTreeSet;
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
