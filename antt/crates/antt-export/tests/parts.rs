// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part of a session (`part::Part`): what it holds, in which order, and that its bytes go by names and terms alone.

mod common;

use antt_elab::session::kernel::core_session;
use antt_export::file::write;
use antt_export::part::Part;
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::Tm;
use common::HEADER;
use common::reader::{Read, read, read_a_part};
use std::collections::BTreeSet;

const TYPES: [&str; 2] = [
    "data N : Type 0 where\n  z : N\n  s : N → N\n\n",
    "data U : Type 0 where\n  tt : U\n\n",
];
const LEMMAS: [&str; 3] = [
    "one : N\none = s z\n\n",
    "axiom any : N\n\n",
    "unused : U\nunused = tt\n\n",
];
const TOP: &str = "drop : N → N → U\ndrop = λ _ _. tt\n\ntop : U\ntop = drop one any\n";

fn session(parts: &[&str], trusted: bool) -> Globals {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    match trusted {
        true => s.load_trusted(&parts.concat(), grant).map(drop),
        false => s.load(&parts.concat()).map(drop),
    }
    .expect("admitted");
    s.into_globals()
}

fn in_order() -> Globals {
    session(&[&TYPES[..], &LEMMAS, &[TOP]].concat(), false)
}

fn definitions(g: &Globals, names: &[&str]) -> Vec<ItemRef> {
    let definition = |name: &&str| ItemRef::Def(g.lookup(name).expect("a definition"));
    names.iter().map(definition).collect()
}

fn bytes(g: &Globals, whole: &[ItemRef]) -> Vec<u8> {
    let mut out = Vec::new();
    let part = Part::of(g, whole, &|_| true).expect("each body is there");
    let said = |item| vec![antt_export::lister::kind_byte(item)];
    part.write(&HEADER, &said, &mut out).expect("written");
    out
}

/// Each item's name with its digests, in the order of the names.
fn digests(read: Read) -> Vec<(String, Vec<[u8; 32]>)> {
    let mut items = Vec::from_iter(read.names.into_iter().zip(read.digests));
    items.sort();
    items
}

/// A whole item stands after what it mentions. Nothing is followed from an item that is only named, so it can stand before a
/// whole one that it mentions. An axiom that is whole says so.
#[test]
fn a_part_holds_its_items_and_names_what_they_mention() {
    let g = in_order();
    let part = bytes(&g, &definitions(&g, &["top", "any"]));
    let part = read_a_part(&part, "a build", "a test");
    assert!(!part.clean);
    assert_eq!(part.names, ["N", "any", "U", "drop", "one", "top"]);
    assert_eq!(part.admissions, [4, 2, 4, 4, 4, 3]);
    let above = "a : U\na = top\n";
    let g = session(&[&TYPES[..], &LEMMAS, &[TOP, above]].concat(), false);
    let part = bytes(&g, &definitions(&g, &["a", "one"]));
    let part = read_a_part(&part, "a build", "a test");
    assert_eq!(part.names, ["U", "top", "a", "N", "one"]);
}

/// Beside a whole item stand the names of its binders, the type's before the body's, and the caller's bytes.
#[test]
fn a_whole_item_has_its_binders_names() {
    let id = "id : (A : Type 0) → (a : A) → A\nid = λ B b. b\n";
    let g = session(&[id], false);
    let part = bytes(&g, &definitions(&g, &["id"]));
    let (names, said) = &read_a_part(&part, "a build", "a test").said["id"];
    assert!(*names == ["A", "a", "B", "b"] && *said == [1], "{names:?}");
}

/// The order in which the items came in, the order in which they are asked for, and whether an item was checked or taken on trust
