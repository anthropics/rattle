// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks of `use` lines in a header (docs/packaging.md §1.1).

use super::modules::{Tree, roots_checked};
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const DEFS: &str =
    "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record Bag : Type 0 where\n  pub size : ℕ\n";
const CARD: &str = "from L.Defs use ℕ, zero, Bag\n\nunfoldable pub card : Bag → ℕ\ncard x = x.size\n\nunfoldable pub size : Bag → ℕ\nsize x = zero\n\nunfoldable pub Bag-empty : Bag\nBag-empty = record { size = zero }\n";
const BAG: &str = "mod Bag where\n  unfoldable pub from L.Card use card, Bag-empty as empty\n";

/// Checks `entry` as the module `name`, beside the two above and `more`.
fn run(more: &[(&str, &str)], name: &str, entry: &str) -> Checked {
    let all = [
        ("L.Defs", DEFS),
        ("L.Card", CARD),
        ("L.At", "mod At (A : Type 0) where\n"),
    ];
    let map: Map<String, String> = (all.iter().chain(more))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let (entry, name) = (entry.to_string(), name.to_string());
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        check_with(&entry, &name, &mut MemoryModules(map), opts)
    })
}

/// What stopped the text, or its first error; empty if it is accepted.
fn refusal(more: &[(&str, &str)], name: &str, entry: &str) -> String {
    let c = run(more, name, entry);
    let rejected = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let first = (c.stopped.iter())
        .chain(rejected.flat_map(|d| &d.errors))
        .next();
    first.map_or(String::new(), |e| e.message.to_string())
}

#[test]
fn it_gathers_names_under_one() {
    const X: &str = "\nx : L.Defs.ℕ\nx = Bag.card Bag.empty\n";
    for accepted in [
        format!("{BAG}{X}"),
        format!("{BAG}\ninfixl 6 ◌-◌\ninfix 9 -◌\n◌-◌ : ⊥ → ⊥ → ⊥\na - b = a\n\n-◌ : ⊥ → ⊥\n- a = a\n\nx : ⊥ → ⊥\nx a = a - a\n\ny : ⊥ → ⊥\ny a = - a\n"),
        "mod Dec where\n  pub from L.Defs use zero\nmod M where\n  x : Dec ⊥ → L.Defs.ℕ\n  x _ = Dec.zero\n".into(),
        format!(
            "mod Bag where\n  pub from L.Card use card,\n    Bag-empty as empty\nfrom Bag use card\n{X}"
        ),
        format!("{BAG}\nx : L.Defs.ℕ\nx = L.Card.size Bag.empty\n"),
        // (beside the type, whose members come first; a line below may go through it)
        format!("from L.Defs use ℕ, Bag\n{BAG}{X}\ny : Bag → ℕ\ny = Bag.size\n"),
        format!("{BAG}from Bag use card\n\nx : L.Defs.ℕ\nx = card Bag.empty\n"),
        format!(
            "from L.Defs use ℕ, zero\n{BAG}\nz : Id ℕ (Bag.card Bag.empty) zero\nunfolding Bag.card Bag.empty\nz = refl\n"
        ),
        // (the file's names, its own and a block's above head its paths)
        format!("use L.Card as C\nmod Bag where\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("mod Bag where\n  use L.Card as C\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("{BAG}mod A where\n  pub from Bag use card\n\nx : L.Defs.ℕ\nx = A.card Bag.empty\n"),
        format!("mod P {{u}} (A : Type u) where\n{BAG}\nx : A → A\nx a = a\n"),
        format!(
            "mod P where\nmod P where\n  pub from L.Card use card\n{BAG}\nx : L.Defs.ℕ\nx = P.card Bag.empty\n"
        ),
    ] {
        assert_eq!(refusal(&[], "P", &accepted), "", "{accepted}");
    }
    for (refused, with) in [
        (
            format!("mod Bag where\n  from L.Card use card, Bag-empty as empty\n{X}"),
            "has no `card`",
        ),
        (
            format!("{BAG}use L.Defs\n"),
            "stands at the top of its file",
        ),
        (format!("{BAG}mod Kid\n"), "stands at the top of its file"),
        (format!("use L.Card as Bag\n{BAG}"), "is already a name"),
        (
            "mod B where\n  pub use L.Card\n".into(),
            "by the header alone",
        ),
        ("mod B where\n  use L.At ..\n".into(), "cannot bring syntax"),
        (
            "mod B where\n  from L use syntax ⟦◌⟧\n".into(),
            "cannot bring syntax",
        ),
    ] {
        let why = refusal(&[], "P", &refused);
        assert!(!why.is_empty() && why.contains(with), "{refused}: {why}");
    }
}

#[test]
fn others_reach_it_through_its_parent() {
    let public = format!("pub from L.Defs use ℕ, Bag\npub {BAG}");
    let (shown, private) = ([("L.P", &*public)], [("L.P", BAG)]);
    let terms = "\nx : L.Defs.ℕ\nx = L.P.Bag.card L.P.Bag.empty\n";
    let lines = "use L.P.Bag as B\nfrom L.P.Bag use card\n\nx : L.Defs.ℕ\nx = card B.empty\n";
    for text in [terms, lines] {
        assert_eq!(refusal(&shown, "M", text), "");
        assert_eq!(refusal(&private, "L.P.Below", text), "");
        let why = refusal(&private, "M", text);
        assert!(why.contains("private to `L.P`"), "{why}");
    }
    // (the type's members come first there too, and a glob brings the type alone)
    let member = "from L.P.Bag use size\n\nx : L.P.ℕ\nx = size L.P.Bag.empty\n";
    assert_eq!(refusal(&shown, "M", member), "");
    let globbed = |more: &str| {
        let text = format!("pub from L.P use *\n{more}\nx : ℕ\nx = Bag.size Bag.empty\n");
        refusal(&shown, "L", &text)
    };
    assert_ne!(globbed(""), "");
    assert_eq!(globbed("pub use L.P.Bag\n"), "");
}

#[test]
fn a_host_asks_it_through_the_import_of_its_file() {
    use crate::session::entry::{Entry, ImportLine};
    let public = format!("pub {BAG}");
    let all = [("L.Defs", DEFS), ("L.Card", CARD), ("L.P", &*public)];
    let mut files = MemoryModules(all.map(|(n, s)| (n.into(), s.into())).into_iter().collect());
    antt_terms::with_large_stack(move |stack| {
        let lines = [ImportLine::new("L.P", Default::default())];
        let entry = Entry::open("M", &lines, &mut files, CheckOptions::on(stack)).expect("opens");
