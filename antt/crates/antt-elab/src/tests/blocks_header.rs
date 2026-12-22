













                ..CheckOptions::on(stack)
                cache,
                session_wanted: false,
            "`Bag.size` means the member of `Bag`, not the name in the block `mod Bag … where`: to reach that, give another name in the block"
            "by the header alone",
            "cannot bring syntax",
            "from L.Defs use ℕ, zero\n{BAG}\nz : Id ℕ (Bag.card Bag.empty) zero\nunfolding Bag.card Bag.empty\nz = refl\n"
            "has no `card`",
            "mod B where\n  from L use syntax ⟦◌⟧\n".into(),
            "mod B where\n  pub use L.Card\n".into(),
            "mod Bag where\n  pub from L.Card use card,\n    Bag-empty as empty\nfrom Bag use card\n{X}"
            "mod P where\nmod P where\n  pub from L.Card use card\n{BAG}\nx : L.Defs.ℕ\nx = P.card Bag.empty\n"
            "stands at the top of its file",
            "{header}\ng : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Bag.card Bag.empty) n\ng n = ?a\n\nh : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Bag.card Bag.empty) n\nh Bag = ?b\n"
            assert_eq!((checked.accepted(), checked.not_accepted.len()), (false, 1));
            format!("mod Bag where\n  from L.Card use card, Bag-empty as empty\n{X}"),
            format!("{BAG}use L.Defs\n"),
            let checked = crate::session::check_path(&path, text, opts);
            let opts = CheckOptions {
            let text = "pub mod B where\n  pub from Prim.Axiom use lem\n";
            };
        "from A use a, b\npub mod B where\n  pub from D use x\n  pub from C use z\n  pub from C use y\nmod E where\n  use F\n"
        "from L.Card use ◌+◌\n\nx = a + b\n\nmod _ where\n  from package.L.Defs use ℕ as L\n";
        "from Uses use *\nuse Uses.Bag\n",
        "Id ℕ (Bag.card Bag.empty) n",
        "Id ℕ (L.Card.card L.Card.Bag-empty) Bag",
        "mod Dec where\n  pub from L.Defs use zero\nmod M where\n  x : Dec ⊥ → L.Defs.ℕ\n  x _ = Dec.zero\n".into(),
        "P",
        &[("P.Uses", &public)],
        (
        (
        (
        (
        ("antt-project.json", r#"{"name":"L"}"#),
        ("L.At", "mod At (A : Type 0) where\n"),
        ("L.Card", CARD),
        ("L.Defs", DEFS),
        ("mod B where\n  use L.At ..\n".into(), "cannot bring syntax"),
        ("src/Card.antt", CARD),
        ("src/Defs.antt", DEFS),
        ("src/Over.antt", over),
        ("src/P.antt", ""),
        (accepted, Vec::from_iter(anew.map(|it| it.0)).join(" "))
        (format!("use L.Card as Bag\n{BAG}"), "is already a name"),
        (format!("{BAG}mod Kid\n"), "stands at the top of its file"),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        .chain(rejected.flat_map(|d| &d.errors))
        .collect();
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .next();
        // (beside the type, whose members come first; a line below may go through it)
        // (the file's names, its own and a block's above head its paths)
        [
        ]
        assert!(!why.is_empty() && why.contains(with), "{refused}: {why}");
        assert!(plus.is_some_and(|it| it.1.is_some()), "{file}");
        assert!(why.contains("private to `L.P`"), "{why}");
        assert_eq!(refusal(&[], "P", &accepted), "", "{accepted}");
        assert_eq!(refusal(&private, "L.P.Below", text), "");
        assert_eq!(refusal(&shown, "M", text), "");
        assert_eq!(rows, [1, 0, 0]);
        check_with(&entry, &name, &mut MemoryModules(map), opts)
        for cache in [None, Some(crate::session::Cache { dir, threads: 0 })] {
        format!(
        format!(
        format!(
        format!("from L.Defs use ℕ, Bag\n{BAG}{X}\ny : Bag → ℕ\ny = Bag.size\n"),
        format!("mod Bag where\n  use L.Card as C\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("mod P {{u}} (A : Type u) where\n{BAG}\nx : A → A\nx a = a\n"),
        format!("use L.Card as C\nmod Bag where\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("{BAG}\ninfixl 6 ◌-◌\ninfix 9 -◌\n◌-◌ : ⊥ → ⊥ → ⊥\na - b = a\n\n-◌ : ⊥ → ⊥\n- a = a\n\nx : ⊥ → ⊥\nx a = a - a\n\ny : ⊥ → ⊥\ny a = - a\n"),
        format!("{BAG}\nx : L.Defs.ℕ\nx = L.Card.size Bag.empty\n"),
        format!("{BAG}from Bag use card\n\nx : L.Defs.ℕ\nx = card Bag.empty\n"),
        format!("{BAG}mod A where\n  pub from Bag use card\n\nx : L.Defs.ℕ\nx = A.card Bag.empty\n"),
        format!("{BAG}{X}"),
        formatted.expect("it parses"),
        let (accepted, modules) = roots_checked(&tree, &["Over"], true);
        let (natives, stack) = (Default::default(), antt_terms::StackBudget::UNLIMITED);
        let all = c.decls.iter().flat_map(|d| &d.goals);
        let all = crate::session::operators::of_file(&tree.path(file), text, natives, stack);
        let anew = modules.into_iter().filter(|it| !it.1);
        let c = run(more, name, &text);
        let card = crate::names::Name::read("card").expect("a name");
        let entry = Entry::open("M", &lines, &mut files, CheckOptions::on(stack)).expect("opens");
        let lines = [ImportLine::new("L.P", Default::default())];
        let opts = CheckOptions::on(stack);
        let plus = all.expect("found").into_iter().find(|it| it.0 == "◌+◌");
        let rows = ["L.P.Bag", "L.P", "L.P.Gone"].map(|it| entry.named(it, &card).len());
        let text = format!(
        let text = format!("pub from L.P use *\n{more}\nx : ℕ\nx = Bag.size Bag.empty\n");
        let why = refusal(&[], "P", &refused);
        let why = refusal(&private, "M", text);
        refusal(&shown, "L", &text)
        Vec::from_iter(all.map(|g| g.goal.as_ref().expect("a goal").glued.clone()))
        Vec::from_iter(warned.iter().map(crate::report::header_warning_text)),
        }
    "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record Bag : Type 0 where\n  pub size : ℕ\n";
    );
    );
    );
    // (the type's members come first there too, and a glob brings the type alone)
    ] {
    ] {
    ];
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(!elaborated().0);
    assert!(all.expect("found").contains(&("B.neg".to_string(), None)));
    assert!(all.is_ok(), "{all:?}");
    assert!(plus.is_some_and(|it| it.1.is_some()));
    assert_eq!(
    assert_eq!(
    assert_eq!(elaborated(), (true, "L.Over L.P".into()));
    assert_eq!(elaborated(), (true, "L.P".into()));
    assert_eq!(elaborated(), (true, String::new()));
    assert_eq!(elaborated().1, "L.Card L.Defs L.Over L.P");
    assert_eq!(globbed("pub use L.P.Bag\n"), "");
    assert_eq!(globbed[0], shown[0]);
    assert_eq!(goals(&[], "P", BAG), shown);
    assert_eq!(refusal(&shown, "M", member), "");
    assert_ne!(globbed(""), "");
    const X: &str = "\nx : L.Defs.ℕ\nx = Bag.card Bag.empty\n";
    first.map_or(String::new(), |e| e.message.to_string())
    for (refused, with) in [
    for accepted in [
    for file in ["src/P.antt", "Scratch.antt"] {
    for text in [terms, lines] {
    let (entry, name) = (entry.to_string(), name.to_string());
    let (natives, stack) = (Default::default(), antt_terms::StackBudget::UNLIMITED);
    let (path, dir) = (tree.path("src/P.antt"), tree.path("cache"));
    let (shown, private) = ([("L.P", &*public)], [("L.P", BAG)]);
    let all = [
    let all = [("L.Defs", DEFS), ("L.Card", CARD), ("L.P", &*public)];
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    let c = run(more, name, entry);
    let covered = "from L.Defs use Bag\nmod Bag where\n  pub from L.Card use size\n";
    let elaborated = || {
    let files = [
    let first = (c.stopped.iter())
    let formatted = crate::fmt::format(text, antt_terms::StackBudget::UNLIMITED);
    let globbed = goals(
    let globbed = |more: &str| {
    let goals = |more: &[(&str, &str)], name: &str, header: &str| {
    let lines = "use L.P.Bag as B\nfrom L.P.Bag use card\n\nx : L.Defs.ℕ\nx = card B.empty\n";
    let map: Map<String, String> = (all.iter().chain(more))
    let member = "from L.P.Bag use size\n\nx : L.P.ℕ\nx = size L.P.Bag.empty\n";
    let mut files = MemoryModules(all.map(|(n, s)| (n.into(), s.into())).into_iter().collect());
    let over = "use L.P.Bag\n\nx : L.Defs.ℕ\nx = Bag.card Bag.empty\n";
    let plus = "from L.Defs use ℕ\n\ninfixl 6 ◌+◌\npub ◌+◌ : ℕ → ℕ → ℕ\na + b = a\n";
    let plus = all.expect("found").into_iter().find(|it| it.0 == "◌+◌");
    let public = format!("pub from L.Defs use ℕ, Bag\npub {BAG}");
    let public = format!("pub {BAG}");
    let public = format!("pub {BAG}");
    let rejected = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let shown = [
    let terms = "\nx : L.Defs.ℕ\nx = L.P.Bag.card L.P.Bag.empty\n";
    let text =
    let text = "from A use b\nfrom A use a\n\npub  mod B   where\n     pub from D use x\n\n     pub from C use z\n     pub from C use y\nmod E where\n  use F\n";
    let text = "mod B where\n  pub neg◌ : L → L\n\nv = B.neg a\n";
    let text = "mod N where\n  pub from L.Card use ◌+◌\nfrom N use ◌+◌\n\nx = a + b\n";
    let text = "mod X where\n  mod Y where\n    pub ∥◌∥ : L → L\n  from Y use ∥◌∥\n  x = ∥ a ∥\n";
    let text = format!("pub {BAG}\nx : Type 1\nx = Type 0\n");
    let tree = tree("block-axiom");
    let tree = tree("block-cache");
    let tree = tree("inline-fixities");
    let warned = run(&[], "P", covered).header_warnings;
    let write = |text: String| std::fs::write(tree.path("src/P.antt"), text).expect("written");
    std::fs::write(tree.path("src/Card.antt"), plus).expect("written");
    Tree::new(tag, &files)
    use crate::session::entry::{Entry, ImportLine};
    write(format!("-- one more line\n{text}"));
    write(text.clone());
    write(text.replace("card, ", ""));
    write(text.replace("card, ", "size as card, "));
    }
    }
    }
    }
    })
    });
    });
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks of `use` lines in a header (docs/packaging.md §1.1).
/// A file outside the sources is read under the root's name, and still by the root's `mod` lines.
/// A project in which `L.P` is empty, and `L.Over` names what it is to pass on.
/// Checks `entry` as the module `name`, beside the two above and `more`.
/// What stopped the text, or its first error; empty if it is accepted.
const BAG: &str = "mod Bag where\n  unfoldable pub from L.Card use card, Bag-empty as empty\n";
const CARD: &str = "from L.Defs use ℕ, zero, Bag\n\nunfoldable pub card : Bag → ℕ\ncard x = x.size\n\nunfoldable pub size : Bag → ℕ\nsize x = zero\n\nunfoldable pub Bag-empty : Bag\nBag-empty = record { size = zero }\n";
const DEFS: &str =
fn a_host_asks_it_through_the_import_of_its_file() {
fn it_gathers_names_under_one() {
fn its_file_answers_for_the_axioms_that_it_passes_on() {
fn its_lines_are_imports_of_its_file() {
fn others_reach_it_through_its_parent() {
fn refusal(more: &[(&str, &str)], name: &str, entry: &str) -> String {
fn run(more: &[(&str, &str)], name: &str, entry: &str) -> Checked {
fn the_formatter_keeps_the_order_of_its_lines() {
fn the_formatter_reads_fixities_through_it() {
fn tree(tag: &str) -> Tree {
fn what_is_printed_reads_back() {
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
use super::modules::{Tree, roots_checked};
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
