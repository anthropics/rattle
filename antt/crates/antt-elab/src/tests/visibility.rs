// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Who can name what (docs/packaging.md §1): `pub`, `use` trees, `pub use`, `mod` lines and the tree,
//! fields, and one name for one thing in a module. In-memory libraries stand in for a project's.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

/// Check `entry` as the module `name` beside the modules `files`.
fn run_as(files: &[(&str, &str)], name: &str, entry: &str) -> Checked {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let (entry, name) = (entry.to_string(), name.to_string());
    antt_terms::with_large_stack(move |stack| {
        check_with(
            &entry,
            &name,
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    })
}

/// What stopped the file, or the first error of its first rejected declaration; empty if it is accepted.
fn refusal(c: &Checked) -> String {
    if let Some(e) = &c.stopped {
        return e.message.finding();
    }
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .map_or(String::new(), |e| e.message.finding())
}

#[track_caller]
fn accepted(files: &[(&str, &str)], name: &str, entry: &str) {
    let why = refusal(&run_as(files, name, entry));
    assert_eq!(why, "", "in {entry}");
}

#[track_caller]
fn refused(files: &[(&str, &str)], name: &str, entry: &str, with: &str) {
    let why = refusal(&run_as(files, name, entry));
    assert!(
        why.contains(with),
        "expected {with:?} in {why:?}\nfor {entry}"
    );
}

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nhelper : ℕ\nhelper = suc zero\n\npub two : ℕ\ntwo = suc helper\n";

/// A name is private to its module and the modules below it; `pub` opens it; a constructor goes with its type.
#[test]
fn a_name_is_private_unless_marked() {
    let lib = [("L", "pub mod Nat\n"), ("L.Nat", NAT)];
    accepted(
        &lib,
        "M",
        "from L.Nat use ℕ, suc, two\nx : ℕ\nx = suc two\n",
    );
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
        "module `L.Nat` has no `helper` that can be named from here: it is private to `L.Nat` and the modules below it",
    );
    // (qualified, the same)
    accepted(&lib, "M", "use L.Nat\nx : Nat.ℕ\nx = Nat.two\n");
    // (a line that brings items brings no qualifier: the refusal says what to write, and that is read; so is the name, once a line brings it)
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ\nx : ℕ\nx = Nat.two\n",
        "a `use` line of this file names the module `L.Nat`: write `L.Nat.two`",
    );
    accepted(&lib, "M", "from L.Nat use ℕ\nx : ℕ\nx = L.Nat.two\n");
    accepted(
        &lib,
        "M",
        "from L.Nat use ℕ\nuse L.Nat\nx : ℕ\nx = Nat.two\n",
    );
    // (only what the tables bear out: the name under which a line does bring it; the module that has the item; no line that would be
    // refused; nothing of an item that the module lacks or hides)
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ\nuse L.Nat as N\nx : ℕ\nx = Nat.two\n",
        "names the module `L.Nat`, which is brought in as `N`: write `N.two`",
    );
    let taken = refusal(&run_as(
        &lib,
        "M",
        "from L.Nat use ℕ\nNat : ℕ\nNat = L.Nat.two\nx : ℕ\nx = Nat.two\n",
    ));
    assert!(
        !taken.is_empty() && !taken.contains("add `use L.Nat`"),
        "{taken}"
    );
    for entry in [
        // (declared further down; and brought in under a name that a variable hides)
        "from L.Nat use ℕ\nx : ℕ\nx = Nat.two\nNat : ℕ\nNat = L.Nat.two\n",
        "from L.Nat use ℕ\nuse L.Nat as N\nx : ℕ → ℕ\nx N = Nat.two\n",
    ] {
        let why = refusal(&run_as(&lib, "M", entry));
        assert!(
            why.contains("write `L.Nat.two`") && !why.contains("add `use L.Nat`"),
            "{why}"
        );
    }
    let no_word = |entry: &str| {
        let why = refusal(&run_as(&lib, "M", entry));
        assert!(
            !why.is_empty() && !why.contains("names the module"),
            "{why}"
        );
    };
    no_word("from L.Nat use ℕ\nx : ℕ\nx = Nat.helper\n");
    no_word("from L.Nat use ℕ\nx : ℕ\nx = Nat.three\n");
    let two = [
        ("L", "pub mod A\npub mod B\n"),
        ("L.A", "pub mod Nat\n"),
        ("L.B", "pub mod Nat\n"),
        ("L.A.Nat", "pub data P : Type 0 where\n  a : P\n"),
        (
            "L.B.Nat",
            "pub data Q : Type 0 where\n  b : Q\n\npub b2 : Q\nb2 = b\n",
        ),
    ];
    refused(
        &two,
        "M",
        "from L.A.Nat use P\nfrom L.B.Nat use Q\nx : Q\nx = Nat.b2\n",
        "names the module `L.B.Nat`: write `L.B.Nat.b2`",
    );
    refused(
        &lib,
        "M",
        "from Prim.Axiom use Ac\nx : Type 1\nx = Axiom.Lem {0}\n",
        "names the module `Prim.Axiom`: add `use Prim.Axiom`, if `Axiom` names nothing else in this file",
    );
    refused(
        &lib,
        "M",
        "use L.Nat\nx : Nat.ℕ\nx = Nat.helper\n",
        "it is private to `L.Nat`",
    );
    // from below, every name
    let lib = [
        ("L", "pub mod Nat\n"),
        ("L.Nat", &format!("mod Sub\n{NAT}")[..]),
        ("L.Nat.Sub", ""),
    ];
    accepted(
        &lib,
        "L.Nat.Sub",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
    );
    // a sibling is not below
    refused(
        &lib,
        "L.Other",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
        "it is private to `L.Nat`",
    );
}

/// Every step of a path is tested: a `pub` name in a private module is out of reach from outside its parent.
#[test]
fn a_private_module_is_named_from_its_parent_and_below() {
    let lib = [
        ("L", "mod Nat\npub mod Open\n"),
        ("L.Nat", NAT),
        ("L.Open", ""),
    ];
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ\nx : ℕ → ℕ\nx n = n\n",
        "is private to `L` and the modules below it: to be named from `M` it wants `pub mod Nat` in `L`",
    );
    accepted(&lib, "L.Open", "from L.Nat use ℕ\nx : ℕ → ℕ\nx n = n\n");
}

/// The longest beginning of a path that the `mod` lines make a module is the module, and the rest is looked up in its
/// table. What no `mod` line names is no module.
#[test]
fn the_tree_says_which_part_of_a_path_is_the_module() {
    let lib = [
        ("L", "pub mod A\n"),
        ("L.A", "pub mod B\npub data T : Type 0 where\n  t : T\n"),
        ("L.A.B", "pub data U : Type 0 where\n  u : U\n"),
        ("L.A.C", "pub data W : Type 0 where\n  w : W\n"),
    ];
    accepted(
        &lib,
        "M",
        "from L.A use T, t, B.U, B.u\nx : T\nx = t\ny : U\ny = u\n",
    );
    accepted(
        &lib,
        "M",
        "from L use A.T, A.B.U\nx : T → U → T\nx a _ = a\n",
    );
    accepted(&lib, "M", "use L.A.B\nx : B.U\nx = B.u\n");
    refused(
        &lib,
        "M",
        "from L.A.C use W\nx : W → W\nx a = a\n",
        "module `L.A` has no `C` that can be named from here",
    );
    refused(
        &lib,
        "M",
        "from L.Z use W\nx : W → W\nx a = a\n",
        "module `L` has no `Z` that can be named from here",
    );
    refused(
        &lib,
        "M",
        "from L.A use T.Below\n",
        "`T.Below` in module `L.A` is no item that a `use` line can bring in",
    );
}

/// A `use` path may end in a constructor behind the name of its data type. Of the rows that the bare name would bring, it brings the one that
/// is that type's.
#[test]
fn a_use_line_brings_a_constructor_behind_the_name_of_its_data_type() {
    let lib = [
        ("L", "pub mod A\npub mod B\npub mod Mid\n"),
        (
            "L.A",
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
             pub data M : Type 0 where\n  z : M\n\n\
             infixr 5 ◌∷◌\n\n\
             pub data Li : Type 0 where\n  nil : Li\n  ◌∷◌ : N → Li → Li\n\n\
             pub data W : Type 0 where\n  below : W\n\n\
             data Hid : Type 0 where\n  h : Hid\n\n\
             abbrev pub keep : {A B : Type 0} → A → B → A\nkeep a b = a\n",
        ),
        ("L.B", "pub from L.A use N, keep, N.z\n"),
        ("L.Mid", "pub from L.A use N, Li\n"),
    ];
    // One constructor of the two: where no type is expected, the name is read. (The control: the bare name brings both.)
    let alone = "x : N\nx = keep z z\n";
    accepted(&lib, "P", &format!("from L.A use N, keep, N.z\n{alone}"));
    refused(
        &lib,
        "P",
        &format!("from L.A use N, keep, z\n{alone}"),
        "several data types",
    );
    // It is passed on like any row, and alone.
    accepted(&lib, "P", &format!("from L.B use N, keep, z\n{alone}"));
    // The other ways of writing the path, a new name, a pattern.
    accepted(
        &lib,
        "P",
        "from L.A use N\nfrom L.A.N use z, s\nx : N\nx = s z\n",
    );
    accepted(
        &lib,
        "P",
        "from L.A use N\nfrom L.A.N use z\nx : N\nx = z\n",
    );
    accepted(
        &lib,
        "P",
        "from L.A use N, N.z as o, N.s\nf : N → N\nf o = o\nf (s k) = k\n",
    );
    // It is the table's own row, so an operator has its fixity.
    accepted(
        &lib,
        "P",
        "from L.A use Li, N.z, Li.nil, Li.◌∷◌\nx : Li\nx = z ∷ z ∷ nil\n",
    );
    // No derived definition is an item, so a constructor that is spelled like one is meant here, though not in a term.
    accepted(&lib, "P", "from L.A use W, W.below\nx : W\nx = below\n");
    // What is refused, each for its own reason.
    let no_item = "is no item that a `use` line can bring in";
    for (line, why) in [
        (
            "from L.A use W.Below",
            "`W.Below` in module `L.A` {}: it is a name for a definition that antt derives wherever it is written",
        ),
        (
            "from L.A use N.nope",
            "`N.nope` in module `L.A` {}: data type `N` has no constructor `nope`",
        ),
        (
            "from L.A use M.s",
            "`M.s` in module `L.A` {}: data type `M` has no constructor `s`",
        ),
        // (a module that passes the type on alone has no row for the constructor)
        (
            "from L.Mid use Li.◌∷◌",
            "`Li.◌∷◌` in module `L.Mid` {}: `Li` has a constructor `◌∷◌`, but this module does not pass it on under that name. Bring `Li` in and write `Li.◌∷◌` where it is used",
        ),
        (
            "from L.A use Hid.h",
            "module `L.A` has no `Hid` that can be named from here",
        ),
    ] {
        refused(&lib, "P", &format!("{line}\n"), &why.replace("{}", no_item));
    }
}

/// `pub use` passes a name on, under the name that it has here; a plain `use` passes it to the modules below alone; what
/// is not `pub` cannot be passed on.
#[test]
fn pub_use_passes_a_name_on() {
    let lib = [
        (
            "L",
            "pub mod Nat\nmod Inner\npub from L.Nat use ℕ, two as deux\nfrom L.Nat use suc\npub use L.Nat as N\n",
        ),
        ("L.Nat", NAT),
        ("L.Inner", ""),
    ];
    accepted(&lib, "M", "from L use ℕ, deux\nx : ℕ\nx = deux\n");
    accepted(&lib, "M", "from L.N use ℕ, two\nx : ℕ\nx = two\n");
    accepted(&lib, "M", "use L.N\nx : N.ℕ\nx = N.two\n");
    refused(
        &lib,
        "M",
        "from L use ℕ, suc\nx : ℕ → ℕ\nx = suc\n",
        "it is private to `L`",
    );
    accepted(&lib, "L.Inner", "from L use ℕ, suc\nx : ℕ → ℕ\nx = suc\n");
    let lib = [
        ("L", "pub mod Nat\n"),
        ("L.Nat", &format!("mod Sub\n{NAT}")[..]),
        ("L.Nat.Sub", ""),
    ];
    refused(
        &lib,
        "L.Nat.Sub",
        "pub from L.Nat use helper\n",
        "`helper` is private to `L.Nat` and the modules below it, so `pub use` cannot pass it on",
    );
}

/// `pub use` passes on no module whose `mod` line is not `pub`, and whoever goes through a row that denotes a module sees
/// that module from outside, though the file that wrote the row stands below it.
#[test]
fn a_private_module_is_not_reached_through_a_row() {
    let inner = ("L.Internal", "pub data S : Type 0 where\n  s : S\n");
    let lib = [
        ("L", "mod Internal\npub mod Open\n"),
        inner,
        ("L.Open", "pub use L.Internal as I\n"),
    ];
    refused(
        &lib,
        "M",
        "from L.Open.I use S, s\nx : S\nx = s\n",
        "module `L.Internal` is private to `L` and the modules below it, so `pub use` cannot pass it on",
    );
    let lib = [("L", "mod Internal\npub use L.Internal as I\n"), inner];
    refused(
        &lib,
        "M",
        "from L use I\nx : I.S\nx = I.s\n",
        "so `pub use` cannot pass it on",
    );
    // (a `pub` item of a private module can be passed on: the private module is only where it lives)
    let lib = [("L", "mod Internal\npub from L.Internal use S, s\n"), inner];
    accepted(&lib, "M", "from L use S, s\nx : S\nx = s\n");
    let lib = [
        ("L", "mod Internal\npub mod F\n"),
        inner,
        ("L.F", "use L.Internal\npub mod Sub\n"),
        ("L.F.Sub", "pub use L.F as G\n"),
    ];
    refused(
        &lib,
        "M",
        "from L.F.Sub.G.Internal use S\n",
        "it is private to `L.F`",
    );
}

/// A module has one thing under one name.
#[test]
fn two_rows_of_one_spelling_are_refused() {
    let lib = [
        ("L", "pub mod Nat\npub mod Two\n"),
        ("L.Nat", NAT),
        ("L.Two", "pub data two : Type 0 where\n"),
    ];
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, two\ntwo : ℕ\ntwo = two\n",
        "`two` is already a name of this module (a `use` line brings it)",
    );
    refused(
        &lib,
        "M",
        "from L.Nat use two\nfrom L.Two use two\n",
        "`two` is already brought in and names something else",
    );
    accepted(
        &lib,
        "M",
        "from L.Nat use two\nfrom L.Two use two as deux\n",
    );
    refused(
        &lib,
        "M",
        "use L.Nat\nNat : Type 1\nNat = Type 0\n",
        "`Nat` is already a name of this module",
    );
    // (a `where` function and a local are no rows)
    accepted(&lib, "M", "from L.Nat use ℕ, two\nx : ℕ → ℕ\nx two = two\n");
    // what the prelude brings unasked can be hidden
    accepted(&lib, "M", "tt : Type 1\ntt = Type 0\n");
    // constructors share a name however they came, and the type chooses; a constructor and a definition do not
    accepted(
        &lib,
        "M",
        "from L.Nat use ℕ, zero, suc\n\nabove : ℕ\nabove = suc zero\n\ndata Fin : ℕ → Type 0 where\n  zero : {n : ℕ} → Fin (suc n)\n  suc : {n : ℕ} → Fin n → Fin (suc n)\n\n\
         one : Fin (suc (suc zero))\none = suc zero\n\nto : {n : ℕ} → Fin n → ℕ\nto zero = zero\nto (suc k) = suc (to k)\n",
    );
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, two\ndata B : Type 0 where\n  two : B\n",
        "`two` is already a name of this module (a `use` line brings it)",
    );
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, zero\nzero : ℕ\nzero = ℕ.zero\n",
        "`zero` is already a name of this module (a `use` line brings it)",
    );
    // in other modules the name means those that the module declares; an operator has one fixity
    let list =
        "infixr 5 ◌∷◌\npub data List : Type 0 where\n  [] : List\n  ◌∷◌ : List → List → List\n";
    let all = |marks: &str, fixity: &str| {
        format!(
            "{marks}from L use List, [], ◌∷◌\n\n{fixity}pub data All : List → Type 0 where\n  [] : All []\n  ◌∷◌ : {{x xs : List}} → All x → All xs → All (x ∷ xs)\n"
        )
    };
    let user = "from L use List\nfrom A use All, [], ◌∷◌\n\nx : All (List.[] List.∷ List.[])\nx = [] ∷ []\n";
    accepted(&[("L", list)], "A", &all("", "infixr 5 ◌∷◌\n"));
    // (another fixity is refused at its line alone)
    let other = run_as(&[("L", list)], "A", &all("", "infixl 5 ◌∷◌\n"));
    assert!(
        other
            .decls
            .iter()
            .any(|d| d.name == "All" && d.errors.is_empty())
    );
    refused(
        &[("L", list)],
        "A",
        &all("", "infixl 5 ◌∷◌\n"),
        "brings a constructor `◌∷◌` with `infixr 5`",
    );
    // (so too in a block; where none is brought, the file gives it)
    let bare = list.replace("infixr 5 ◌∷◌\n", "");
    for (block, by) in [
        ("mutual", "  "),
        ("mod _ where", "  "),
        ("mod A {ℓ} where", ""),
    ] {
        let text = |line: &str| {
            format!(
                "from L use List, ◌∷◌\n\n{block}\n{by}{line} 5 ◌∷◌\n{by}data T : Type 0 where\n{by}  ◌∷◌ : T → T → T\n"
            )
        };
        accepted(&[("L", list)], "A", &text("infixr"));
        refused(&[("L", list)], "A", &text("infixl"), "share a fixity");
        accepted(&[("L", &bare)], "A", &text("infixr"));
    }
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, zero\nuse L.Two as zero\n\ndata B : Type 0 where\n  zero : B\n",
        "(a `use` line brings a module under it)",
    );
    refused(
        &lib,
        "M",
        "pub from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : B\n",
        "(a `pub` line passes it on)",
    );
    // (the module's own path names what it declares)
    refused(
        &lib,
        "M",
        "from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : B\n\ny : ℕ\ny = M.zero\n",
        "is not a constructor of `ℕ`",
    );
    // (the brought one serves beside a type that is refused)
    let c = run_as(
        &lib,
        "M",
        "from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : nope\n\ny : ℕ\ny = zero\n",
    );
    assert!((c.decls.iter()).any(|d| d.name == "y" && d.errors.is_empty()));
    refused(
        &[("L", list)],
        "A",
        &all("pub ", ""),
        "write `[] as …` on that line",
    );
    let own = user.replace("List.[] List.∷ List.[]", "List.◌∷◌ List.[] List.[]");
    accepted(&[("L", list), ("A", &all("", ""))], "M", &own);
    let theirs = "from L use List\nfrom A use []\n\nx : List\nx = []\n";
    for reader in ["M", "A.Below"] {
        refused(
            &[("L", list), ("A", &all("", ""))],
            reader,
            theirs,
            "is not a constructor of `List`",
        );
    }
    accepted(
        &lib,
        "M",
        "from L.Nat use ℕ, zero as z\ndata B : Type 0 where\n  zero : B\n",
    );
    accepted(
        &lib,
        "M",
        "data A : Type 0 where\n  zero : A\ndata B : Type 0 where\n  zero : B\n",
    );
}

/// `mod` lines: a child's name is a row; a child with no text is refused.
#[test]
fn mod_lines() {
    let lib = [("M.Sub", "")];
    accepted(&lib, "M", "mod Sub\n");
    refused(
        &lib,
        "M",
        "mod Sub\nmod Sub\n",
        "`mod Sub` is written twice",
    );
    // (a module's name has no holes, so `a_b` and `a_b` are one name there)
    let under = [("M.a_b", "")];
    accepted(&under, "M", "mod a_b\n");
    refused(
        &under,
        "M",
        "mod a_b\nmod a_b\n",
        "`mod a_b` is written twice",
    );
    // (so too a row that denotes a module, also one whose name is no operator's and is read as one atom)
    let rows = [
        ("L", "pub mod Arch\npub use L.Arch.x86_64\n"),
        ("L.Arch", "pub mod x86_64\n"),
        ("L.Arch.x86_64", "pub data N : Type 0 where\n  z : N\n"),
    ];
    accepted(&rows, "M", "from L.x86_64 use N\n");
    accepted(&rows, "M", "from L.x86_64 use N\n");
    accepted(
        &rows,
        "M",
        "use L.x86_64\nabbrev t : Type 0\nt = x86_64.N\n",
    );
    refused(&lib, "M", "mod Gone\n", "module `M.Gone`: not found");
    // a child that is declared and cannot be had is the module that a path through it is told of
    let gone = [("L", "pub mod Raw\n")];
    refused(
        &gone,
        "M",
        "from L.Raw use m\n",
        "module `L.Raw`: not found",
    );
    refused(
        &lib,
        "M",
        "mod Sub\ndata Sub : Type 0 where\n",
        "`Sub` is already a name of this module (a `mod` line declares a child module of that name)",
    );
}

/// `mod` is read wherever `module` is; a file's own line has the file's name.
#[test]
fn mod_for_module() {
    let pow = "mod Pow {u} (A : Type u) where\n\nmod _ (a : A) where\n  pub it : A\n  it = a\n";
    let lib = [("L", "pub mod Pow\n"), ("L.Pow", pow)];
    accepted(&lib, "M", "from L.Pow ⊥ use it\n\nx : ⊥ → ⊥\nx = it\n");
    accepted(&[], "L", "mod L where\n");
    accepted(&[], "L.data", "mod «data» where\n");
    accepted(&[], "L.a_b", "mod «a_b» where\n");
    refused(&[], "L.Pow", "mod Other where\n", "write `mod Pow … where`");
}

/// A child may be brought under its own name by a `use` line of its parent, above its `mod` line or below.
#[test]
fn the_order_of_a_mod_line_and_a_use_line_of_the_child_decides_nothing() {
    let lib = [
        ("L", "pub mod P\n"),
        ("L.P.S", "pub data T : Type 0 where\n  t : T\n"),
    ];
    for header in ["mod S\nuse L.P.S\n", "use L.P.S\nmod S\n"] {
        accepted(&lib, "L.P", &format!("{header}x : S.T\nx = S.t\n"));
    }
}

/// The same thing brought twice is one row, with the marks of both lines. Syntax is not passed on.
#[test]
fn a_row_brought_twice_has_the_marks_of_both_lines() {
    let lib = [
        (
            "L",
            "pub mod Nat\nfrom L.Nat use two\npub from L.Nat use two\nuse L.Nat\npub use L.Nat\n",
        ),
        ("L.Nat", NAT),
    ];
    accepted(&lib, "M", "from L use two, Nat.ℕ\nx : ℕ\nx = two\n");
    // (so too a module that comes by a row of another module's table, whichever line stands first)
    for lines in [
        "use L.Way.N\npub use L.Way.N\n",
        "pub use L.Way.N\nuse L.Way.N\n",
    ] {
        let by_a_row = [
            ("L", &format!("pub mod Nat\npub mod Way\n{lines}")[..]),
            ("L.Nat", NAT),
            ("L.Way", "pub use L.Nat as N\n"),
        ];
        accepted(&by_a_row, "M", "from L.N use ℕ, two\nx : ℕ\nx = two\n");
    }
    refused(
        &lib,
        "M",
        "pub from L use syntax ⟦◌⟧\n",
        "syntax is not passed on",
    );
    // with no plug-in for it, the module that is named is all that stands round the leaf, on whichever side of the other leaves it is written
    // (the first leaf's refusal is the one that is looked at)
    for (group, why) in [
        (
            "syntax ⟦◌⟧, function",
            "this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Rattle` here",
        ),
        (
            "function, syntax ⟦◌⟧",
            "not found (no module `Rattle.hello.copy_in` in this library)",
        ),
    ] {
        refused(
            &lib,
            "M",
            &format!("from Rattle.hello.copy_in use {group}\n"),
            &format!("module `Rattle.hello.copy_in`: {why}"),
        );
    }
    // (the control: with no marked leaf the path's module is not known to be `Rattle.hello.copy_in`)
    let unmarked = refusal(&run_as(
        &lib,
        "M",
        "from Rattle.hello.copy_in use function\n",
    ));
    assert!(
        !unmarked.contains("module `Rattle.hello.copy_in`"),
        "{unmarked}"
    );
}

/// A term goes through a row that denotes a module, and on through that module's rows.
#[test]
fn a_term_goes_through_module_rows() {
    let lib = [("L", "pub mod Nat\npub use L.Nat as N\n"), ("L.Nat", NAT)];
    accepted(&lib, "M", "use L\nx : L.N.ℕ\nx = L.N.two\n");
    refused(
        &lib,
        "M",
        "use L\nx : L.N.ℕ\nx = L.N.helper\n",
        "it is private to `L.Nat`",
    );
}

/// A parent and its child cannot use each other.
#[test]
fn a_cycle_is_refused() {
    let lib = [
        ("L", "pub mod A\npub from L.A use T\n"),
        ("L.A", "from L use T\npub data T : Type 0 where\n"),
    ];
    refused(&lib, "M", "from L use T\n", "import cycle: L → L.A → L");
}

const PAIR: &str = "pub record P : Type 1 where\n  pub fst : Type 0\n  snd : Type 0\n\npub mk : Type 0 → P\nmk A = record { fst = A; snd = A }\n";

/// A field that `..` leaves out is told as that where a refusal shows it, and a proposed clause names no private one.
#[test]
fn a_refusal_under_a_rest_names_no_private_field_to_write() {
    let lib = format!(
        "{NAT}\npub record H : Type 0 where\n  pub a : ℕ\n  secret : ℕ\n\nabbrev pub peek : H → ℕ\npeek h = h.secret\n\npub data F : ℕ → Type 0 where\n  e : (n : ℕ) → F n\n\npub data E : Type 0 where\n\npub record K : Type 0 where\n  pub n : ℕ\n  none : E\n"
    );
    for (clause, told) in [
        (
            "ℕ\nf record { .. } (e zero) = zero",
            "the case `f record { .. } (e (suc _))`",
        ),
        (
            "F h.a\nf record { a = x; .. } w = w",
            "it is a field that `..` leaves out of the pattern at 3:3",
        ),
    ] {
        let text = format!(
            "from L use ℕ, zero, suc, H, peek, F, e\nf : (h : H) → F (peek h) → {clause}\n"
        );
        refused(&[("L", &lib)], "M", &text, told);
    }
    let text = "from L use ℕ, zero, suc, K\nf : K → ℕ\nf record { n = suc m; .. } = m\n";
    let c = run_as(&[("L", &lib)], "M", text);
    let advice = (c.decls.iter().find_map(|d| d.errors.first()?.advice())).expect("advice");
    assert!(
        advice.contains("`f record { n = zero; .. } = …`"),
        "{advice}"
    );
}

/// What the elaborator finds of a private field, as data: the record by its whole name, which no sentence prints, and the fields.
#[test]
fn what_is_found_of_a_private_field_names_the_record_and_the_fields() {
    use crate::matter::{Matter, scope::Finding};
    let lib = [("L", PAIR)];
    let found = |entry: &str| -> Finding {
        let c = run_as(&lib, "M", entry);
        let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
        match e.message.matter() {
            Some(Matter::Scope(finding)) => (**finding).clone(),
            _ => panic!("{}", e.words()),
        }
    };
    let spelled = |items: &[crate::matter::NamedItem]| -> Vec<String> {
        items
            .iter()
            .map(|item| item.spelled().to_string())
            .collect()
    };
    let Finding::PrivateField {
        field,
        record,
        module,
    } = found("from L use P\nf : P → Type 0\nf p = p.snd\n")
    else {
        panic!("another finding")
    };
    assert_eq!(
        (field.spelled(), record.spelled(), record.whole()),
        ("snd", "P", Some("L.P"))
    );
    assert!(module.is_none());
    let Finding::RecordValueWithPrivateFields { record, private } =
        found("from L use P\nf : Type 0 → P\nf A = record { fst = A; snd = A }\n")
    else {
        panic!("another finding")
    };
    assert_eq!(
        (record.whole(), spelled(&private)),
        (Some("L.P"), vec!["snd".to_string()])
    );
    for clause in [
        "f = λ record { fst = a }. a",
        "f record { fst = a; snd = _ } = a",
    ] {
        let Finding::PatternOfARecordWithPrivateFields { record, private } =
            found(&format!("from L use P\nf : P → Type 0\n{clause}\n"))
        else {
            panic!("another finding")
        };
        assert_eq!(
            (record.whole(), spelled(&private)),
            (Some("L.P"), vec!["snd".to_string()])
        );
    }
}

/// A record's fields are marked one by one. Outside the record's module and those below it a private field cannot be
/// projected, named or opened, and no value of the record can be made.
#[test]
fn a_field_is_private_unless_marked() {
    let lib = [("L", &format!("mod Sub\n{PAIR}")[..]), ("L.Sub", "")];
    accepted(&lib, "M", "from L use P\nf : P → Type 0\nf p = p.fst\n");
    refused(
        &lib,
        "M",
        "from L use P\nf : P → Type 0\nf p = p.snd\n",
        "the field `snd` of record `P` is private",
    );
    refused(
        &lib,
        "M",
        "from L use P\nf : P → Type 0\nf = P.snd\n",
        "the field `snd` of record `P` is private",
    );
    refused(
        &lib,
        "M",
        "from L use P\nmod _ (p : P) where\n  open p use snd\n  f : Type 0\n  f = snd\n",
        "the field `snd` of record `P` is private",
    );
    refused(
        &lib,
        "M",
        "from L use P\nf : Type 0 → P\nf A = record { fst = A; snd = A }\n",
        "no value of record `P` can be made here with `record { … }`: its field(s) `snd` are private",
    );
    // nor is one taken apart by a record's pattern, which names every field: whether it names the private one, blanks it or leaves it out
    for fields in ["fst = a; snd = b", "fst = a; snd = _", "fst = a"] {
        refused(
            &lib,
            "M",
            &format!("from L use P\nf : P → Type 0\nf = λ record {{ {fields} }}. a\n"),
            "names every field, and the field(s) `snd` of record `P` are private",
        );
    }
    // (with `..` it leaves the private one out, and still cannot name it)
    let with_a_rest = |fields: &str| {
        format!("from L use P\nf : P → Type 0\nf = λ record {{ {fields}; .. }}. a\n")
    };
    accepted(&lib, "M", &with_a_rest("fst = a"));
    for fields in ["snd = a", "fst = a; snd = _"] {
        let private = "the field `snd` of record `P` is private";
        refused(&lib, "M", &with_a_rest(fields), private);
    }
    // (and so in a clause)
    let clause =
        |fields: &str| format!("from L use P\nf : P → Type 0\nf record {{ {fields} }} = a\n");
    accepted(&lib, "M", &clause("fst = a; .."));
    for (fields, told) in [
        (
            "fst = a; snd = _",
            "names every field, and the field(s) `snd`",
        ),
        (
            "fst = a; snd = _; ..",
            "the field `snd` of record `P` is private",
        ),
    ] {
        refused(&lib, "M", &clause(fields), told);
    }
    for (term, told) in [
        (
            "λ p. record { fst = ⊥; .. }",
            "stands only in a record's pattern",
        ),
        (
            "λ p. record p { fst = ⊥; .. }",
            "stands only at the end of a record's pattern",
        ),
        (
            "λ record { ..; fst = a }. a",
            "stands only at the end of a record's pattern",
        ),
        (
            "λ (a, ..). a",
            "stands only at the end of a record's pattern",
        ),
        (
            "λ record { fst = a .. }. a",
            "stands only at the end of a record's pattern",
        ),
        ("λ p. record { fst = ⊥; ..p }", "write `record r { x = a }`"),
        ("λ record { nope = a; .. }. a", "has no field `nope`"),
    ] {
        refused(
            &lib,
            "M",
            &format!("from L use P\nf : P → P\nf = {term}\n"),
            told,
        );
    }
    let outside = "from L use P\nf : P → Type 0\nf = λ record { fst = a; snd = b }. a\n";
    let c = run_as(&lib, "M", outside);
    let kind = (c.decls.iter().find_map(|d| d.errors.first())).map(|e| e.kind.name());
    assert_eq!(kind.as_deref(), Some("Scope"));
    // (from a module below the record's it is)
    accepted(
        &lib,
        "L.Sub",
        "from L use P\nf : P → Type 0\nf = λ record { fst = a; snd = b }. b\n",
    );
    // a path may end in a field: the projection function comes under the field's name
    accepted(
        &lib,
        "M",
        "from L use P, P.fst as first\nf : P → Type 0\nf = first\n",
    );
    refused(
        &lib,
        "M",
        "from L use P.snd\n",
        "the field `snd` of record `P` is private",
    );
    // the field is what comes, though the record's module has a row of the field's name that denotes a module
    let a_module_of_that_name = [
        ("K", "pub data T : Type 0 where\n  t : T\n"),
        ("L", &format!("pub use K as fst\n{PAIR}")[..]),
    ];
    accepted(
        &a_module_of_that_name,
        "M",
        "from L use P, P.fst\nf : P → Type 0\nf = fst\n",
    );
    // (and by its own name the row still brings the module)
    accepted(
        &a_module_of_that_name,
        "M",
        "use L.fst\nx : fst.T\nx = fst.t\n",
    );
    // (So a text that named the field and leaned on the module is refused. The two share the name where both are brought, in either order: the bare name is the
    // field's projection, and before a dot the module answers.)
    refused(
        &a_module_of_that_name,
        "M",
        "from L use P.fst\nx : fst.T\nx = fst.t\n",
        "`.T` projects from a record, but this has type `L.P → Type 0`",
    );
    for header in [
        "use K as fst\nfrom L use P, P.fst",
        "from L use P, P.fst\nuse L.fst",
        "use L.fst\nfrom L use P, P.fst",
    ] {
        accepted(
            &a_module_of_that_name,
            "M",
            &format!("{header}\nf : P → Type 0\nf = fst\nx : fst.T\nx = fst.t\n"),
        );
    }
    // from below, by whatever road the record came
    let by_a_road = [
        ("L", &format!("mod Sub\npub mod Re\n{PAIR}")[..]),
        ("L.Sub", ""),
        ("L.Re", "pub from L use P\n"),
    ];
    accepted(
        &by_a_road,
        "L.Sub",
        "from L.Re use P\nf : P → Type 0\nf = P.snd\ng : P → Type 0\ng p = p.snd\n",
    );
    accepted(
        &lib,
        "L.Sub",
        "from L use P\nf : P → Type 0\nf p = p.snd\ng : Type 0 → P\ng A = record { fst = A; snd = A }\n",
    );
}

/// Outside a record's module an honest text over a value that the module shows is admitted.
/// `former` is an `abbrev pub` over a record with a private field, so what antt makes of a type that names `former n` can hold the
/// value written out. Privacy is about the names that a text writes, and these texts write none that is hidden.
#[test]
fn an_honest_text_over_a_value_that_its_module_shows_is_admitted() {
    let lib = [(
        "L",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
         pub record Tagged : Type 0 where\n  pub a : N\n  tag : N\n\n\
         abbrev pub former : N → Tagged\nformer n = record { a = n; tag = z }\n",
    )];
    let held = "from L use N, z, Tagged, former\ndata H : Tagged → Type 0 where\n  h : (y : Tagged) → H y\n";
    for text in [
        // a match on a family that `former n` indexes
        "from L use N, Tagged, former\ndata I : Tagged → Type 0 where\n  i : (n : N) → I (former n)\n\
         f : (n : N) → I (former n) → N\nf n (i m) = m\n"
            .to_string(),
        // `rw` in the goal and at a hypothesis, and `simp`, each with a path between two numbers
        format!(
            "{held}t : (n m : N) → Path N n m → H (former n) → H (former m)\nt n m e x = rw (← e) x\n"
        ),
        format!(
            "{held}t : (n m : N) → Path N n m → H (former n) → H (former m)\nt n m e x = rw e at x\n"
        ),
        format!(
            "{held}t : (n : N) → Path N n z → H (former z) → H (former n)\nt n e x = simp e x\n"
        ),
    ] {
        // (every declaration admitted: this file's `refusal` sees no blank that stays open)
        let c = run_as(&lib, "M", &text);
        assert!(c.accepted(), "{:?} in {text}", refusal(&c));
    }
}

/// Where the words stand.
#[test]
fn where_the_words_stand() {
    let none: [(&str, &str); 0] = [];
    let lib = [("L", "pub data T : Type 0 where\n  t : T\n")];
    refused(
        &lib,
        "M",
        "x : Type 1\nx = Type 0\nfrom L use T\n",
        "a `from` line stands at the top of its file",
    );
    refused(
        &lib,
        "M",
        "x : Type 1\nx = Type 0\nuse L.T\n",
        "a `use` line stands at the top of its file",
    );
    refused(
        &lib,
        "M",
        "mod _ (A : Type 0) where\n  use L.T\n",
        "a `use` line stands at the top of its file",
    );
    refused(
        &lib,
        "M",
        "x : Type 1\nx = Type 0\nmod Sub\n",
        "a `mod` line stands at the top of its file",
    );
    for loose in ["use L. {T}\n", "use L .{T}\n", "use L.\n  {T}\n"] {
        refused(
            &lib,
            "M",
            loose,
            "a group follows its path with no space round the dot",
        );
    }
    // (in a module that another needs, too: the header read by itself and the parsed text agree that it is refused)
    let loose = [
        ("L", "pub mod A\npub mod B\n"),
        ("L.B", "pub data T : Type 0 where\n"),
        ("L.A", "use L.B. {T}\n"),
    ];
    refused(
        &loose,
        "M",
        "use L.A\n",
        "a group follows its path with no space round the dot",
    );
    refused(&lib, "M", "from L use in\n", "«in»");
    refused(&none, "M", "mod data\n", "«data»");
    // (and after a mark, which nearly every declaration of a library begins with)
    refused(&none, "M", "pub let : Type 1\nlet = Type 0\n", "«let»");
    // (`unfold` is kept for a form that is to come, so that the texts are rewritten once)
    refused(
        &none,
        "M",
        "unfold : Type 1\nunfold = Type 0\n",
        "it opens the form `unfold f in e`",
    );
    accepted(&none, "M", "«unfold» : Type 1\n«unfold» = Type 0\n");
    refused(
        &none,
        "M",
        "unfoldable abbrev pub use : Type 1\nuse = Type 0\n",
        "«use»",
    );
    // (so too where the line is a parent's, whose header is read by itself)
    let parent = [("L", "pub mod com\n"), ("L.V", "")];
    refused(&parent, "M", "use L.V\n", "«com»");
    refused(
        &none,
        "M",
        "pub pub x : Type 1\nx = Type 0\n",
        "`pub` is written once",
    );
    refused(
        &none,
        "M",
        "pub unfoldable x : Type 1\nx = Type 0\n",
        "the marks are written in the order `pattern unfoldable abbrev pub`",
    );
    accepted(&none, "M", "unfoldable pub x : Type 1\nx = Type 0\n");
    refused(
        &none,
        "M",
        "unfoldable pub data T : Type 0 where\n",
        "only a definition has a body",
    );
    refused(
        &none,
        "M",
        "pub mutual\n  x : Type 1\n  x = Type 0\n",
        "block takes no `pub`",
    );
    refused(
        &none,
        "M",
        "pub mod _ (A : Type 0) where\n  x : Type 1\n  x = Type 0\n",
        "block takes no `pub`",
    );
    refused(
        &none,
        "M",
        "x : Type 1\npub x = Type 0\n",
        "`pub` goes on a signature (`pub x : …`, once, above the clauses), not on a clause",
    );
    refused(
        &none,
        "M",
        "use : Type 1\nuse = Type 0\n",
        "`use` is a reserved word",
    );
    accepted(&none, "M", "«use» : Type 1\n«use» = Type 0\n");
}

/// The formatter on header lines: one space between words; a list stands on one line if it fits, and goes on below if not, with no
/// trailing comma: names are filled, and each path has a line; the lines of the header stay together. What it gives is a fixed point
/// and brings the same names.
#[test]
fn the_formatter_on_header_lines() {
    let stack = antt_terms::StackBudget::UNLIMITED;
    for (src, want) in [
        ("use   A.B\n", "use A.B\n"),
        (
            "mod  E  (x : T)  where\nuse F\n",
            "mod E (x : T) where\nuse F\n",
        ),
        ("use A.B   as  C\n", "use A.B as C\n"),
        ("from A use   x ,y  as z \n", "from A use x, y as z\n"),
        (
            "from A use x, B.y,B.z, w\n",
            "from A use w, x\nfrom A.B use y, z\n",
        ),
        ("from A use x,\n  y\n", "from A use x, y\n"),
        (
            "from A use\n  x,\n  B.y, B.z,\n",
            "from A use x\nfrom A.B use y, z\n",
        ),
        (
            "from A use x, B.a_name_of_thirty_characters_00, B.a_name_of_thirty_characters_01, B.a_name_of_thirty_characters_02 as y, B.z\n",
            "from A use x\nfrom A.B use\n    a_name_of_thirty_characters_00, a_name_of_thirty_characters_01,\n    a_name_of_thirty_characters_02 as y, z\n",
        ),
        ("from A use -x, y!\n", "from A use -x, y!\n"),
        (
            "from A use x, -- one\n  y\n",
            "from A use\n    x,  -- one\n    y\n",
        ),
        (
            "unfoldable   pub  from A use x\npub   mod B\nmod  C\n",
            "unfoldable pub from A use x\npub mod B\nmod C\n",
        ),
        (
            "use A\n\n\nuse B\nx : Type 1\nx = Type 0\n",
            "use A\nuse B\n\nx : Type 1\nx = Type 0\n",
        ),
        (
            "unfoldable  abbrev   pub x : Type 1\nx = Type 0\n",
            "unfoldable abbrev pub x : Type 1\nx = Type 0\n",
        ),
        (
            "pub record R : Type 1 where\n  pub   f : Type 0\n  g : Type 0\n",
            "pub record R : Type 1 where\n  pub f : Type 0\n  g : Type 0\n",
        ),
    ] {
        let out =
            crate::fmt::format(src, stack).unwrap_or_else(|e| panic!("{src:?}: {}", e.render(src)));
        assert_eq!(out, want, "{src:?}");
        assert_eq!(
            crate::fmt::format(&out, stack).as_deref(),
            Ok(want),
            "a fixed point: {src:?}"
        );
        let tree = |text: &str| {
            let (toks, cst) = crate::parse_file(text, stack).expect("parses");
            super::sexp::file_so(text, &toks, &cst, true)
        };
        assert_eq!(tree(src), tree(&out), "{src:?}");
    }
}

/// The tree of a `use` line that a host's own text holds ([`crate::plugin::use_tree_at`]) is laid out as a file's is behind its `use`, if that is flat and sorted.
#[test]
fn a_hosts_use_tree_is_laid_out() {
    let stack = antt_terms::StackBudget::UNLIMITED;
    for tree in [
        "M.N   as  Y",
        "M.{ a ,b  as c }",
        "M.{a,\n b}",
        "package.lib.M.{ x }",
        "package.lib.M",
        "M.*",
        "M.{ -- why\n a, b }",
        "{- c -} package.lib.M",
        "{- c -} M.{a}",
        "M.{a {- } ; ) -}, b}",
    ] {
        let src = format!("ghost use {tree};");
        let at = crate::span::Span::new(10, 10 + tree.len());
        let place = crate::fmt::Place {
            column: 4,
            indent: 0,
        };
        let out = crate::fmt::format_use_tree(&src, at, place, crate::fmt::WIDTH, stack)
            .map_err(|e| e.message.to_string())
            .expect(tree);
        let file = crate::fmt::format(&format!("use {tree}\n"), stack).expect(tree);
        assert_eq!(format!("use {out}\n"), file, "{tree:?}");
        // laid out again it does not change
        let again = format!("ghost use {out};");
        let at = crate::span::Span::new(10, 10 + out.len());
        let twice = crate::fmt::format_use_tree(&again, at, place, crate::fmt::WIDTH, stack)
            .map_err(|e| e.message.to_string());
        assert_eq!(twice.as_deref(), Ok(&*out), "{tree:?}");
    }
    // (a file's formatter wants the plug-in of a line that brings syntax; a tree by itself is laid out with none)
    let src = "ghost use M.{syntax ⟦◌⟧,  f , syntax  quote {◌}  as ask {◌}};";
    let place = crate::fmt::Place {
        column: 10,
        indent: 0,
    };
    let out = crate::fmt::format_use_tree(
        src,
        crate::span::Span::new(10, src.len() - 1),
        place,
        crate::fmt::WIDTH,
        stack,
    );
    assert_eq!(
        out.map_err(|e| e.message.to_string()).as_deref(),
        Ok("M.{syntax ⟦◌⟧, f, syntax quote {◌} as ask {◌}}")
