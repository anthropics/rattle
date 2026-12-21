// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which leaves of a header's `use` lines antt calls unused: `ModuleReport::unused`, `Checked::unused`.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const M: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : N → N → N\nz + n = n\ns m + n = s (m + n)\n\nunfoldable pub d : N\nd = z\n\npub e : N\ne = z\n\npub record R : Type 0 where\n  pub f : N\n\npub r : R\nr = record { f = z }\n";

/// The file `entry`, the module `lib.App`, checked over `files`.
fn run(files: &[(&str, &str)], entry: &str) -> Checked {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(map);
        check_with(&entry, "lib.App", &mut resolve, CheckOptions::on(stack))
    })
}

/// What antt calls unused in `entry`, as it is written there. The file is accepted.
fn unused(files: &[(&str, &str)], entry: &str) -> Vec<String> {
    let c = run(files, entry);
    assert!(
        c.accepted(),
        "{entry}: {:?}",
        c.decls.iter().flat_map(|d| &d.errors).next()
    );
    c.unused
        .iter()
        .map(|at| at.text(entry).to_string())
        .collect()
}

/// What antt calls unused in the module `module`, which `entry` imports.
fn unused_in(files: &[(&str, &str)], module: &str, entry: &str) -> Vec<String> {
    let c = run(files, entry);
    assert!(
        c.accepted(),
        "{entry}: {:?}",
        c.decls.iter().flat_map(|d| &d.errors).next()
    );
    let m = (c.modules.iter().find(|m| m.name == module)).expect("the module is reported");
    m.unused
        .iter()
        .map(|at| at.text(&m.src).to_string())
        .collect()
}

/// A leaf whose name the text never writes is unused, by itself, beside used ones, under an `as` name, and as a module. Each way of writing a
/// name uses its leaf: in a term, in a type, in a pattern, as a part of an operator, in a section, after `unfolding`, before a dot, behind a
/// qualifier, on an `open` line, at the head of a used leaf's path.
#[test]
fn a_leaf_is_unused_if_no_name_of_the_text_is_read_through_it() {
    let files = [("lib.M", M), ("lib.W", "pub use lib.M as Inner\n")];
    for (entry, expected) in [
        ("from lib.M use N, z, e\n\npub t : N\nt = z\n", vec!["e"]),
        (
            "from lib.M use N, z, z as y\n\npub data B : Type 0 where\n  z : B\n\npub t : N × N\nt = (z, y)\n",
            vec![],
        ),
        (
            "from lib.M use N, z\nfrom lib.M use e as other\n\npub t : N\nt = z\n",
            vec!["e as other"],
        ),
        (
            "from lib.M use N, z\nuse lib.M\n\npub t : N\nt = z\n",
            vec!["lib.M"],
        ),
        (
            "from lib.M use N, z\nuse lib.M as Q\n\npub t : N\nt = z\n",
            vec!["lib.M as Q"],
        ),
        (
            "from lib.M use N, z, s\n\npub t : N → N\nt z = z\nt (s n) = n\n",
            vec![],
        ),
        ("from lib.M use N, z, ◌+◌\n\npub t : N\nt = z + z\n", vec![]),
        (
            "from lib.M use N, z, ◌+◌\n\npub t : N → N\nt = z +◌\n",
            vec![],
        ),
        (
            "from lib.M use N, z, ◌+◌\n\npub t : N\nt = z\n",
            vec!["◌+◌"],
        ),
        (
            "from lib.M use N, z, d\n\npub t : N\nunfolding d\nt = z\n",
            vec![],
        ),
        (
            "from lib.M use N, z, R\n\npub t : N\nt = let g = R.f in z\n",
            vec![],
        ),
        ("use lib.M as Q\n\npub t : Q.N\nt = Q.z\n", vec![]),
        (
            "use lib.M as Q\nfrom Q use N, z, e\n\npub t : N\nt = z\n",
            vec!["e"],
        ),
        (
            "from lib.M use N, z\nuse lib.W as Q\nuse Q.Inner as P\nfrom P use e\n\npub t : N\nt = z\n",
            vec!["lib.W as Q", "Q.Inner as P", "e"],
        ),
        (
            "from lib.M use N\nuse lib.W as Q\nuse Q.Inner as P\npub from P use e\n\npub t : Type 0\nt = N\n",
            vec![],
        ),
        (
            "use lib.M\nfrom lib.M use N, e\n\npub t : N\nt = M.z\n",
            vec!["e"],
        ),
        (
            "from lib.M use d, e\n\npub t : lib.M.N\nt = lib.M.z\n",
            vec!["e"],
        ),
        (
            "from lib.M use N, R, r\n\nopen r use f\n\npub t : N\nt = f\n",
            vec!["R"],
        ),
        (
            "from lib.M use N, R, e\n\nrecord Q : Type 0 where\n  p : R\n  open p use *\n  x : (e : R) → Id N e.f f\n",
            vec!["e"],
        ),
    ] {
        assert_eq!(unused(&files, entry), expected, "{entry}");
    }
}

/// A second name of an item is unused where the text writes only the first, unless it alone brings the right to unfold the item.
#[test]
fn a_second_name_of_an_item_that_the_text_never_writes_is_unused() {
    let both = "pub from lib.M use e, e as also, ◌+◌, ◌+◌ as plus, d, s as next\nunfoldable pub from lib.M use d as open_d\n";
    let files = [("lib.M", M), ("lib.B", both)];
    for (brought, body, expected) in [
        ("e, also", "t = e", vec!["also"]),
        ("e, also", "t = also", vec!["e"]),
        ("e, also", "t = let x : N = e in also", vec![]),
        ("◌+◌, plus", "t = z + z", vec!["plus"]),
        ("◌+◌, plus", "t = plus z z", vec!["◌+◌"]),
        ("d, open_d", "unfolding open_d\nt = z", vec!["d"]),
        ("d, open_d", "unfolding d\nt = z", vec![]),
        ("also", "t = lib.M.e", vec![]),
    ] {
        let entry = format!(
            "from lib.M use N, z\nfrom lib.B use {brought}\n\npub o : N\no = z\n\npub t : N\n{body}\n"
        );
        assert_eq!(unused(&files, &entry), expected, "{entry}");
    }
    // (a name that a type shares with a module is written in `T.c`)
    let shared = [
        ("lib.T", "pub k : Type 1\nk = Type 0\n"),
        ("lib.D", "pub data T : Type 0 where\n  c : T\n"),
    ];
    let entry =
        "use lib.T\nfrom lib.D use T, T as L\n\npub t : L\nt = T.c\n\npub u : Type 1\nu = T.k\n";
    assert_eq!(unused(&shared, entry), Vec::<String>::new());
    let entry = "from lib.M use N, z, s\nfrom lib.B use next\n\npub t : N\nt = s z\n";
    assert_eq!(unused(&files, entry), vec!["next"]);
}

/// Effects of a `use` line with no use of its name behind them. In each text no name is resolved to what the leaf brings, and without the leaf the
/// text, or another module's, is refused or means something else. So the leaf counts as used. (Each was run with the leaf and without it.)
#[test]
fn a_leaf_that_something_leans_on_is_not_called_unused() {
    // the right to unfold an item comes with whichever leaf brings it
    let passes = ("lib.A", "pub from lib.M use d\n");
    let entry = "from lib.M use N, z\nfrom lib.A use d\nfrom lib.M use d as other\n\npub t : N\nunfolding d\nt = z\n";
    assert_eq!(unused(&[("lib.M", M), passes], entry), Vec::<String>::new());
    // a definition that hides a constructor of the prelude, so that a pattern binds the name
    let hides = ("lib.H", "from lib.M use N, z\n\npub refl : N\nrefl = z\n");
    let entry = "from lib.M use N, z\nfrom lib.H use refl\n\npub g : Id N z z → N\ng refl = z\n";
    assert_eq!(unused(&[("lib.M", M), hides], entry), Vec::<String>::new());
    // a leaf that joins a row which another line marks `pub`
    let two = (
        "lib.K",
        "pub from lib.M use d\nunfoldable from lib.M use d\n",
    );
    let entry = "from lib.M use N, z\nfrom lib.K use d\n\npub t : N\nunfolding d\nt = z\n";
    assert_eq!(
        unused_in(&[("lib.M", M), two], "lib.K", entry),
        Vec::<String>::new()
    );
    // (so where the leaf's path goes on through a module's row)
    let alias = ("lib.X", "pub use lib.M as Y\n");
    let two = (
        "lib.K",
        "pub from lib.X.Y use d\nunfoldable from lib.X.Y use d\n",
    );
    assert_eq!(
        unused_in(&[("lib.M", M), alias, two], "lib.K", entry),
        Vec::<String>::new()
    );
    // (so for a module's leaf, also of a module whose name is read as one atom: a module's name is held plain on both sides)
    for name in ["b", "x86_64"] {
        let module = format!("lib.{name}");
        let two = format!("pub use lib.{name}\nuse lib.{name}\n");
        let files = [
            ("lib.M", M),
            (&*module, "pub q : Type 1\nq = Type 0\n"),
            ("lib.K", &*two),
        ];
        let entry =
            "from lib.M use N, z\nuse lib.K\n\npub t : N\nt = z\n\npub u : Type 1\nu = K.NAME.q\n";
        assert_eq!(
            unused_in(&files, "lib.K", &entry.replace("NAME", name)),
            Vec::<String>::new(),
            "{name}"
        );
    }
    // what a module's lines bring, the modules below it may name: in a module that has a child every leaf counts
    let parent = ("lib.P", "pub mod C\nfrom lib.M use e\n");
    let child = (
        "lib.P.C",
        "from lib.M use N\nfrom lib.P use e\n\npub c : N\nc = e\n",
    );
    let entry = "from lib.M use N\nfrom lib.P.C use c\n\npub t : N\nt = c\n";
    assert_eq!(
        unused_in(&[("lib.M", M), parent, child], "lib.P", entry),
        Vec::<String>::new()
    );
    // a leaf gives every walk this file's own view of its module
    let m = (
        "lib.V",
        "pub mod C\n\nsecret : Type 1\nsecret = Type 0\n\npub x : Type 1\nx = Type 0\n",
    );
    let alias = ("lib.W", "pub use lib.V as N\n");
    let below = (
        "lib.V.C",
        "from lib.V use x\nuse lib.W\n\npub c : Type 1\nc = W.N.secret\n",
