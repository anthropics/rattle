














                        ..CheckOptions::on(stack)
                        cache: Some(crate::session::Cache { dir, threads: 0 }),
                    &mut MemoryModules(map),
                    &names.map(String::from),
                    CheckOptions {
                    },
                "from lib.N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n",
                "from lib.N use ℕ\nfrom lib.Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n",
                "from lib.N use ℕ\nfrom lib.Low use low\npub from lib.Low use low as below\n\nabbrev pub mid : ℕ\nmid = low\n",
                "lib.Low",
                "lib.Mid",
                "lib.N",
                "lib.Q",
                "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
                )
                .expect("the session opens")
                at: FaultAt::NamesAloneMiscall,
                check_with_fault(&entry, "lib.App", &mut resolve, opts, fault).accepted()
                crate::session::check_modules(
                declaration: String::new(),
                let opts = CheckOptions::on(stack);
            "\nabbrev leans : ℕ\nleans = mid\n"
            "from lib.M use d, e\n\npub t : lib.M.N\nt = lib.M.z\n",
            "from lib.M use N, R, e\n\nrecord Q : Type 0 where\n  p : R\n  open p use *\n  x : (e : R) → Id N e.f f\n",
            "from lib.M use N, R, r\n\nopen r use f\n\npub t : N\nt = f\n",
            "from lib.M use N, z, d\n\npub t : N\nunfolding d\nt = z\n",
            "from lib.M use N, z, R\n\npub t : N\nt = let g = R.f in z\n",
            "from lib.M use N, z, s\n\npub t : N → N\nt z = z\nt (s n) = n\n",
            "from lib.M use N, z, z as y\n\npub data B : Type 0 where\n  z : B\n\npub t : N × N\nt = (z, y)\n",
            "from lib.M use N, z, ◌+◌\n\npub t : N → N\nt = z +◌\n",
            "from lib.M use N, z, ◌+◌\n\npub t : N\nt = z\n",
            "from lib.M use N, z\nfrom lib.B use {brought}\n\npub o : N\no = z\n\npub t : N\n{body}\n"
            "from lib.M use N, z\nfrom lib.M use e as other\n\npub t : N\nt = z\n",
            "from lib.M use N, z\nuse lib.K\n\npub t : N\nt = z\n\npub u : Type 1\nu = K.NAME.q\n";
            "from lib.M use N, z\nuse lib.M as Q\n\npub t : N\nt = z\n",
            "from lib.M use N, z\nuse lib.M\n\npub t : N\nt = z\n",
            "from lib.M use N, z\nuse lib.W as Q\nuse Q.Inner as P\nfrom P use e\n\npub t : N\nt = z\n",
            "from lib.M use N\nuse lib.W as Q\nuse Q.Inner as P\npub from P use e\n\npub t : Type 0\nt = N\n",
            "from lib.Mid use mid\n",
            "from lib.N use ℕ, zero\nfrom lib.F use f\nfrom lib.Q use q\n\nabbrev pick : {m : ℕ} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n",
            "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n".to_string(),
            "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n".to_string(),
            "from N use ℕ\nfrom Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n".to_string(),
            "from N use ℕ\nfrom Mid use mid\n\nabbrev pub f : ℕ → ℕ\nf n = n\n".to_string(),
            "internal error: module `{module}`: its check used `N`, which a `use` line brings and an earlier pass over the text had found unused; this is a bug in antt"
            "pub c : N\nc = g\n  where\n    oth : record { O : record { k : N } }\n    oth = record { O = record { k = z } }\n    g : N\n    g = oth.O.k\n\npub d : N\nd = oth.O.k\n\npub h : N\nh = e\n".into(),
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n".to_string(),
            "use lib.M as Q\nfrom Q use N, z, e\n\npub t : N\nt = z\n",
            "use lib.M\nfrom lib.M use N, e\n\npub t : N\nt = M.z\n",
            "{:?}",
            "{name}"
            &files,
            (
            (
            (
            (
            ("lib.F", f.as_str()),
            ("lib.K", &*two),
            ("lib.M", M),
            (&*module, "pub q : Type 1\nq = Type 0\n"),
            ),
            ),
            ),
            ),
            .collect();
            .collect();
            .expect_err("the two readings disagree")
            .map(|(n, s)| (n.to_string(), s))
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .map_err(|words| words.downcast_ref::<String>().cloned().unwrap_or_default())
            c.accepted(),
            c.decls.iter().flat_map(|d| &d.errors).next()
            format!("from N use ℕ, zero\nfrom F use f\nfrom Q use q\n\nabbrev pick : {{m : ℕ}} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n{more}"),
            let dir = dir.clone();
            let fault = Fault {
            let mut resolve = MemoryModules(map);
            move |stack| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            unused_in(&files, "lib.K", &entry.replace("NAME", name)),
            vec!["e as other"],
            vec!["e"],
            vec!["e"],
            vec!["e"],
            vec!["e"],
            vec!["lib.M as Q"],
            vec!["lib.M"],
            vec!["lib.W as Q", "Q.Inner as P", "e"],
            vec!["R"],
            vec!["◌+◌"],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            Vec::<String>::new(),
            }
            }))
            };
        "from lib.Low use low\n",
        "from lib.Low use low\nfrom lib.Mid use below\n",
        "from lib.M use N, z, e\n\npub t : N\nt = {! nope e !}\n",
        "from lib.M use N, z\n\npub k : N\nk = z\n\npub record P : Type 0 where\n  pub k : N\n";
        "from lib.M use N\nfrom lib.Mid use m\n\npub t : N\nt = m\n",
        "from lib.M use N\nfrom lib.P use e\n\npub c : N\nc = e\n",
        "from lib.V use x\nuse lib.W\n\npub c : Type 1\nc = W.N.secret\n",
        "lib.K",
        "lib.K",
        "lib.P.C",
        "lib.V",
        "lib.V.C",
        "over the cache and from nothing"
        "PREMISE: the line to `lib.Mid` does not move the steps of `uses`"
        "PREMISE: the order of the two modules does not move the steps of `uses`"
        "pub from lib.M use d\nunfoldable from lib.M use d\n",
        "pub from lib.X.Y use d\nunfoldable from lib.X.Y use d\n",
        "pub mod C\n\nsecret : Type 1\nsecret = Type 0\n\npub x : Type 1\nx = Type 0\n",
        "use lib.T\nfrom lib.D use T, T as L\n\npub t : L\nt = T.c\n\npub u : Type 1\nu = T.k\n";
        "{entry}: {:?}",
        "{entry}: {:?}",
        &[("lib.M", M), ("lib.Mid", mid)],
        &files,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("also", "t = lib.M.e", vec![]),
        ("d, open_d", "unfolding d\nt = z", vec![]),
        ("d, open_d", "unfolding open_d\nt = z", vec!["d"]),
        ("e, also", "t = also", vec!["e"]),
        ("e, also", "t = e", vec!["also"]),
        ("e, also", "t = let x : N = e in also", vec![]),
        ("from lib.M use N, z, e\n\npub t : N\nt = z\n", vec!["e"]),
        ("from lib.M use N, z, ◌+◌\n\npub t : N\nt = z + z\n", vec![]),
        ("lib.D", "pub data T : Type 0 where\n  c : T\n"),
        ("lib.T", "pub k : Type 1\nk = Type 0\n"),
        ("pub c : N\nc = s a\n".to_string(), vec!["e"]),
        ("pub c : N\nc = s oth.O.k\n\npub d : N\nd = s oth.O.k\n\npub g : N\ng = e\n".into(), vec![]),
        ("pub c : record { e : N }\nc = record { e = z }\n\npub d : N\nd = e\n".into(), vec![]),
        ("pub f : N → N\nf e = s e\n\npub c : N\nc = s e\n".into(), vec![]),
        ("use lib.M as Q\n\npub t : Q.N\nt = Q.z\n", vec![]),
        ("◌+◌, plus", "t = plus z z", vec!["◌+◌"]),
        ("◌+◌, plus", "t = z + z", vec!["plus"]),
        (format!("pub f : {}pub c : N\nc = oth.O.k\n\npub d : N\nd = e\n", of("oth")), vec![]),
        (from_its_file, file)
        (uses.steps.elaboration, uses.steps.kernel)
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        .collect()
        .collect()
        .collect();
        .iter()
        .iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|at| at.text(&m.src).to_string())
        .map(|at| at.text(entry).to_string())
        ];
        ];
        ];
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(c.unused.is_empty(), "{hole}: {:?}", c.unused);
        assert!(checked.accepted(), "{cache}");
        assert_eq!(
        assert_eq!(unused(&files, &entry), expected, "{entry}");
        assert_eq!(unused(&files, &format!("{head}{rest}")), expected, "{rest}");
        assert_eq!(unused(&files, entry), expected, "{entry}");
        c.accepted(),
        c.accepted(),
        c.decls.iter().flat_map(|d| &d.errors).next()
        c.decls.iter().flat_map(|d| &d.errors).next()
        check_with(&entry, "lib.App", &mut resolve, CheckOptions::on(stack))
        format!(
        let c = run(
        let c = run(&files, &text(hole));
        let cache = crate::session::Cache { dir, threads: 0 };
        let checked = antt_terms::with_large_stack({
        let dir = root.join(cache);
        let entry =
        let entry = entry.to_string();
        let entry = format!(
        let f = checked.module("F").expect("it is reported");
        let f = format!("from lib.N use ℕ\n{line}\nabbrev pub f : ℕ → ℕ\nf n = n\n{leans}");
        let file = std::fs::read(cache.path_of("Uses")).expect("the checked file of Uses");
        let files = [
        let files = [
        let from_its_file = matches!(f.origin, crate::session::ModuleOrigin::Artifact { .. });
        let map: Map<String, String> = (files.iter())
        let map: Map<String, String> = (names.iter().zip(texts))
        let module = format!("lib.{name}");
        let mut resolve = MemoryModules(map);
        let texts = [
        let two = format!("pub use lib.{name}\nuse lib.{name}\n");
        let uses = c.decls.iter().find(|d| d.name == "uses").expect("uses");
        steps_of_uses(
        steps_of_uses(both, &leans_on("below")),
        unused_in(&[("lib.M", M), alias, two], "lib.K", entry),
        unused_in(&[("lib.M", M), parent, child], "lib.P", entry),
        unused_in(&[("lib.M", M), two], "lib.K", entry),
        unused_in(&[m, alias, below], "lib.V.C", entry),
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        warm == run("fresh", more).1,
        without,
        without,
        |lib: &str| format!("record {{ O : record {{ k : N }} }} → N\nf {lib} = {lib}.O.k\n\n");
        })
        });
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
    );
    );
    );
    );
    );
    // (`lib.M` has no `use` line, so the file's own check is the first that can disagree)
    // (a line that brings only a second name of `low` raises nothing either)
    // (a module has its turn before the file that imports it, so the panic is the module's)
    // (a name that a type shares with a module is written in `T.c`)
    // (so for a module's leaf, also of a module whose name is read as one atom: a module's name is held plain on both sides)
    // (so where the leaf's path goes on through a module's row)
    // (what is refused in a right side that has only known words still keeps the warnings back)
    // a definition that hides a constructor of the prelude, so that a pattern binds the name
    // a leaf gives every walk this file's own view of its module
    // a leaf that joins a row which another line marks `pub`
    // the right to unfold an item comes with whichever leaf brings it
    // the words of the panic
    // what a module's lines bring, the modules below it may name: in a module that has a child every leaf counts
    ] {
    ] {
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(!c.accepted() && c.unused.is_empty());
    assert!(!c.accepted());
    assert!(!run("warm", "").0);
    assert!(c.unused.is_empty(), "{:?}", c.unused);
    assert!(c.unused.is_empty(), "{:?}", c.unused);
    assert!(from_its_file, "PREMISE: F was elaborated again");
    assert!(unused(&files, in_a_block).is_empty());
    assert!(unused(&files, rooted).is_empty());
    assert!(words.starts_with(&told("lib.App")), "{words}");
    assert!(words.starts_with(&told("lib.Mid")), "{words}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(steps_of_uses("from lib.Mid use mid\n", ""), without);
    assert_eq!(steps_of_uses(both, &leans_on("low")), without);
    assert_eq!(steps_of_uses(through, ""), without);
    assert_eq!(unused(&[("lib.M", M), hides], entry), Vec::<String>::new());
    assert_eq!(unused(&[("lib.M", M), passes], entry), Vec::<String>::new());
    assert_eq!(unused(&files, &text("z")), ["e"]);
    assert_eq!(unused(&files, as_a_part), ["◌+◌ as plus"]);
    assert_eq!(unused(&files, entry), vec!["next"]);
    assert_eq!(unused(&files, spare), ["z"]);
    assert_eq!(unused(&shared, entry), Vec::<String>::new());
    assert_ne!(
    assert_ne!(
    c.unused
    for (brought, body, expected) in [
    for (entry, expected) in [
    for (rest, expected) in [
    for hole in ["?", "?later", "{! z !}", "{! !}"] {
    for name in ["b", "x86_64"] {
    let (from_its_file, warm) = run("warm", more);
    let (one, both) = (
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let alias = ("lib.W", "pub use lib.V as N\n");
    let alias = ("lib.X", "pub use lib.M as Y\n");
    let as_a_part = "from lib.M use N, z, ◌+◌ as ◌Id◌, ◌+◌ as plus\n\npub t : N → N → N\nt = lib.M.◌+◌\n\npub p : (Id) N z z → N\np q = z\n\npub b : N\nb = z Id z\n";
    let below = (
    let both = "pub from lib.M use e, e as also, ◌+◌, ◌+◌ as plus, d, s as next\nunfoldable pub from lib.M use d as open_d\n";
    let broke = |files: &[(&str, &str)], entry: &str| -> String {
    let c = run(
    let c = run(&files, "from lib.M use N, z, e\n\npub t : N\nt = nope e\n");
    let c = run(&files, &format!("{head}pub c : N\nc = nope\n"));
    let c = run(files, entry);
    let c = run(files, entry);
    let child = (
    let entry =
    let entry = "from lib.M use N, z, s\nfrom lib.B use next\n\npub t : N\nt = s z\n";
    let entry = "from lib.M use N, z\nfrom lib.A use d\nfrom lib.M use d as other\n\npub t : N\nunfolding d\nt = z\n";
    let entry = "from lib.M use N, z\nfrom lib.H use refl\n\npub g : Id N z z → N\ng refl = z\n";
    let entry = "from lib.M use N, z\nfrom lib.K use d\n\npub t : N\nunfolding d\nt = z\n";
    let entry = "from lib.M use N\nfrom lib.P.C use c\n\npub t : N\nt = c\n";
    let entry = "from lib.V.C use c\n\npub t : Type 1\nt = c\n";
    let entry = entry.to_string();
    let files = [("lib.M", M), ("lib.B", both)];
    let files = [("lib.M", M), ("lib.W", "pub use lib.M as Inner\n")];
    let files = [("lib.M", M), ("oth.O", other), ("oth.O.P", other)];
    let files = [("lib.M", M)];
    let files = [("lib.M", M)];
    let head = "from lib.M use N, z, s, e\n\npub a : N\na = s z\n\npub b : N\nb = s (s z)\n\n";
    let hides = ("lib.H", "from lib.M use N, z\n\npub refl : N\nrefl = z\n");
    let in_a_block = "from lib.M use N, z\n\nabbrev v : record { oth : record { O : record { k : N } } }\nv = record { oth = record { O = record { k = z } } }\n\nmod _ (x : N) where\n  open v use oth\n  pub c : N\n  c = oth.O.k\n\npub d : N\nd = oth.O.k\n";
    let leans_on = |name: &str| format!("\nabbrev leans : ℕ\nleans = {name}\n");
    let m = (
    let m = (c.modules.iter().find(|m| m.name == module)).expect("the module is reported");
    let map: Map<String, String> = (files.iter())
    let mid = "from lib.M use N, z\n\npub m : N\nm = z\n";
    let more = "\nabbrev more : ℕ\nmore = zero\n";
    let names = ["N", "Low", "Mid", "F", "Q", "Uses"];
    let of =
    let other =
    let parent = ("lib.P", "pub mod C\nfrom lib.M use e\n");
    let passes = ("lib.A", "pub from lib.M use d\n");
    let root = std::env::temp_dir().join(format!("antt-unused-at-load-{}", std::process::id()));
    let rooted = "from lib.M use N\n\npub f : N → N\nf «package» = package.oth.O.k\n";
    let run = |cache: &str, more: &str| {
    let shared = [
    let spare = "from lib.M use N, z, z as y\n\npub data B : Type 0 where\n  y : B\n\npub t : N\nt = lib.M.z\n\npub u : N\nu = y\n";
    let steps_of_uses = |line: &str, leans: &str| {
    let text = |body: &str| format!("from lib.M use N, z, e\n\npub t : N\nt = {body}\n");
    let through = "use lib.Mid as M\nfrom M use mid\n";
    let told = |module: &str| {
    let two = (
    let two = (
    let without = steps_of_uses("", "");
    let without = steps_of_uses(one, &leans_on("low"));
    let words = broke(
    let words = broke(&[("lib.M", M)], "from lib.M use N, z\n\npub t : N\nt = z\n");
    m.unused
    use crate::session::{Fault, FaultAt, check_with_fault};
    }
    }
    }
    }
    }
    })
    };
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
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Which leaves of a header's `use` lines antt calls unused: `ModuleReport::unused`, `Checked::unused`.
/// A `use` line that nothing uses counts for no module's place in the unfolding order. `uses` solves an implicit argument by
/// A leaf whose name the text never writes is unused, by itself, beside used ones, under an `as` name, and as a module. Each way of writing a
/// A second name of an item is unused where the text writes only the first, unless it alone brings the right to unfold the item.
/// caller of its own.
/// comparing `f _` with `q zero`, and which of the two conversion unfolds first, the one whose module stands higher, decides how many steps
/// Effects of a `use` line with no use of its name behind them. In each text no name is resolved to what the leaf brings, and without the leaf the
/// filled, `e` is called unused.
/// In every build the real scope check is held to what the reading ahead of it called unused (`session::no_unused_leaf_was_used`): where it uses
/// name uses its leaf: in a term, in a type, in a pattern, as a part of an operator, in a section, after `unfolding`, before a dot, behind a
/// Nor in a text that has a hole, empty or with a candidate in it: what the author writes there may use any leaf. The control: with the hole
/// Nothing is called unused in a text of which something went unread: behind a refusal in a declaration, or in a probe's contents.
/// qualifier, on an `open` line, at the head of a used leaf's path.
/// such a leaf, antt says that it has a bug, and does not go on to warn of a leaf that the text needs. The fault is planted: the reading ahead calls
/// text, or another module's, is refused or means something else. So the leaf counts as used. (Each was run with the leaf and without it.)
/// that takes. `lib.Q` stands three high. `lib.F` stands two high, and four with a line for `lib.Mid` that counts. With the line unused `uses` takes
/// The file `entry`, the module `lib.App`, checked over `files`.
/// The reading ahead passes over a right side whose words it knows. A word that was a variable, a label or a name of a block above is not known as a path or as a leaf below.
/// The same where the module with the unused line is taken from its checked file, which states the leaf: it has the number there that it had when it
/// the steps that it takes without the line. The control: with the line used, it takes others.
/// unused the very leaves that it has used. Once in the file that is checked and once in a module that it imports, since each has a
/// was elaborated. `Uses` is edited, and elaborated again over the files of the others. Its own file comes out as in a check from nothing.
/// What antt calls unused in `entry`, as it is written there. The file is accepted.
/// What antt calls unused in the module `module`, which `entry` imports.
const M: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : N → N → N\nz + n = n\ns m + n = s (m + n)\n\nunfoldable pub d : N\nd = z\n\npub e : N\ne = z\n\npub record R : Type 0 where\n  pub f : N\n\npub r : R\nr = record { f = z }\n";
fn a_leaf_is_unused_if_no_name_of_the_text_is_read_through_it() {
fn a_leaf_that_something_leans_on_is_not_called_unused() {
fn a_leaf_that_was_called_unused_and_is_then_used_is_told_as_a_bug_in_antt() {
fn a_line_that_nothing_uses_raises_no_module() {
fn a_line_that_nothing_uses_raises_no_module_that_is_taken_from_its_file() {
fn a_second_name_of_an_item_that_the_text_never_writes_is_unused() {
fn nothing_is_called_unused_in_a_text_with_a_hole() {
fn nothing_is_called_unused_where_something_went_unread() {
fn run(files: &[(&str, &str)], entry: &str) -> Checked {
fn unused(files: &[(&str, &str)], entry: &str) -> Vec<String> {
fn unused_in(files: &[(&str, &str)], module: &str, entry: &str) -> Vec<String> {
fn what_the_reading_ahead_passes_over_hides_no_path_and_no_use() {
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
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
