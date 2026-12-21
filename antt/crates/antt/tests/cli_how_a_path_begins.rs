// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a `use` path begins (docs/packaging.md §2.2), through the built binary and the file system: over a project of two libraries,
//! `c`, which depends on `store`, and `store`.

mod common;

use common::edited::{Case, Under, all_tell_the_same};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The project in a fresh folder. `c` has the top modules `Top` and `U`, and `U`'s text is `text`.
fn project(tag: &str, text: &str) -> PathBuf {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-how-a-path-begins-{tag}-{}",
            common::unique()
        ));
    let write = |file: &str, text: &str| {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    };
    write(
        "antt-project.json",
        r#"{"name": "c", "src": "c/src", "mounts": {"store": "store"}}"#,
    );
    write("store/antt-project.json", r#"{"name": "store"}"#);
    write("store/src/Lib.antt", "pub mod X\n");
    write("store/src/X.antt", "pub data S : Type 0 where\n  s : S\n");
    write("c/src/Lib.antt", "pub mod Top\npub mod U\n");
    write("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");
    write("c/src/U.antt", text);
    root
}

/// `antt ARGS c/src/U.antt` in `root`: the exit code, and all that was printed.
fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
    let o = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-how-a-path-begins")
        .args(args)
        .arg(root.join("c/src/U.antt"))
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

/// Behind `package.` a `use` path begins at the libraries: the file's own, by its name, and those that it declares. A module at the top of the file's own library is none, and the
/// refusal says how it is written.
#[test]
fn behind_the_word_a_use_path_begins_at_the_libraries() {
    for (tag, header, body) in [
        ("own", "from package.c.Top use T, t", "x : T\nx = t"),
        ("other", "from package.store.X use S, s", "x : S\nx = s"),
        ("group", "from package.store use X.S, X.s", "x : S\nx = s"),
        ("module", "use package.store.X", "x : X.S\nx = X.s"),
        ("plain", "from store.X use S, s", "x : S\nx = s"),
        ("escaped", "from package.«store».X use S, s", "x : S\nx = s"),
    ] {
        let root = project(tag, &format!("{header}\n\n{body}\n"));
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        assert_eq!(code, Some(0), "{header}: {said}");
        let _ = std::fs::remove_dir_all(&root);
    }
    // (also beside a line that names the module without the word, on either side of it)
    for (tag, header) in [
        ("top", "from package.Top use T, t"),
        ("after", "from c.Top use T\nfrom package.Top use t"),
        ("before", "from package.Top use t\nfrom c.Top use T"),
        ("no-group", "use package.Top\nfrom c.Top use T, t"),
        ("alias", "use package.Top as Y\nfrom c.Top use T, t"),
        ("two-groups", "from package.Top use T.t\nfrom c.Top use T"),
    ] {
        let root = project(tag, &format!("{header}\n\nx : T\nx = t\n"));
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        assert_eq!(code, Some(1), "{header}: {said}");
        assert!(
            said.contains(
                "`package.` must be followed by a library's name, and `Top` is neither `c` nor"
            ) && said.contains("`package.c.Top`"),
            "{header}: {said}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }
    // (behind `package.` the module's own scope is not asked, so it is not spoken of)
    let told = |header: &str| {
        let root = project("nothing", &format!("{header}\n\nx : T\nx = x\n"));
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        assert_eq!(code, Some(1), "{said}");
        let _ = std::fs::remove_dir_all(&root);
        let from = said.find("`nosuch`").unwrap_or_else(|| panic!("{said}"));
        said[from..].lines().next().expect("a line").to_string()
    };
    let (behind, plain) = (
        told("from package.nosuch.X use T"),
        told("from nosuch.X use T"),
    );
    assert!(behind.ends_with("leave `package.` out") && !behind.contains("is no child"));
    assert!(plain.contains("is no child"), "{plain}");
}

/// `antt fmt` keeps the word.
#[test]
fn the_formatter_keeps_the_word_behind_use() {
    let text = "from package.store.X use S, s\n\nx : S\nx = s\n";
    let root = project("fmt", text);
    let (code, said) = antt(&root, &["fmt"]);
    assert_eq!(code, Some(0), "{said}");
    let after = std::fs::read_to_string(root.join("c/src/U.antt")).expect("a file");
    assert_eq!(after, text);
    let _ = std::fs::remove_dir_all(&root);
}

/// A project of the libraries `c`, which depends on `store`, and `store`, with the files `files` beside `store`'s own: each a path below the project's folder, and its text.
fn project_of(tag: &str, files: &[(&str, &str)]) -> PathBuf {
    let root = project(tag, "");
    std::fs::remove_dir_all(root.join("c/src")).expect("the folder that was just made");
    for (file, text) in files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }
    root
}

/// `antt check --no-cache` of the library `c`: the exit code, and all that was printed.
fn check_c(root: &Path) -> (Option<i32>, String) {
    let o = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-how-a-path-begins")
        .args(["check", "--no-cache"])
        .arg(root.join("c/src"))
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

const TOP: (&str, &str) = ("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");

/// A path's first name is read in the scope of the module that writes it: its `mod` children, and the modules that its `use` lines bring. Then come the libraries.
#[test]
fn a_first_name_is_read_in_the_writers_own_scope() {
    for (tag, files) in [
        // the root names its child
        (
            "root",
            &[
                (
                    "c/src/Lib.antt",
                    "pub mod Top\n\nfrom Top use T, t\n\nx : T\nx = t\n",
                ),
                TOP,
            ][..],
        ),
        // so does a module below the root, in a `use` line and in a term
        (
            "child",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                (
                    "c/src/pa.antt",
                    "pub mod kid\n\nfrom kid use K\n\nx : K\nx = kid.k\n",
                ),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ][..],
        ),
        // a path goes through a name that another line brings, above it or below it
        (
            "above",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "use c.Top as Q\nfrom Q use T, t\n\nx : T\nx = t\n",
                ),
            ][..],
        ),
        (
            "below",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "from Q use T, t\nuse c.Top as Q\n\nx : T\nx = t\n",
                ),
            ][..],
        ),
        // a child heads a path in a term with no `use` line, in the root too
        (
            "term-child",
            &[
                ("c/src/Lib.antt", "pub mod pc\n"),
                ("c/src/pc.antt", "pub mod kid\n\nx : kid.K\nx = kid.k\n"),
                ("c/src/pc/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ][..],
        ),
        (
            "term-root",
            &[
                ("c/src/Lib.antt", "pub mod Top\n\nx : Top.T\nx = Top.t\n"),
                TOP,
            ][..],
        ),
        // and the path goes on to the child's own child
        (
            "grandchild",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                (
                    "c/src/pa.antt",
                    "pub mod kid\n\nfrom kid.sub use G\n\nx : G\nx = kid.sub.g\n",
                ),
                ("c/src/pa/kid.antt", "pub mod sub\n"),
                (
                    "c/src/pa/kid/sub.antt",
                    "pub data G : Type 0 where\n  g : G\n",
                ),
            ][..],
        ),
        // a chain of lines, each written above the one that it goes through
        (
            "chain",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "from R use t\nfrom Q use T as R\nuse c.Top as Q\n\nx : R\nx = t\n",
                ),
            ][..],
        ),
        // a path of one name brings what it stands for under the name as it is written
        (
            "one-name",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "use c.Top as Q\npub use Q\n\nx : Q.T\nx = Q.t\n",
                ),
            ][..],
        ),
        // a leaf's own name is no candidate for its own first name: both read the library
        (
            "own-name",
            &[
                ("c/src/Lib.antt", "pub mod U\n"),
                (
                    "c/src/U.antt",
                    "use store.X as store\n\nx : store.S\nx = store.s\n",
                ),
            ][..],
        ),
        (
            "own-name-alone",
            &[
                ("c/src/Lib.antt", "pub mod U\n"),
                (
                    "c/src/U.antt",
                    "use store\n\nx : store.X.S\nx = store.X.s\n",
                ),
            ][..],
        ),
        // the same line twice is no circle
        (
            "twice",
            &[
                ("c/src/Lib.antt", "pub mod U\n"),
                (
                    "c/src/U.antt",
                    "use store\nuse store\n\nx : store.X.S\nx = store.X.s\n",
                ),
            ][..],
        ),
        // a type that a line brings heads a path to its constructor
        (
            "type",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "from c.Top use T\nfrom T use t\n\nx : T\nx = t\n",
                ),
            ][..],
        ),
        // so does a module that another module passes on
        (
            "passed-on",
            &[
                ("c/src/Lib.antt", "pub mod A\npub mod U\n"),
                ("c/src/A.antt", "pub use store.X\n"),
                (
                    "c/src/U.antt",
                    "use c.A.X as Q\nfrom Q use S, s\n\nx : S\nx = s\n",
                ),
            ][..],
        ),
        // behind a name that an item and a module share, the item's members come first and then the module's names: `f` is the field, `U` the module's
        (
            "shared",
            &[
                ("c/src/Lib.antt", "pub mod R\npub mod U\n"),
                (
                    "c/src/R.antt",
                    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\nabbrev pub f : Type 1\nf = Type 0\n",
                ),
                (
                    "c/src/U.antt",
                    "use c.R\nfrom c.R use R\nfrom R use f as g, U\n\nt : R → U\nt = g\n",
                ),
            ][..],
        ),
        // a parent's glob names its child short
        (
            "glob",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                (
                    "c/src/pa.antt",
                    "pub mod kid\n\nfrom kid use *\n\nx : K\nx = k\n",
                ),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ][..],
        ),
        // what a glob brings may be spelled like a library that a line names behind `package.`
        (
            "glob-beside-the-word",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                (
                    "c/src/pa.antt",
                    "pub mod kid\n\nfrom package.store.X use S, s\nfrom kid use *\n\nx : S\nx = s\n\ny : store\ny = st\n",
                ),
                (
                    "c/src/pa/kid.antt",
                    "pub data store : Type 0 where\n  st : store\n",
                ),
            ][..],
        ),
        // a library under another name heads a path
        (
            "library-as",
            &[
                ("c/src/Lib.antt", "pub mod U\n"),
                (
                    "c/src/U.antt",
                    "use store as P\nfrom P.X use S\n\nx : S\nx = P.X.s\n",
                ),
            ][..],
        ),
        // so does the file's own library
        (
            "own-library-as",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "use c as P\nfrom P.Top use T\n\nx : T\nx = P.Top.t\n",
                ),
            ][..],
        ),
        // a child may be spelled like a type of the prelude's: it heads a `use` path, and in a term what is no member of the type is the child's
        (
            "prelude",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                (
                    "c/src/pa.antt",
                    "pub mod Unit\npub mod Dec\n\nfrom Unit use K\nfrom Dec use D, d\n\nx : K\nx = Unit.k\n\ny : D\ny = d\n",
                ),
                ("c/src/pa/Unit.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pa/Dec.antt", "pub data D : Type 0 where\n  d : D\n"),
            ][..],
        ),
        // `Prim` is a first name like any other: an item that a line brings under that word covers the prelude's module, which `package.` reaches
        (
            "prim",
            &[
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                TOP,
                (
                    "c/src/U.antt",
                    "from c.Top use T as Prim\nfrom Prim use t\nfrom package.Prim use Id as Same\n\nx : Prim\nx = t\n\ny : Same Prim x x\ny = refl\n",
                ),
            ][..],
        ),
        // behind `package.` a library's name is out of a declaration's reach
        (
            "declared",
            &[
                ("c/src/Lib.antt", "pub mod U\n"),
                (
                    "c/src/U.antt",
                    "from package.store.X use S, s\n\nstore : S\nstore = s\n",
                ),
            ][..],
        ),
        // a module at the top may be spelled like a library: it covers the library in the root, where it is in scope, and nowhere else
        (
            "covers",
            &[
                (
                    "c/src/Lib.antt",
                    "pub mod store\npub mod U\n\nfrom store use Own, own\nfrom package.store.X use S, s\n\nx : Own\nx = own\n\ny : S\ny = s\n",
                ),
                (
                    "c/src/store.antt",
                    "pub data Own : Type 0 where\n  own : Own\n",
                ),
                (
                    "c/src/U.antt",
                    "from store.X use S, s\nfrom c.store use Own, own\n\nx : Own\nx = own\n\ny : S\ny = s\n",
                ),
            ][..],
        ),
    ] {
        let root = project_of(tag, files);
        let (code, said) = check_c(&root);
        assert_eq!(code, Some(0), "{tag}: {said}");
        let _ = std::fs::remove_dir_all(&root);
    }
}

/// A line gives a module the name of the library. In that line the first name is the library's. In every other line of the header, above it or below it, the first name is the
/// module's, and `package.` reaches the library. Each of the three modules has a constructor `two` of a type of its own, so the text checks only if the right one is read. (rustc
/// 1.95 reads `use lib::low as lib; use lib::two;` so, in either order.)
#[test]
fn a_first_name_goes_by_the_leaf_and_not_by_the_spelling() {
    for (tag, text) in [
        (
            "below",
            "use c.low as c\nfrom c use L, two\n\nx : L\nx = two\n",
        ),
        (
            "above",
            "from c use L, two\nuse c.low as c\n\nx : L\nx = two\n",
        ),
        (
            "further",
            "use c.low as c\nfrom c.low use LL, two\n\nx : LL\nx = two\n",
        ),
        (
            "rooted",
            "use c.low as c\nfrom package.c use R, two\n\nx : R\nx = two\n",
        ),
    ] {
        let root = project_of(
            tag,
            &[
                (
                    "c/src/Lib.antt",
                    "pub mod low\npub mod U\n\npub data R : Type 0 where\n  two : R\n",
                ),
                (
                    "c/src/low.antt",
                    "pub mod low\n\npub data L : Type 0 where\n  two : L\n",
                ),
                (
                    "c/src/low/low.antt",
                    "pub data LL : Type 0 where\n  two : LL\n",
                ),
                ("c/src/U.antt", text),
            ],
        );
        let (code, said) = check_c(&root);
        assert_eq!(code, Some(0), "{tag}: {said}");
        let _ = std::fs::remove_dir_all(&root);
    }
}

/// A leaf is used if its name begins the path of a used leaf: without it that path would mean something else, or nothing. So it draws no warning that nothing uses it.
#[test]
fn a_leaf_that_another_leaf_goes_through_is_used() {
    let root = project_of(
        "gone-through",
        &[
            ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
            TOP,
