// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition that is spelled like a child of its module.

use super::*;

const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
/// It has helpers of each kind, which the kernel names below `lib.D.f`.
const F: &str = "pub f : N → N\nf z = z\nf (s n) = go n\n  where\n    go : N → N\n    go m = unfold two in two\n\n";
const TWO: &str = "pub two : N\ntwo = s (s z)\n\n";
/// The child: it unfolds the definition, and has a field that is named nearly as the definition's form is.
const CHILD: &str = "from lib.D use N, z, f\n\npub zero : Id N (f z) z\nunfolding f\nzero = refl\n\n\
                     pub record «unfold» : Type 1 where\n  pub 0 : Type 0\n  pub 1 : Type 0\n";

const PRIVATE_TOO: &str = "Write `use lib.D.f` (`lib.D` also has a name `f`, which is private)";

fn d(mods: &str, marks: &str) -> String {
    format!("pub mod K\n{mods}\n{N}{TWO}{}{Y}", F.replace("pub ", marks))
}

fn said(d: &str, from: (&str, &str), text: &str) -> Vec<(String, String)> {
    let files = [
        LIB,
        ("src/D.antt", d),
        ("src/D/K.antt", X),
        ("src/D/f.antt", CHILD),
        ("src/X.antt", "pub use lib.D as DD\n"),
    ];
    said_alone_and_beside_a_mention_of_d("a-definition-beside-a-child", &files, from, text)
}

/// The name alone and in a list is the definition; before a dot, and on a line with no list, it is the child.
#[test]
fn each_form_of_the_name_means_one_of_the_two() {
    let d = d("pub mod f\n", "pub ");
    for from in [BELOW_D, BESIDE_D] {
        for (header, at) in D_AS_WRITTEN {
            let text = format!("{header}t : Id {at}.N ({at}.f {at}.z) {at}.z\nt = {at}.f.zero\n");
            assert_eq!(said(&d, from, &text), [], "{text}");
        }
        for at in ["lib.D", "lib.X.DD"] {
            let (child, items) = (format!("use {at}.f\n"), format!("from {at} use N, z, f\n"));
            for lines in [format!("{child}{items}"), format!("{items}{child}")] {
                let text = format!("{lines}\nt : Id N (f z) z\nt = f.zero\n");
                assert_eq!(said(&d, from, &text), [], "{text}");
            }
        }
    }
    // (a private child bars no way to the definition)
    let text = "from lib.D use N, z, f\n\nt : N\nt = f z\n";
    assert_eq!(said(&self::d("mod f\n", "pub "), BESIDE_D, text), []);
}

#[test]
fn a_function_of_a_mutual_block_or_of_a_module_block_and_an_axiom_share_too() {
    let d = format!(
        "pub mod a\npub mod b\npub mod c\nuse a\n\n{N}mutual\n  pub a : N → N\n  a z = z\n  a (s n) = o n\n\n  o : N → N\n  o z = z\n  o (s n) = a n\n\n\
         mod _ (A : Type 0) where\n  pub b : A → A\n  b x = x\n\naxiom pub c : N\n"
    );
    let reader =
        "use lib.D.b\nfrom lib.D use N, a, b, c\n\nt : N\nt = b N (a c)\n\nu : Type 1\nu = b.x\n";
    let mut files = vec![LIB, ("src/D.antt", &*d), ("src/Z.antt", reader)];
    files.extend(["src/D/a.antt", "src/D/b.antt", "src/D/c.antt"].map(|file| (file, X)));
    let tree = Tree::new("blocks-beside-children", &files);
    for cache in [false, true, true] {
        let refused = refused_in(&tree, &["Z"], cache).into_iter();
        // (the list has all that is not admitted, and so the axiom)
        let names: Vec<String> = refused.map(|(name, _)| name).collect();
        assert_eq!(names, ["lib.D.c"]);
    }
}

/// Before a dot the name is the child's in the module itself too, and inside the definition. A `where` function of that name hides the child.
#[test]
fn the_definition_may_be_built_on_the_child() {
    let child = "abbrev pub T : Type 1\nT = Type 0\n\nabbrev pub t : T\nt = Unit {0}\n";
    for (text, refused) in [
        ("f : f.T\nf = f.t\n\ng : f.T\ng = f\n", &[][..]),
        ("f : f.T\nf = h\n  where\n    h : f.T\n    h = f.t\n", &[]),
        (
            "g : f.T\ng = f\n  where\n    f : Type 0\n    f = f.t\n",
            &["lib.D.g"],
        ),
    ] {
        let d = format!("mod f\n\n{text}");
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let tree = Tree::new("built-on-the-child", &files);
        let said = refused_in(&tree, &["D"], false);
        let names: Vec<&str> = said.iter().map(|(name, _)| &**name).collect();
        assert_eq!(names, refused, "{text}{said:?}");
    }
}

/// What has members, a constructor, a rule set and an item that a line brings stay refused.
#[test]
fn nothing_else_shares_with_a_child() {
    for text in [
        "data f : Type 0 where\n  c : f\n",
        "record f : Type 1 where\n  x : Type 0\n",
        "data T : Type 0 where\n  f : T\n",
        "ruleset f = (refl)\n",
        "from lib.D.f use f\n",
    ] {
        let d = format!("pub mod f\n{text}");
        let child = "pub f : Type 1\nf = Type 0\n";
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let c = check_file(&Tree::new("no-sharing", &files), "src/D.antt");
        let refused = c.decls.iter().find_map(|d| d.errors.first());
        let words = c.stopped.as_ref().or(refused).expect(text).words();
        assert!(
            words.starts_with("`f` is already a name of this module"),
            "{text}{words}"
        );
    }
}

#[test]
fn a_name_in_braces_is_told_what_it_met() {
    let stopped = |files: &[(&str, &str)], file: &str| {
        let c = check_file(&Tree::new("in-braces", files), file);
        c.stopped.expect("refused").words().into_owned()
    };
    let private = d("pub mod f\n", "");
    for (line, words) in [
        ("from lib.D use K\n", "Write `use lib.D.K`"),
        ("from lib.D use f\n", PRIVATE_TOO),
        ("use lib.D.f\nfrom lib.D use f\n", PRIVATE_TOO),
    ] {
        let files = [
            LIB,
            ("src/D.antt", &*private),
            ("src/D/K.antt", X),
            ("src/D/f.antt", CHILD),
            ("src/Z.antt", line),
        ];
        let said = stopped(&files, "src/Z.antt");
        assert!(said.contains(words), "{line}{said}");
    }
    // (the module above imports the file, so it cannot be asked)
    let files = [
        LIB,
        ("src/D.antt", "pub mod A\npub mod B\npub from A use x\n"),
        ("src/D/A.antt", &format!("from lib.D use B\n\n{X}")),
        ("src/D/B.antt", Y),
    ];
    let said = stopped(&files, "src/D/A.antt");
    let advice = "If the child module `lib.D.B` is meant, write `use lib.D.B`";
    assert!(said.ends_with(advice), "{said}");
    // (a library that is not mounted bars its children too)
    let files = [
        (
            "antt-project.json",
            r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
        ),
        (
            "facade/antt-project.json",
            r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
        ),
        ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#),
        ("deep/p.antt", X),
        ("facade/m.antt", "pub from deep.p use x\n"),
        ("app/R.antt", "from facade.m use x\npub from deep use p\n"),
