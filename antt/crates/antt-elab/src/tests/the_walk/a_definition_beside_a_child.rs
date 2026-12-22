













                     pub record «unfold» : Type 1 where\n  pub 0 : Type 0\n  pub 1 : Type 0\n";
                "{reader}{d}{c}: {said:?}"
                "{reader}{what}: {said:?}"
                ("src/D.antt", ""),
                ("src/D.antt", &d("", "pub ")),
                ("src/D/C.antt", ""),
                ("src/D/K.antt", X),
                ("src/E.antt", X),
                ("src/N.antt", N),
                ("src/V.antt", &fits),
                ("src/W.antt", &other),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/Z.antt", &reader),
                ("src/Z.antt", &reader),
                (false, _) => drop(std::fs::remove_file(child)),
                (true, false) => std::fs::write(child, X).unwrap(),
                (true, true) => std::fs::write(child, format!("use lib.Z\n\n{X}")).unwrap(),
                assert_eq!(said(&d, from, &text), [], "{text}");
                let text = format!("{lines}\nt : Id N (f z) z\nt = f.zero\n");
                LIB,
                LIB,
                said[0] == said[1] && said[0] == said[2] && said[0].len() == refused,
                said[0] == said[1] && said[0].iter().map(|it| &it.0).eq(refused),
            "",
            "",
            "",
            "antt-project.json",
            "facade/antt-project.json",
            "from lib.N use N, z\n\npub record P : Type 1 where\n  pub x : {ty}\n\npub p : P\np = record {{ x = {value} }}\n"
            "g : f.T\ng = f\n  where\n    f : Type 0\n    f = f.t\n",
            "pub mod C\n\npub data p : Type 0 where\n  x : p\n",
            "pub mod C\n\npub record p : Type 1 where\n  pub x : Type 0\n",
            "pub mod C\npub from lib.D.C use *\n",
            "pub mod C\npub from lib.V use p\npub use lib.E as p\n",
            "pub use lib.E as p\npub from lib.V use p\n",
            "{text}{words}"
            &[
            &[
            &["lib.D.g"],
            &format!("a-child-comes-beside-a-definition-{k}"),
            &format!("a-path-to-a-value-{k}"),
            ("src/D.antt", &*private),
            ("src/D/f.antt", CHILD),
            ("src/D/K.antt", X),
            ("src/Z.antt", line),
            );
            );
            ],
            ],
            assert!(
            assert!(
            assert_eq!(said(&d, from, &text), [], "{text}");
            both,
            both,
            for lines in [format!("{child}{items}"), format!("{items}{child}")] {
            let (child, items) = (format!("use {at}.f\n"), format!("from {at} use N, z, f\n"));
            let child = tree.path("src/D/p.antt");
            let said = [true, false, true].map(|cache| refused_in(&tree, &["Z"], cache));
            let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
            let text = format!("{header}t : Id {at}.N ({at}.f {at}.z) {at}.z\nt = {at}.f.zero\n");
            LIB,
            match (d.contains("mod p"), d.contains("needs Z")) {
            r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
            r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
            std::fs::write(tree.path("src/D.antt"), d).unwrap();
            std::fs::write(tree.path("src/D/C.antt"), c).unwrap();
            t,
            t,
            words.starts_with("`f` is already a name of this module"),
            }
            }
         mod _ (A : Type 0) where\n  pub b : A → A\n  b x = x\n\naxiom pub c : N\n"
        "data f : Type 0 where\n  c : f\n",
        "data T : Type 0 where\n  f : T\n",
        "from lib.D.f use f\n",
        "pub mod a\npub mod b\npub mod c\nuse a\n\n{N}mutual\n  pub a : N → N\n  a z = z\n  a (s n) = o n\n\n  o : N → N\n  o z = z\n  o (s n) = a n\n\n\
        "record f : Type 1 where\n  x : Type 0\n",
        "ruleset f = (refl)\n",
        "use lib.D.b\nfrom lib.D use N, a, b, c\n\nt : N\nt = b N (a c)\n\nu : Type 1\nu = b.x\n";
        (
        (
        (
        (
        (
        (
        (
        ("app/R.antt", "from facade.m use x\npub from deep use p\n"),
        ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#),
        ("deep/p.antt", X),
        ("f : f.T\nf = f.t\n\ng : f.T\ng = f\n", &[][..]),
        ("f : f.T\nf = h\n  where\n    h : f.T\n    h = f.t\n", &[]),
        ("facade/m.antt", "pub from deep.p use x\n"),
        ("from lib.D use f\n", PRIVATE_TOO),
        ("from lib.D use K\n", "Write `use lib.D.K`"),
        ("pub mod C\npub from lib.D.C use *\n", &fits, &[]),
        ("pub mod C\npub from lib.D.C use *\n", &fits, &[]),
        ("pub mod C\npub from lib.D.C use *\n", &other, both),
        ("pub mod C\npub from lib.V use p\n", "", &[]),
        ("pub mod C\npub from lib.V use p\n", "", &[]),
        ("pub mod C\npub from lib.W use p\n", "", both),
        ("src/A.antt", "mod P\npub from P.Q use x\n"),
        ("src/A/P.antt", "pub mod Q\n"),
        ("src/A/P/Q.antt", X),
        ("src/D.antt", "pub mod A\npub mod B\npub from A use x\n"),
        ("src/D.antt", &*d),
        ("src/D.antt", d),
        ("src/D.antt", d),
        ("src/D/A.antt", &format!("from lib.D use B\n\n{X}")),
        ("src/D/B.antt", Y),
        ("src/D/f.antt", CHILD),
        ("src/D/f.antt", CHILD),
        ("src/D/f.antt", X),
        ("src/D/K.antt", X),
        ("src/D/K.antt", X),
        ("src/X.antt", "pub use lib.D as DD\n"),
        ("src/Z.antt", "from lib.A use x\nfrom lib.A.P use Q\n"),
        ("src/Z.antt", reader),
        ("src/Z.antt", text),
        ("use lib.D.f\nfrom lib.D use f\n", PRIVATE_TOO),
        (&format!("mod p\n{own}"), "", t),
        (&format!("pub mod p -- needs Z\n{own}"), "", t),
        (&format!("pub mod p\n{own}"), "", t),
        (&own, "", &[]),
        (&own, "", &[]),
        (&own, "", &[]),
        (&own, "", &[]),
        (&own, "", &[]),
        )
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
        // (a child that the reader cannot have: it is private, or it needs the reader)
        // (the list has all that is not admitted, and so the axiom)
        ];
        all("as laid", 1);
        all("the child has come", 0);
        all("the child has gone", 1);
        assert!(
        assert!(said.contains(words), "{line}{said}");
        assert_eq!(names, ["lib.D.c"]);
        assert_eq!(names, refused, "{text}{said:?}");
        c.stopped.expect("refused").words().into_owned()
        for (d, c, refused) in states {
        for (header, at) in D_AS_WRITTEN {
        for at in ["lib.D", "lib.X.DD"] {
        format!(
        let all = |what: &str, refused: usize| {
        let c = check_file(&Tree::new("in-braces", files), file);
        let c = check_file(&Tree::new("no-sharing", &files), "src/D.antt");
        let child = "pub f : Type 1\nf = Type 0\n";
        let d = format!("mod f\n\n{text}");
        let d = format!("pub mod f\n{text}");
        let files = [
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let names: Vec<&str> = said.iter().map(|(name, _)| &**name).collect();
        let names: Vec<String> = refused.map(|(name, _)| name).collect();
        let reader = format!("{header}t : Id {at}.N ({at}.f {at}.z) {at}.z\nt = {at}.f.zero\n");
        let reader = format!("{header}t : lib.N.N\nt = {at}.p.x\n\nu : lib.N.N\nu = ({at}.p).x\n");
        let refused = c.decls.iter().find_map(|d| d.errors.first());
        let refused = refused_in(&tree, &["Z"], cache).into_iter();
        let said = refused_in(&tree, &["D"], false);
        let said = stopped(&files, "src/Z.antt");
        let tree = Tree::new(
        let tree = Tree::new(
        let tree = Tree::new("built-on-the-child", &files);
        let words = c.stopped.as_ref().or(refused).expect(text).words();
        LIB,
        LIB,
        LIB,
        LIB,
        LIB,
        std::fs::remove_file(tree.path("src/D/f.antt")).unwrap();
        std::fs::write(tree.path("src/D.antt"), d("", "pub ")).unwrap();
        std::fs::write(tree.path("src/D.antt"), d("pub mod f\n", "pub ")).unwrap();
        std::fs::write(tree.path("src/D/f.antt"), CHILD).unwrap();
        }
        }
        }
        };
    );
    // (a library that is not mounted bars its children too)
    // (a private child bars no way to the definition)
    // (so does a private module)
    // (the module above imports the file, so it cannot be asked)
    // (the text of `lib.D`, that of its child `C`, and what is then refused)
    // (with the definition alone, the name is read as a projection from it)
    ] {
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    assert!(notes.contains("add `use lib.D.f`"), "{notes}");
    assert!(said.ends_with("it wants `pub mod P` in `lib.A`"), "{said}");
    assert!(said.ends_with("not from what those mount)"), "{said}");
    assert!(said.ends_with(advice), "{said}");
    assert!(said[0] == said[1] && said[0].len() == 2, "{said:?}");
    assert_eq!(refused_in(&tree, &["Z"], true), []);
    assert_eq!(said(&self::d("mod f\n", "pub "), BESIDE_D, text), []);
    files.extend(["src/D/a.antt", "src/D/b.antt", "src/D/c.antt"].map(|file| (file, X)));
    for (k, (header, at)) in D_AS_WRITTEN.into_iter().enumerate() {
    for (k, (header, at)) in D_AS_WRITTEN.into_iter().enumerate() {
    for (line, words) in [
    for (text, refused) in [
    for cache in [false, true, true] {
    for from in [BELOW_D, BESIDE_D] {
    for text in [
    format!("pub mod K\n{mods}\n{N}{TWO}{}{Y}", F.replace("pub ", marks))
    let (fits, other) = (p("N", "z"), p("Type 0", "N"));
    let (t, both): (&[&str], &[&str]) = (&["lib.Z.t"], &["lib.Z.t", "lib.Z.u"]);
    let advice = "If the child module `lib.D.B` is meant, write `use lib.D.B`";
    let c = check_file(&Tree::new("alone", &files), "src/Z.antt");
    let child = "abbrev pub T : Type 1\nT = Type 0\n\nabbrev pub t : T\nt = Unit {0}\n";
    let d = "pub mod f\n\npub f : Type 1\nf = Type 0\n";
    let d = d("pub mod f\n", "pub ");
    let d = d("pub mod f\n", "pub ");
    let d = format!(
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let mut files = vec![LIB, ("src/D.antt", &*d), ("src/Z.antt", reader)];
    let notes = format!("{:?}", c.decls[0].notes);
    let own = format!("pub mod C\n{fits}");
    let p = |ty: &str, value: &str| {
    let private = d("pub mod f\n", "");
    let reader =
    let reader = "from lib.D use f\nuse lib.D.f\n\npub t : Type 1\nt = f.x\n";
    let record = "pub mod f\n\npub record f : Type 1 where\n  pub x : Type 0\n";
    let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
    let said = stopped(&files, "app/R.antt");
    let said = stopped(&files, "src/D/A.antt");
    let said = stopped(&files, "src/Z.antt");
    let states: [(&str, &str, &[&str]); 18] = [
    let stopped = |files: &[(&str, &str)], file: &str| {
    let text = "from lib.D use N, z, f\n\nt : Id N (f z) z\nt = f.zero\n";
    let text = "from lib.D use N, z, f\n\nt : N\nt = f z\n";
    let tree = Tree::new("a-refused-record", &files);
    let tree = Tree::new("blocks-beside-children", &files);
    said_alone_and_beside_a_mention_of_d("a-definition-beside-a-child", &files, from, text)
    std::fs::write(tree.path("src/D.antt"), record).unwrap();
    }
    }
    }
    }
    }
    }
    }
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
//! A definition that is spelled like a child of its module.
/// `D.p.x` is a field of `D.p` only while that is a definition with no members and no module of its name beside it. A reader that was admitted is read again when
/// Before a dot the name is the child's in the module itself too, and inside the definition. A `where` function of that name hides the child.
/// It has helpers of each kind, which the kernel names below `lib.D.f`.
/// The child comes and goes under a reader whose refusal is kept, and the table of the module above stays as it is.
/// The child: it unfolds the definition, and has a field that is named nearly as the definition's form is.
/// The definition turns into a record, which is refused and whose field is spelled like an item of the child: a reader's declaration is not taken from its record.
/// The name alone and in a list is the definition; before a dot, and on a line with no list, it is the child.
/// this moves: `t` writes the name tight, `u` in brackets.
/// What has members, a constructor, a rule set and an item that a line brings stay refused.
const CHILD: &str = "from lib.D use N, z, f\n\npub zero : Id N (f z) z\nunfolding f\nzero = refl\n\n\
const F: &str = "pub f : N → N\nf z = z\nf (s n) = go n\n  where\n    go : N → N\n    go m = unfold two in two\n\n";
const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
const PRIVATE_TOO: &str = "Write `use lib.D.f` (`lib.D` also has a name `f`, which is private)";
const TWO: &str = "pub two : N\ntwo = s (s z)\n\n";
fn a_child_that_comes_beside_a_definition_is_seen_over_a_cache() {
fn a_function_of_a_mutual_block_or_of_a_module_block_and_an_axiom_share_too() {
fn a_name_in_braces_is_told_what_it_met() {
fn a_refused_records_field_is_not_taken_for_the_childs_item() {
fn d(mods: &str, marks: &str) -> String {
fn each_form_of_the_name_means_one_of_the_two() {
fn nothing_else_shares_with_a_child() {
fn said(d: &str, from: (&str, &str), text: &str) -> Vec<(String, String)> {
fn the_definition_may_be_built_on_the_child() {
fn what_a_path_to_a_value_means_is_seen_to_move_over_a_cache() {
use super::*;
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
