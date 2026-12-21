// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The scope checker's findings as data (`crate::matter::scope`): what a Rust caller gets of a refused leaf of a `use` line, and, in the table at the end, of a refused declaration, pattern,
//! binder or term. EVERY FIELD OF EACH VARIANT IS ASSERTED: nothing else reads those that no word prints. (Those of a plug-in's syntax: `super::plugin`. That of a `use` line that is given as data: `super::attack_priv`.)

use crate::hash::Map;
use crate::matter::scope::{
    Assoc, Came, Finding, Hint, Leaf, ModuleBrought, NoItem, PrimHint, ToBring, ToBringTheModule,
    WhyTheyClash,
};
use crate::matter::{Matter, NamedItem, NamedModule};
use crate::message::{Since, WhyNot};
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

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

/// What stopped `entry`, or else the first error of its first declaration that has one: the text at the error's place, its code, its words, and the finding.
#[track_caller]
fn found(
    files: &[(&str, &str)],
    name: &str,
    entry: &str,
) -> (String, &'static str, String, Finding) {
    let c = run_as(files, name, entry);
    let e = (c.stopped.as_ref())
        .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
        .unwrap_or_else(|| panic!("not refused: {entry}"));
    let Some(matter @ Matter::Scope(finding)) = e.message.matter() else {
        panic!("no matter of the scope checker's: {}", e.words())
    };
    assert_eq!(matter.kind(), e.kind, "{entry}");
    assert!(!e.reclassed(), "{entry}");
    assert_eq!(
        e.message.since(),
        Since::Whole,
        "{entry}: {:?}: {}",
        e.message.changed_by(),
        e.words()
    );
    (
        e.span.text(entry).to_string(),
        matter.code(),
        e.message.finding(),
        (**finding).clone(),
    )
}

/// (whole, module, spelled)
fn item(item: &NamedItem) -> (Option<&str>, Option<&str>, &str) {
    assert!(!item.is_out_of_reach());
    (item.whole(), item.module(), item.spelled())
}

/// (whole, spelled)
fn module(module: &NamedModule) -> (Option<&str>, &str) {
    assert_eq!(module.0.module(), None);
    assert!(!module.0.is_out_of_reach());
    (module.0.whole(), module.0.spelled())
}

/// A leaf's fields in the order in which they are declared, the flags as letters: `p`ublic, `u`nfoldable, `s`yntax; it is to bring a module (`b`, as a bare path does) or an `i`tem; it came as
/// `d`ata, and else is written.
#[track_caller]
#[expect(clippy::type_complexity, reason = "a row of a table in a test")]
fn leaf<'l>(
    leaf: &'l Leaf,
    entry: &'l str,
) -> (
    (Option<&'l str>, &'l str),
    &'l str,
    Option<&'l str>,
    String,
    &'l str,
    (Option<&'l str>, &'l str),
    (Option<&'l str>, Option<&'l str>, &'l str),
) {
    assert_eq!(item(&leaf.path).0, None);
    let flags = [
        (leaf.public, 'p'),
        (leaf.unfoldable, 'u'),
        (leaf.syntax, 's'),
        (leaf.to_bring == Some(ToBring::AModule), 'b'),
        (leaf.to_bring == Some(ToBring::AnItem), 'i'),
        (leaf.came == Came::AsData, 'd'),
    ];
    (
        module(&leaf.taken_from),
        leaf.path.spelled(),
        leaf.renamed.as_ref().map(|new| item(new).2),
        (flags.iter().filter(|(on, _)| *on).map(|(_, c)| *c)).collect(),
        leaf.module_at.text(entry),
        module(&leaf.stood_in),
        item(&leaf.name),
    )
}

/// Of a line that brings one name: (marks as letters, the module and the path by which the line names it, the name, its new name).
fn line(line: &crate::message::Import) -> (String, (&str, &str), &str, Option<&str>) {
    let marks = [(line.unfoldable, 'u'), (line.public, 'p')];
    let [name] = &line.names[..] else {
        panic!("{line:?}")
    };
    assert_eq!((&line.renamed, &line.module_as), (&None, &None));
    (
        (marks.iter().filter(|(on, _)| *on).map(|(_, c)| *c)).collect(),
        (&line.module, &line.path),
        name,
        line.name_as.as_deref(),
    )
}

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data M : Type 0 where\n  z : M\n\npub data W : Type 0 where\n  below : W\n\npub record R : Type 0 where\n  pub f : N\n\nhelper : N\nhelper = z\n\nunfoldable pub open-two : N\nopen-two = s (s z)\n\npub shut-two : N\nshut-two = s (s z)\n";

fn lib() -> [(&'static str, &'static str); 7] {
    [
        (
            "L",
            "pub mod A\npub mod Mid\npub mod Q\npub mod Top\npub mod two\n",
        ),
        (
            "L.A",
            Box::leak(format!("pub mod Sub\n{A}").into_boxed_str()),
        ),
        ("L.A.Sub", ""),
        // (it passes a type on alone, a module under another name, and a module without `pub`)
        (
            "L.Mid",
            "pub from L.A use N\npub use L.A as AA\nuse L.two\n",
        ),
        // (an item and a module of one spelling)
        (
            "L.Q",
            "unfoldable pub from L.A use open-two as two\npub use L.two\n",
        ),
        ("L.Top", "pub use L.Mid as MM\n"),
        ("L.two", "pub data two : Type 0 where\n"),
    ]
}

#[test]
fn what_is_private_is_not_passed_on() {
    // an item
    let entry = "pub from L.A use helper as h\n";
    let (at, code, words, finding) = found(&lib(), "L.A.Sub", entry);
    let Finding::PrivateIsNotPassedOn {
        leaf: l, module: m, ..
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!((&*at, code), ("helper", "pub-use-of-what-is-private"));
    assert_eq!(
        leaf(l, entry),
        (
            (Some("L.A"), "L.A"),
            "helper",
            Some("h"),
            "pi".into(),
            "L.A",
            (Some("L.A"), "L.A"),
            (Some("L.A.helper"), Some("L.A"), "helper"),
        )
    );
    assert_eq!(*m, None);
    assert_eq!(
        words,
        "`helper` is private to `L.A` and the modules below it, so `pub use` cannot pass it on: it wants `pub` where `L.A` declares it or brings it in"
    );
    // a row that denotes a module, which the file sees since it stands below
    let files = [
        ("L", "pub mod Mid\npub mod two\n"),
        ("L.Mid", "pub mod Sub\nuse L.two\n"),
        ("L.Mid.Sub", ""),
        ("L.two", ""),
    ];
    let entry = "pub use L.Mid.two\n";
    let (at, _, words, finding) = found(&files, "L.Mid.Sub", entry);
    let Finding::PrivateIsNotPassedOn {
        leaf: l, module: m, ..
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(at, "L.Mid.two");
    assert_eq!(
        leaf(l, entry),
        (
            (Some("L.Mid"), "L.Mid"),
            "two",
            None,
            "pb".into(),
            "L.Mid",
            (Some("L.Mid"), "L.Mid"),
            (None, None, "two"),
        )
    );
    assert_eq!(m.as_ref().map(module), Some((Some("L.two"), "two")));
    assert!(words.starts_with("`two` is private to `L.Mid`"), "{words}");
    // the same row asked for in a list, where the table has no item of that spelling: told first of what the line with no list would be refused for
    let entry = "pub from L.Mid use two\n";
    let (at, _, says, finding) = found(&files, "L.Mid.Sub", entry);
    let Finding::PrivateIsNotPassedOn {
        leaf: l, module: m, ..
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(at, "two");
    let l = leaf(l, entry);
    assert_eq!(
        (l.0, l.1, &*l.3, l.5, l.6),
        (
            (Some("L.Mid"), "L.Mid"),
            "two",
            "pi",
            (Some("L.Mid"), "L.Mid"),
            (None, None, "two")
        )
    );
    assert_eq!(m.as_ref().map(module), Some((Some("L.two"), "two")));
    assert_eq!(says, words);
}

#[test]
fn unfoldable_wants_a_definition_whose_body_the_line_may_pass_on() {
    // a module, beside a definition of its spelling
    let entry = "unfoldable pub use L.Q.two\n";
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let Finding::UnfoldableModuleBesideAnItem {
        leaf: l,
        module: m,
        write,
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (&*at, code),
        ("L.Q.two", "unfoldable-use-of-a-module-that-shares-its-name")
    );
    assert_eq!(
        leaf(l, entry),
        (
            (Some("L.Q"), "L.Q"),
            "two",
            None,
            "pub".into(),
            "L.Q",
            (Some("L.Q"), "L.Q"),
            (Some("L.A.open-two"), Some("L.A"), "two"),
        )
    );
    assert_eq!(module(m), (Some("L.two"), "two"));
    assert_eq!(line(write), ("up".into(), ("L.Q", "L.Q"), "two", None));
    assert_eq!(
        words,
        "`two` is a module here, since `use a.b` brings a module, and only a definition has a body to unfold. For the item `two` that module `L.Q` has too, write `unfoldable pub from L.Q use two`"
    );
    // a module alone, reached through a row
    let entry = "unfoldable use L.Top.MM.AA\n";
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let Finding::UnfoldableModule { leaf: l, module: m } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!((&*at, code), ("L.Top.MM.AA", "unfoldable-use-of-a-module"));
    let l = leaf(l, entry);
    assert_eq!(
        (l.0, l.1, &*l.3, l.5, l.6),
        (
            (Some("L.Top"), "L.Top"),
            "MM.AA",
            "ub",
            (Some("L.Mid"), "L.Mid"),
            (None, None, "AA")
        )
    );
    assert_eq!(module(m), (Some("L.A"), "AA"));
    assert_eq!(
        words,
        "`AA` is a module: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word"
    );
    // a module alone, asked for in a list
    let entry = "unfoldable from L.Mid use AA\n";
    let (at, code, says, finding) = found(&lib(), "M", entry);
    let Finding::UnfoldableModule { leaf: l, module: m } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!((&*at, code), ("AA", "unfoldable-use-of-a-module"));
    let l = leaf(l, entry);
    assert_eq!(
        (l.1, &*l.3, l.5, l.6),
        ("AA", "ui", (Some("L.Mid"), "L.Mid"), (None, None, "AA"))
    );
    assert_eq!(module(m), (Some("L.A"), "AA"));
    assert_eq!(says, words);
    // no definition: a type; two constructors of one spelling, which have no one whole name; a field, which is a member
    for (written, name, whole) in [
        ("N", "N", Some("L.A.N")),
        ("z", "z", None),
        ("R.f", "f", Some("L.A.R.f")),
    ] {
        let entry = format!("unfoldable from L.A use {written}\n");
        let (_, code, words, finding) = found(&lib(), "M", &entry);
        let Finding::UnfoldableNoDefinition { leaf: l } = &finding else {
            panic!("{finding:?}")
        };
        assert_eq!(code, "unfoldable-use-of-no-definition");
        let l = leaf(l, &entry);
        assert_eq!(
            (l.1, &*l.3, l.5, l.6),
            (
                written,
                "ui",
                (Some("L.A"), "L.A"),
                (whole, whole.map(|_| "L.A"), name)
            )
        );
        assert_eq!(
            words,
            format!(
                "`{name}` is not a definition: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word"
            )
        );
    }
    // a definition that is not marked, from outside and from below
    let entry = "unfoldable from L.A use shut-two\n";
    let (_, code, words, finding) = found(&lib(), "M", entry);
    let Finding::UnfoldableNotFromHere { leaf: l } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "unfoldable-use-of-what-does-not-unfold-here");
    assert_eq!(
        leaf(l, entry).6,
        (Some("L.A.shut-two"), Some("L.A"), "shut-two")
    );
    assert_eq!(
        words,
        "`shut-two` cannot be unfolded from here, so `unfoldable` has nothing to pass on: module `L.A` does not mark it `unfoldable`. Give it a line of its own, without the mark"
    );
    let (_, code, words, finding) = found(&lib(), "L.A.Sub", entry);
    let Finding::UnfoldableOnlyBelow { leaf: l } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "unfoldable-use-of-what-unfolds-only-below");
    assert_eq!(
        (leaf(l, entry).5, leaf(l, entry).6),
        (
            (Some("L.A"), "L.A"),
            (Some("L.A.shut-two"), Some("L.A"), "shut-two")
        )
    );
    assert_eq!(
        words,
        "`shut-two`: remove `unfoldable` from this line, or mark it `unfoldable` in module `L.A` (`L.A` does not mark it, so only `L.A` and the modules below it may unfold it; this module may do so without the word, and cannot pass that right on)"
    );
}

#[test]
fn a_name_that_a_module_does_not_offer() {
    // nothing is known of it
    let entry = "from L.Mid.AA use nope\n";
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let Finding::NoSuchName {
        leaf: l,
        refused,
        hint,
        glob,
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!((&*at, code), ("nope", "module-has-no-such-name"));
    assert_eq!(
        leaf(l, entry),
        (
            (Some("L.Mid"), "L.Mid"),
            "AA.nope",
            None,
            "i".into(),
            "L.Mid",
            (Some("L.A"), "L.A"),
            (None, None, "nope"),
        )
    );
    assert_eq!(
        (&*refused.written, refused.from.as_deref(), &refused.why),
        ("L.Mid.AA", Some("M"), &WhyNot::no_such_name("L.A", "nope"))
    );
    assert_eq!((hint, glob), (&None, &None));
    assert_eq!(
        words,
        "module `L.Mid.AA` has no `nope` that can be named from here"
    );
    // it is private
    let (_, _, words, finding) = found(&lib(), "M", "from L.A use helper\n");
    let Finding::NoSuchName { hint, glob, .. } = &finding else {
        panic!("{finding:?}")
    };
    let Some(Hint::PrivateTo { module: m }) = hint.as_deref() else {
        panic!("{hint:?}")
    };
    assert_eq!((module(m), glob), ((Some("L.A"), "L.A"), &None));
    assert_eq!(
        words,
        "module `L.A` has no `helper` that can be named from here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in"
    );
    // a star in marks
    let (_, _, words, finding) = found(&lib(), "M", "from L.A use «*»\n");
    let Finding::NoSuchName { hint, glob, .. } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (hint, glob.as_deref().map(module)),
        (&None, Some((Some("L.A"), "L.A")))
    );
    assert_eq!(
        words,
        "module `L.A` has no `*` that can be named from here. Here `*` is a name like any other. A glob is written `from L.A use *`, and is for a module below the file's own"
    );
}

#[test]
fn a_name_that_prim_does_not_offer() {
    // at a leaf
    let of_prim = |entry: &str| {
        let (_, _, words, finding) = found(&[], "M", entry);
        let Finding::NoSuchName { hint, .. } = finding else {
            panic!("{finding:?}")
        };
        match hint.map(|hint| *hint) {
            Some(Hint::OfPrim { hint }) => (hint, words),
            other => panic!("{other:?}"),
        }
    };
    let (hint, words) = of_prim("from Prim use Native\n");
    assert_eq!(hint, PrimHint::NoSuchExtension);
    assert_eq!(
        words,
        "module `Prim` has no `Native` that can be named from here (a `Prim.Native.…` module belongs to a native extension, and antt found none by this path: bring it in by a line, as in `use Prim.Native.Nat`, and write its names as `Nat.…`)"
    );
    let (hint, words) = of_prim("from Prim use Lem\n");
    let PrimHint::BelongsToTheAxiomModule { name, add } = &hint else {
        panic!("{hint:?}")
    };
    assert_eq!(
        item(name),
        (Some("Prim.Axiom.Lem"), Some("Prim.Axiom"), "Lem")
    );
    assert_eq!(*add, crate::message::Import::of("Prim.Axiom", "Lem"));
    assert_eq!(
        words,
        "module `Prim` has no `Lem` that can be named from here (`Lem` is the built-in module `Prim.Axiom`'s, not `Prim`'s: `from Prim.Axiom use Lem`)"
    );
    let (hint, words) = of_prim("from Prim use nope\n");
    assert_eq!(hint, PrimHint::PrimIsThePrelude);
    assert_eq!(
        words,
        "module `Prim` has no `nope` that can be named from here (`Prim` is the built-in prelude, open in every file; a library cannot have a module of that name — a `src/Prim.antt` is refused)"
    );
}

/// A `use` line that a refusal says to write is spelled once the whole text has been read: behind `package.` where the text's own scope covers the line's first name.
/// The line that the finding holds is spelled with the sentence's. Each row: a text that is refused; a declaration more, which covers the first name of the line to
/// write; that line without the declaration, and with it.
#[test]
fn a_line_to_write_is_spelled_in_the_data_as_in_the_words() {
    let files = [
        (
            "L.A",
            "pub data N : Type 0 where\n  z : N\n\npub tight : N\ntight = z\n",
        ),
        (
            "L.Ops",
            "pub data M : Type 0 where\n  y : M\n\npub ◌+◌ : M → M → M\na + b = a\n",
        ),
    ];
    for (header, covers, plain, behind_package) in [
        (
            "from Prim use Lem\n",
            "data Prim : Type 0 where\n  p : Prim\n",
            "from Prim.Axiom use Lem",
            "from package.Prim.Axiom use Lem",
        ),
        (
            "use L.A as Q\nuse L.Ops as Q\n",
            "data L : Type 0 where\n  l : L\n",
            "use L.Ops as …",
            "use package.L.Ops as …",
        ),
        // (a name that nothing binds: a module has it; the axiom module has it; it is a part of an operator that a module has; the nearest name is a module's)
        (
            "use package.L.A\n\nt : A.N\nt = tight\n",
            "L : A.N\nL = A.z\n",
            "from L.A use tight",
            "from package.L.A use tight",
        ),
        (
            "t : Type 1\nt = Lem\n",
            "Prim : Type 1\nPrim = Type 0\n",
            "from Prim.Axiom use Lem",
            "from package.Prim.Axiom use Lem",
        ),
        (
            "from package.L.Ops use M, y\n\nt : M\nt = y + y\n",
            "L : M\nL = y\n",
            "from L.Ops use ◌+◌",
            "from package.L.Ops use ◌+◌",
        ),
        (
            "use package.L.A\n\nt : A.N\nt = tihgt\n",
            "L : A.N\nL = A.z\n",
            "from L.A use tight",
            "from package.L.A use tight",
        ),
    ] {
        for (entry, line) in [
            (header.to_string(), plain),
            (format!("{header}\n{covers}"), behind_package),
        ] {
            let c = run_as(&files, "L.Main", &entry);
            let e = (c.stopped.as_ref())
                .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
                .expect(&entry);
            assert!(e.words().contains(&format!("`{line}`")), "{}", e.words());
            let matter = super::matter_term::short(e, &entry).to_string();
            assert!(
                matter.contains(&format!(r#""line":"{line}""#)),
                "{entry}: {matter}"
            );
        }
    }
}

/// With and without a declaration more that has the module before the last name fetched: the same finding.
#[test]
fn a_dotted_name_that_is_all_a_modules_path() {
    for more in ["", "\ny : Type 0\ny = L.A.N\n"] {
        let entry = format!("x : Type 0\nx = L.A.Sub\n{more}");
        let (at, code, words, finding) = found(&lib(), "M", &entry);
        let Finding::NameIsAModule { written, module: m } = &finding else {
            panic!("{finding:?}")
        };
        assert_eq!((&*at, code), ("L.A.Sub", "name-is-a-module"));
        assert_eq!(item(written), (None, None, "L.A.Sub"));
        assert_eq!(module(m), (Some("L.A.Sub"), "L.A.Sub"));
        assert_eq!(
            words,
            "`L.A.Sub` is a module, which cannot stand here: name something in it, `L.A.Sub.…`"
        );
    }
}

#[test]
fn a_dotted_name_of_a_term_that_leads_into_a_module_which_has_no_such_name() {
    let entry = "use L.Mid\n\nx : Type 0\nx = Mid.AA.helper\n";
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let Finding::NoSuchNameBehindAModule {
        written,
        name,
        stood_in,
        hint,
    } = &finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (&*at, code),
        ("Mid.AA.helper", "module-has-no-such-name-for-a-term")
    );
    assert_eq!(item(written), (None, None, "Mid.AA.helper"));
    assert_eq!(item(name), (None, None, "helper"));
    assert_eq!(module(stood_in), (Some("L.A"), "L.Mid.AA"));
    let Some(Hint::PrivateTo { module: m }) = hint.as_deref() else {
        panic!("{hint:?}")
    };
    assert_eq!(module(m), (Some("L.A"), "L.A"));
    assert_eq!(
        words,
        "`Mid.AA.helper`: module `L.Mid.AA` has no `helper` that can be named from here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in"
    );
    let of_prim = |entry: &str| {
        let (_, _, words, finding) = found(&[], "M", entry);
        let Finding::NoSuchNameBehindAModule { hint, .. } = finding else {
            panic!("{finding:?}")
        };
        match hint.map(|hint| *hint) {
            Some(Hint::OfPrim { hint }) => (hint, words),
            other => panic!("{other:?}"),
        }
    };
    // (a name that is all a native extension's module's path: the walk passes `Prim.Native`, of which there is no table)
    let (hint, words) = of_prim("x : Type 0\nx = Prim.Native.Nat\n");
    assert_eq!(hint, PrimHint::NoSuchExtension);
    assert_eq!(
        words,
        "`Prim.Native.Nat`: module `Prim` has no `Native` that can be named from here (a `Prim.Native.…` module belongs to a native extension, and antt found none by this path: bring it in by a line, as in `use Prim.Native.Nat`, and write its names as `Nat.…`)"
    );
    // (the axioms' module is named by its path in every file, whatever a line brings it in as)
    for header in ["", "use Prim.Axiom as Ax\n\n"] {
        let entry = format!("{header}x : Type 0\nx = Prim.Axiom\n");
        assert_eq!(
            found(&[], "M", &entry).2,
            "`Prim.Axiom` is a module, which cannot stand here: name something in it, `Prim.Axiom.…`"
        );
    }
}

/// `F` passes on a type and the module of its name from below a private `mod` line. A refusal names that module by the path that led to it, which the file can write.
#[test]
fn a_module_behind_a_private_mod_line_is_named_by_the_path_that_led_to_it() {
    let files = [
        (
            "F",
            "mod Defs\npub use F.Defs.TD as T\npub from F.Defs.TD use T\n",
        ),
        ("F.Defs", "pub mod TD\n"),
        ("F.Defs.TD", "pub data T : Type 0 where\n  mk : T\n"),
    ];
    let has_no = "module `F.T` has no `nope` that can be named from here";
    let term = |header: &str, term: &str| format!("{header}\n\nx : Type 0\nx = {term}\n");
    for (entry, says) in [
        (term("use F.T", "T.nope"), format!("`T.nope`: {has_no}")),
        (
            term("use F.T\nfrom F use T", "T.nope"),
            format!("`T.nope`: {has_no}"),
        ),
        (
            term("use F.T as U", "U.nope"),
            format!("`U.nope`: {has_no}"),
        ),
        (
            term("use F as G", "G.T.nope"),
            format!("`G.T.nope`: {has_no}"),
        ),
        (term("", "F.T.nope"), format!("`F.T.nope`: {has_no}")),
        (
            term("", "package.F.T.nope"),
            format!("`package.F.T.nope`: {has_no}"),
        ),
        (
            term("use F.T", "T.mk.nope"),
            "`T.mk.nope`: `mk` in module `F.T` is a constructor, which has no members".into(),
        ),
        ("from F.T use nope\n".into(), has_no.into()),
        ("from F use T.nope\n".into(), has_no.into()),
    ] {
        assert_eq!(found(&files, "M", &entry).2, says, "{entry}");
    }
}

/// The two forms of the hint on `Prim` that only a host's term meets: there a path leads into `Prim.Axiom` only if a line names that module.
#[test]
fn a_hosts_term_is_told_how_to_name_the_axioms_module() {
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::span::Span;
    // (`host`: the host's text, a `use` tree or nothing, then a semicolon, then the term)
    let of_prim = |host: String| {
        antt_terms::with_large_stack(move |stack| {
            let lines = [ImportLine::new("Prim.Axiom", Span::default())];
            let mut resolve = MemoryModules(Map::default());
            let opts = CheckOptions::on(stack);
            let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("it opens");
            let semicolon = host.find(';').expect("a semicolon");
            let tree = crate::plugin::use_tree_at(&host, Span::new(0, semicolon), stack);
            let scope = GuestScope {
                uses: tree.unwrap_or_default(),
                ..GuestScope::default()
            };
            let mut names = crate::names::NameTable::unbranded(&host);
            let mut g = entry.builder().group(&[], &[]);
            let term = Span::new(semicolon + 1, host.len());
            let refused = (entry.term(&mut names, &mut g, term, &scope)).expect_err(&host);
            let Some(Matter::Scope(finding)) = refused.message.matter() else {
                panic!("no matter: {}", refused.message)
            };
            match &**finding {
                Finding::NoSuchNameBehindAModule {
                    hint: Some(hint), ..
                } => ((**hint).clone(), refused.message.finding()),
                other => panic!("{other:?}"),
            }
        })
    };
    let (hint, words) = of_prim(";Prim.Axiom.Lem".into());
    let add = crate::message::Import::module("Prim.Axiom");
    let hint_of = |hint| Hint::OfPrim { hint };
    assert_eq!(hint, hint_of(PrimHint::AxiomIsNotOpen { add }));
    assert_eq!(
        words,
        "`Prim.Axiom.Lem`: module `Prim` has no `Axiom` that can be named from here (`Prim.Axiom` is the built-in axiom module, which — unlike `Prim` — is not open: add `use Prim.Axiom` to write `Axiom.…`, or `from Prim.Axiom use …`)"
    );
    // (the name under which the module is brought in may be its own)
    for (tree, under) in [
        ("Prim.Axiom as Ax", "Ax"),
        ("Prim.Axiom as «in»", "«in»"),
        ("Prim.Axiom", "Axiom"),
    ] {
        let (hint, words) = of_prim(format!("{tree};Prim.Axiom"));
        let Hint::OfPrim {
            hint: PrimHint::AxiomIsBroughtInAs { alias },
        } = &hint
        else {
            panic!("{hint:?}")
        };
        assert_eq!(item(alias), (None, None, under));
        assert_eq!(
            words,
            format!(
                "`Prim.Axiom`: module `Prim` has no `Axiom` that can be named from here (`Prim.Axiom`, the built-in axiom module, is brought in here as `{under}`: write `{under}.…`)"
            )
        );
    }
}

#[test]
fn a_path_with_no_braces_names_a_module() {
    // an item of a module; a member of an item, which goes into the list with its item, so that a module stands before it; behind `package.`, with marks and a new name
    for (entry, path, flags, stood, name, written, says) in [
        (
            "use L.A.helper\n",
            "helper",
            "b",
            "L.A",
            (Some("L.A.helper"), Some("L.A"), "helper"),
            ("", ("L.A", "L.A"), "helper", None),
            "`L.A.helper` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from L.A use helper`",
        ),
        (
            "use L.A.N.s\n",
            "N.s",
            "b",
            "L.A",
            (Some("L.A.s"), Some("L.A"), "s"),
            ("", ("L.A", "L.A"), "N.s", None),
            "`L.A.N.s` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from L.A use N.s`",
        ),
        (
            "unfoldable pub use package.L.A.open-two as o\n",
            "open-two",
            "pub",
            "L.A",
            (Some("L.A.open-two"), Some("L.A"), "open-two"),
            ("up", ("L.A", "package.L.A"), "open-two", Some("o")),
            "`L.A.open-two` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `unfoldable pub from package.L.A use open-two as o`",
        ),
    ] {
        let (_, code, words, finding) = found(&lib(), "L.A.Sub", entry);
        let Finding::EndsAtNoModule { leaf: l, write } = &finding else {
            panic!("{finding:?}")
        };
        assert_eq!(code, "use-line-for-a-module-ends-at-no-module");
        let l = leaf(l, entry);
        assert_eq!(
            (l.0, l.1, &*l.3, l.5, l.6),
            (
                (Some("L.A"), "L.A"),
                path,
                flags,
                (Some(stood), stood),
                name
            ),
            "{entry}"
        );
        let (marks, before, last, renamed) = line(write.as_ref().expect("it is written"));
        assert_eq!((&*marks, before, last, renamed), written, "{entry}");
        assert_eq!(words, says);
    }
}

/// The line that [`a_path_with_no_braces_names_a_module`] says to write for a member is admitted, and brings the member under the spelling that the line with the item before the list
/// brings it under. So too where the table has an item and a module's row of the item's spelling: the item's members come first.
#[test]
fn a_member_in_braces_with_its_item_is_brought_as_behind_its_item() {
    let files = [
        ("L", "pub mod A\npub mod B\npub mod N\n"),
        ("L.A", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        // (an item `N`, with its constructors, and a module's row `N`)
        ("L.B", "pub from L.A use N, z, s\npub use L.N\n"),
        ("L.N", ""),
    ];
    for module in ["L.A", "L.B"] {
        for bring in [
            format!("from {module} use N.s"),
            format!("from {module}.N use s"),
            format!("from {module} use N.s\nfrom {module}.N use s"),
        ] {
            let entry = format!("use L.A as Q\n{bring}\n\nt : Q.N → Q.N\nt = s\n");
            let c = run_as(&files, "M", &entry);
            let wrong = (c.stopped.as_ref())
                .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
                .map(|e| e.words());
            assert_eq!(wrong, None, "{entry}");
        }
    }
}

/// A line that is refused for its module: the finding holds the refusal, which says all of it.
#[test]
fn a_refused_import_is_a_finding() {
    let files = [
        ("L", "pub mod A\nmod Hid\npub mod X\n"),
        ("L.A", "pub mod Sub\n"),
        ("L.A.Sub", "pub mod Deep\n"),
        ("L.A.Sub.Deep", ""),
        ("L.Hid", ""),
        ("L.X", ""),
    ];
    // a module that the file may not name; a path that leads nowhere; a module that is not passed on; syntax of a module that has no plug-in
    for (name, entry, at, written, why) in [
        ("M", "use L.Hid\n", "L.Hid", "L.Hid", "private"),
        (
            "M",
            "use Nope.K\n",
            "Nope.K",
            "Nope.K",
            "neither-child-nor-name",
        ),
        ("L.X", "pub use L.Hid\n", "L.Hid", "L.Hid", "not-passed-on"),
        ("M", "from L.A use syntax ⟦◌⟧\n", "L.A", "L.A", "no-plugin"),
    ] {
        let (stands_at, code, words, finding) = found(&files, name, entry);
        let Finding::ImportRefused { refused, by_a_glob } = &finding else {
            panic!("{finding:?}")
        };
        assert_eq!((&*stands_at, code), (at, "import-refused"), "{entry}");
        assert_eq!(
            (
                &*refused.written,
                refused.from.as_deref(),
                refused.why.name()
            ),
            (written, Some(name), why),
            "{entry}"
        );
        assert_eq!(by_a_glob, &None, "{entry}");
        assert_eq!(words, refused.words(), "{entry}");
    }
    // (`by_a_glob`, which takes a project's files: `super::modules::no_use_path_begins_with_a_name_that_only_a_glob_brings`)
    // Where the text uses the syntax, the lexer refuses first, and the error and its finding are the parser's: the refusal in it makes no message by itself.
    let entry = "from L.A use syntax ⟦◌⟧\n\nt : Type 0\nt = ⟦ x ⟧\n";
    let c = run_as(&files, "M", entry);
    let e = c.stopped.as_ref().expect(entry);
    let Some(matter @ Matter::Parse(finding)) = e.message.matter() else {
        panic!("no matter of the parser's: {}", e.words())
    };
    let crate::matter::parse::Finding::NoPlugInForAnImportedSyntax { refused, .. } = &**finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (matter.kind(), matter.code(), e.reclassed()),
        (e.kind.clone(), "no-plug-in-for-an-imported-syntax", false)
    );
    assert_eq!(
        (
            &*refused.written,
            refused.from.as_deref(),
            refused.why.name()
        ),
        ("L.A", None, "no-plugin")
    );
    assert_eq!(e.message.finding(), refused.words());
}

/// A dotted name whose way a module bars, in a term and after `unfolding`: the finding holds the name, the module by its whole name, and the reason.
#[test]
fn a_module_that_bars_a_path() {
    let files = [
        ("L", "pub mod A\nmod Hid\n"),
        ("L.A", "mod Low\n"),
        ("L.A.Low", "pub t : Type 1\nt = Type 0\n"),
        ("L.Hid", "pub mod Deep\n"),
        ("L.Hid.Deep", "pub t : Type 1\nt = Type 0\n"),
    ];
    // behind `package.`; below a module that a line brings; the same on an `unfolding` line
    for (entry, at, name, bars, why) in [
        (
            "x : Type 1\nx = package.L.Hid.Deep.t\n",
            "package.L.Hid.Deep.t",
            "package.L.Hid.Deep.t",
            "L.Hid",
            "private",
        ),
        (
            "use L.A\n\nx : Type 1\nx = A.Low.t\n",
            "A.Low.t",
            "A.Low.t",
            "L.A.Low",
            "private",
        ),
        (
            "use L.A\n\nx : Type 1\nunfolding A.Low.t\nx = Type 0\n",
            "A.Low.t",
            "A.Low.t",
            "L.A.Low",
            "private",
        ),
    ] {
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let Finding::ModuleBarsAPath { name: n, bars: b } = &finding else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!((&*stands_at, code), (at, "module-bars-a-path"), "{entry}");
        assert_eq!(item(n), (None, None, name), "{entry}");
        assert_eq!((&*b.module, b.why.name()), (bars, why), "{entry}");
        assert_eq!(words, format!("`{name}`: {}", b.words()), "{entry}");
    }
    // below `Prim`, the module of a native extension that is known and off: the one road through `Scoper::barred_below` that is known
    /// An extension that binds nothing, and ships a module.
    #[derive(Debug)]
    struct Lends;
    impl antt_terms::native::NativeExtension for Lends {
        fn name(&self) -> &'static str {
            "lends"
        }
        fn summary(&self) -> &'static str {
            "binds nothing"
        }
        fn module(&self) -> Option<antt_terms::native::NativeModule> {
            Some(antt_terms::native::NativeModule {
                name: "Prim.Native.Lends",
                source: "pub data Lent : Type 0 where\n  lent : Lent\n",
            })
        }
    }
    static LENDS: Lends = Lends;
    static ALL: [antt_terms::native::ExtensionRef; 1] = [&LENDS];
    let entry = "t : Type 0\nt = Prim.Native.Lends.Lent\n";
    let c = antt_terms::with_large_stack(move |stack| {
        let registry = antt_terms::native::NativeRegistry::new(&ALL);
        check_with(
            entry,
            "L.Main",
            &mut MemoryModules(Map::default()),
            CheckOptions {
                natives: antt_terms::native::NativeSet::none_of(registry),
                ..CheckOptions::on(stack)
            },
        )
    });
    let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
    let Some(Matter::Scope(finding)) = e.message.matter() else {
        panic!("no matter: {}", e.words())
    };
    let Finding::ModuleBarsAPath { name, bars } = &**finding else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (
            e.span.text(entry),
            item(name),
            &*bars.module,
            bars.why.name()
        ),
        (
            "Prim.Native.Lends.Lent",
            (None, None, "Prim.Native.Lends.Lent"),
            "Prim.Native.Lends",
            "in-words"
        )
    );
}

/// A dotted name before whose last dot nothing that has members is in scope: the three pieces of the author's text, and what else is known. (The forms that only a host's term draws:
/// `super::scope`, `super::entry`, `super::attack_priv` hold their words.)
#[test]
fn nothing_before_the_dot_is_in_scope() {
    use crate::matter::scope::{FurtherOfADottedName as Further, ThroughTheModule, WholePath};
    let files = [
        ("L", "pub mod A\npub mod B\nmod Hid\n"),
        ("L.A", "pub mod Nat\n"),
        ("L.B", "pub mod Nat\n"),
        ("L.A.Nat", "pub data P : Type 0 where\n  a : P\n"),
        (
            "L.B.Nat",
            "pub data Q : Type 0 where\n  b : Q\n\npub b2 : Q\nb2 = b\n",
        ),
        ("L.Hid", "pub mod Deep\n"),
        ("L.Hid.Deep", "pub t : Type 1\nt = Type 0\n"),
    ];
    let drawn = |entry: &str| {
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let Finding::NothingBeforeTheDotIsInScope { what } = finding else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!(code, "nothing-before-the-dot-is-in-scope", "{entry}");
        let (name, before, last) = (item(&what.name), item(&what.before), item(&what.last));
        assert_eq!(name, (None, None, &*stands_at), "{entry}");
        assert_eq!(
            format!("{}.{}", before.2, last.2),
            stands_at,
            "{entry}: {before:?} {last:?}"
        );
        assert_eq!(
            (before.0, before.1, last.0, last.1),
            (None, None, None, None)
        );
        let begins = format!(
            "`{stands_at}`: no module, record or data type `{}` is in scope",
            before.2
        );
        let rest = words
            .strip_prefix(&begins)
            .unwrap_or_else(|| panic!("{words}"));
        (stands_at.clone(), rest.to_string(), what.further.clone())
    };

    // a whole path that a module bars; one by which no module is found
    let (at, _, further) = drawn("x : Type 1\nx = L.Hid.Deep.t\n");
    let Further::MayBeAWholePath { path } = &further else {
        panic!("{further:?}")
    };
    let WholePath::AModuleBarsIt { bars } = &**path else {
        panic!("{path:?}")
    };
    assert_eq!(
        (&*at, &*bars.module, bars.why.name()),
        ("L.Hid.Deep.t", "L.Hid", "private")
    );
    let (at, _, further) = drawn("x : Type 1\nx = L.Nope.t\n");
    let Further::MayBeAWholePath { path } = &further else {
        panic!("{further:?}")
    };
    let WholePath::OfNoModule { path } = &**path else {
        panic!("{path:?}")
    };
    assert_eq!((&*at, item(path)), ("L.Nope.t", (None, None, "L.Nope")));

    // the last name of a module that a line names: by its whole path; by the name under which it is brought in; by a line to add
    let ends_so = |entry: &str| {
        let (_, rest, further) = drawn(entry);
        let Further::LastNameOfAModule { module: m, write } = further else {
            panic!("{entry}: {further:?}")
        };
        (rest, module(&m).0.map(str::to_string), write)
    };
    let (rest, whole, write) =
        ends_so("from L.A.Nat use P\nfrom L.B.Nat use Q\nx : Q\nx = Nat.b2\n");
    assert_eq!(
        (&*rest, whole.as_deref()),
        (
            "; a `use` line of this file names the module `L.B.Nat`: write `L.B.Nat.b2`",
            Some("L.B.Nat")
        )
    );
    assert!(
        matches!(write, ThroughTheModule::ByItsWholePath),
        "{write:?}"
    );
    let (rest, whole, write) = ends_so("use L.B.Nat as N\nx : N.Q\nx = Nat.b2\n");
    assert_eq!(
        (&*rest, whole.as_deref()),
        (
            "; a `use` line of this file names the module `L.B.Nat`, which is brought in as `N`: write `N.b2`",
            Some("L.B.Nat")
        )
    );
    let ThroughTheModule::BroughtInAs { name } = &write else {
        panic!("{write:?}")
    };
    assert_eq!(item(name), (None, None, "N"));
    let (rest, whole, write) = ends_so("from Prim.Axiom use Ac\nx : Type 1\nx = Axiom.Lem {0}\n");
    assert_eq!(
        (&*rest, whole.as_deref()),
        (
            "; a `use` line of this file names the module `Prim.Axiom`: add `use Prim.Axiom`, if `Axiom` names nothing else in this file",
            Some("Prim.Axiom")
        )
    );
    let ThroughTheModule::AddALine { add } = &write else {
        panic!("{write:?}")
    };
    assert_eq!(
        (
            &*add.module,
            &*add.path,
            add.names.is_empty(),
            &add.module_as
        ),
        ("Prim.Axiom", "Prim.Axiom", true, &None)
    );

    // an opener of another language; and nothing more
    let (at, rest, further) = drawn("x : Type 0 → Type 0\nx = λy.y\n");
    assert!(
        matches!(further, Further::AnOpenerOfAnotherLanguage),
        "{further:?}"
    );
    assert_eq!(&*at, "λy.y");
    assert_eq!(
        rest,
        format!(
            "; {}",
            crate::habits::way_of_an_opener("λy").expect("an opener")
        )
    );
    let (at, rest, further) = drawn("x : Type 1\nx = nothing.t\n");
    assert!(
        matches!(further, Further::PerhapsABindersDot),
        "{further:?}"
    );
    assert_eq!(
        (&*at, &*rest),
        (
            "nothing.t",
            " (a binder's dot is followed by a space: `nothing. t`)"
        )
    );
    // the last part of an operator
    let ops = "⟨◌⟩ : Type 0 → Type 0\n⟨ a ⟩ = a\n\n◌on◌ton : Type 0 → Type 0 → Type 0\n◌on◌ton a b = a\n\n◌Nat : Type 0 → Type 0\n◌Nat a = a\n\n";
    for (term, ends) in [
        ("⟨ ⊥ ⟩.0", "put that in parentheses: `(… ⟩).0`"),
        ("on.a", "is followed by a space: `on. a`)"),
        ("Nat.b2", "write `L.B.Nat.b2`"),
    ] {
        let (_, rest, _) = drawn(&format!(
            "from L.B.Nat use Q\n\n{ops}x : Type 0\nx = {term}\n"
        ));
        assert!(rest.ends_with(ends), "{term}: {rest}");
    }
}

/// A projection from a name that nothing binds is told what the name alone would be told.
#[test]
fn a_projection_from_what_is_not_in_scope_is_told_of_its_first_name() {
    let record =
        "record R : Type 1 where\n  f : Type 0\n\nthe_record : R → R\nthe_record r = r\n\n";
    for (text, said) in [
        (
            "a : (r : R) → Type 0\na = λ s. r.f\n",
            "`r` is not in scope: `a`",
        ),
        (
            "a : Type 0\na = later.f\n\nlater : R\nlater = ?\n",
            "`later` is not in scope: the file declares it further down",
        ),
        (
            "a : Type 0\na = the_recrd.f\n",
            "`the_recrd` is not in scope",
        ),
        (
            "a : Type 0\na = ?h.f\n",
            "give it a type first: `let x : A = ? in x.f`",
        ),
    ] {
        let (_, _, words, _) = found(&[], "M", &format!("{record}{text}"));
        assert!(words.contains(said), "{words}");
    }
}

/// A dotted name that begins with a module's whole path, behind a data type of the file's own that is spelled like the library.
#[test]
fn a_declaration_that_hides_a_library() {
    use crate::matter::scope::PastWhatHidesIt;
    let files = [
        ("L", "pub mod Nat\n"),
        (
            "L.Nat",
            "pub data P : Type 0 where\n  a : P\n\npub a2 : P\na2 = a\n",
        ),
    ];
    const OWN: &str = "pub data L : Type 0 where\n  mk : L\n\n";
    let drawn = |entry: &str| {
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let Finding::DeclarationHidesALibrary { what } = finding else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            ("L.Nat.P", "declaration-hides-a-library"),
            "{entry}"
        );
        assert_eq!(
            (item(&what.name), item(&what.first), item(&what.rest)),
            (
                (None, None, "L.Nat.P"),
                (None, None, "L"),
                (None, None, "P")
            ),
            "{entry}"
        );
        assert_eq!(module(&what.module), (Some("L.Nat"), "L.Nat"), "{entry}");
        let begins = "`L.Nat.P`: `L` is a declaration of this file here, and hides the library of that name, so `L.Nat` is not read as a module's whole path; ";
        let rest = words
            .strip_prefix(begins)
            .unwrap_or_else(|| panic!("{words}"));
        (rest.to_string(), what.write.clone())
    };
    // no line brings the module in under a name; one does
    let (rest, write) = drawn(&format!(
        "from package.L.Nat use a2\n\n{OWN}x : Type 0\nx = L.Nat.P\n"
    ));
    assert_eq!(
        rest,
        "add `use package.L.Nat as X`, with a name `X` that is free here, and write `X.P`"
    );
    let PastWhatHidesIt::AddALine { add } = &write else {
        panic!("{write:?}")
    };
    assert_eq!(
        (&*add.module, add.behind_package, add.renamed.as_deref()),
        ("L.Nat", true, Some("X"))
    );
    let (rest, write) = drawn(&format!(
        "use package.L.Nat as N\n\n{OWN}x : Type 0\nx = L.Nat.P\n"
    ));
    assert_eq!(rest, "write `N.P`");
    let PastWhatHidesIt::ByTheNameOfTheModule { name } = &write else {
        panic!("{write:?}")
    };
    assert_eq!(item(name), (None, None, "N"));
}

/// What another module keeps to itself: a definition that is named after `unfolding` or `unfold … in`, and a record's field, by the three roads on which the scope checker meets one. (The
/// elaborator makes the second finding too, of a projection, and does not know the module: `super::visibility`.)
#[test]
fn a_private_name_after_unfolding_and_a_private_field() {
    let files = [
        ("L", "pub mod A\n"),
        (
            "L.A",
            "hid : Type 1\nhid = Type 0\n\npub record P : Type 1 where\n  pub fst : Type 0\n  snd : Type 0\n\npub mk : Type 0 → P\nmk X = record { fst = X; snd = X }\n",
        ),
    ];
    use crate::matter::scope::UnfoldWord;
    for (entry, word) in [
        (
            "use L.A\n\nx : Type 1\nunfolding A.hid\nx = Type 0\n",
            UnfoldWord::Unfolding,
        ),
        (
            "use L.A\n\nx : Type 1\nx = unfold A.hid in Type 0\n",
            UnfoldWord::Unfold,
        ),
    ] {
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let Finding::NamedToUnfoldIsPrivate {
            name,
            after,
            private_to,
            a_block: false,
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!(*after, word, "{entry}");
        assert_eq!(
            (&*stands_at, code),
            ("A.hid", "named-to-unfold-is-private"),
            "{entry}"
        );
        assert_eq!(item(name), (None, None, "A.hid"), "{entry}");
        assert_eq!(module(private_to), (Some("L.A"), "L.A"), "{entry}");
        assert_eq!(
            words,
            "`A.hid` cannot be named here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in",
            "{entry}"
        );
    }
    // (A module's name that wants an escape is stated with it: a text reads `package.Own` as the root `package` and then `Own`, another module.)
    let escaped = [
        ("package", "pub mod Own\n"),
        ("package.Own", "ph : Type 1\nph = Type 0\n"),
    ];
    let entry = "use «package».Own\n\nu : Type 1\nunfolding Own.ph\nu = Type 0\n";
    let (_, _, words, finding) = found(&escaped, "M", entry);
    let Finding::NamedToUnfoldIsPrivate { private_to, .. } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(module(private_to), (Some("package.Own"), "«package».Own"));
    assert_eq!(
        words,
        "`Own.ph` cannot be named here: it is private to `«package».Own` and the modules below it; to be named from here it wants `pub` where `«package».Own` declares it or brings it in"
    );
    // (So does the one sentence with this ending that is still words alone, a glob's.)
    let deeper = [
        ("package", "pub mod Own\n"),
        ("package.Own", "pub mod K\n"),
        ("package.Own.K", "hk : Type 1\nhk = Type 0\n"),
    ];
    let c = run_as(&deeper, "M", "from «package».Own.K.hk use *\n");
    let said = c.stopped.as_ref().expect("stopped").words().into_owned();
    assert!(
        said.ends_with("module `«package».Own.K` has no `hk` that can be named from here: it is private to `«package».Own.K` and the modules below it; to be named from here it wants `pub` where `«package».Own.K` declares it or brings it in"),
        "{said}"
    );
    // a leaf's member; `R.f` in a term
    for (entry, at, stated) in [
        ("from L.A use P.snd\n", "P.snd", "P"),
        (
            "from L.A use P\n\nx : P → Type 0\nx = P.snd\n",
            "P.snd",
            "P",
        ),
        // (behind a module's name the sentence states the record by its own name)
        ("use L.A\n\nx : A.P → Type 0\nx = A.P.snd\n", "A.P.snd", "P"),
    ] {
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let Finding::PrivateField {
            field,
            record,
            module: home,
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!((&*stands_at, code), (at, "private-field"), "{entry}");
        assert_eq!(
            item(field),
            (Some("L.A.P.snd"), Some("L.A"), "snd"),
            "{entry}"
        );
        assert_eq!(
            item(record),
            (Some("L.A.P"), Some("L.A"), stated),
            "{entry}"
        );
        assert_eq!(
            home.as_deref().map(module),
            Some((Some("L.A"), "L.A")),
            "{entry}"
        );
        assert_eq!(
            words,
            format!(
                "the field `snd` of record `{stated}` is private to the record's module and the modules below it; to be named from here it wants `pub` in the record's declaration (`pub snd : …`)"
            ),
            "{entry}"
        );
    }
}

/// What is named after `unfolding` or `unfold` and has no body to open: a name that is written like a member, in its four kinds, and what a module has that is no definition. And a
/// numbered field that a leaf brings under no name. Every field, and the sentence whole.
#[test]
fn what_is_named_to_unfold_and_has_no_body() {
    use crate::matter::scope::{OwnerKind, UnfoldWord, WrittenLikeAMember as Is};
    let files = [
        ("L", "pub mod Low\n"),
        (
            "L.Low",
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record VR : Type 0 where\n  pub 0 : N\n  pub 1 : N\n",
        ),
    ];
    const HEAD: &str = "use L.Low\nfrom L.Low use N\n\nrecord R : Type 0 where\n  f : N\n\n";
    let remove = |word: &str| format!("remove it, and the `{word}` too if it names nothing else");
    for (rest, name, word, (kind, owner, whole), it_is, said) in [
        (
            "x : N\nunfolding N.z\nx = N.z\n",
            "N.z",
            UnfoldWord::Unfolding,
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            Is::AConstructor,
            format!(
                "`N.z` is a constructor of data type `N`, and a constructor has no body to unfold: {}",
                remove("unfolding")
            ),
        ),
        (
            "x : N\nx = unfold Low.N.z in N.z\n",
            "Low.N.z",
            UnfoldWord::Unfold,
            (OwnerKind::DataType, "Low.N", Some("L.Low.N")),
            Is::AConstructor,
            format!(
                "`Low.N.z` is a constructor of data type `Low.N`, and a constructor has no body to unfold: {}",
                remove("unfold")
            ),
        ),
        (
            "x : N\nunfolding R.f\nx = N.z\n",
            "R.f",
            UnfoldWord::Unfolding,
            (OwnerKind::Record, "R", Some("M.R")),
            Is::Generated,
            format!(
                "`R.f` is generated for record `R` and computes everywhere, so it needs no `unfolding`: {}",
                remove("unfolding")
            ),
        ),
        (
            "x : N\nx = unfold N.below in N.z\n",
            "N.below",
            UnfoldWord::Unfold,
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            Is::ADerivedName,
            format!(
                "`N.below` is a name for a definition that antt derives for a data type, and such a definition computes everywhere, so it needs no `unfold`: {}",
                remove("unfold")
            ),
        ),
        (
            "x : N\nunfolding N.nope\nx = N.z\n",
            "N.nope",
            UnfoldWord::Unfolding,
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            Is::NoMember,
            "`N.nope` names nothing: data type `N` has no such member".to_string(),
        ),
    ] {
        let entry = format!("{HEAD}{rest}");
        let (stands_at, code, words, finding) = found(&files, "M", &entry);
        let Finding::NamedToUnfoldIsWrittenLikeAMember {
            name: n,
            after,
            of,
            it_is: is,
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (name, "named-to-unfold-is-written-like-a-member"),
            "{entry}"
        );
        assert_eq!(item(n), (None, None, name), "{entry}");
        assert_eq!((after, is, &of.kind), (&word, &it_is, &kind), "{entry}");
        assert_eq!(
            (of.item.whole(), of.item.spelled()),
            (whole, owner),
            "{entry}"
        );
        assert_eq!(words, said, "{entry}");
    }
    // (Where a module has the type's name, and has such a definition, the way to that one follows as advice, which is still words: the message says more than its matter.)
    let shared = [(
        "c.W",
        "pub data W : Type 0 where\n  w : W\n\nunfoldable pub diag : Type 1\ndiag = Type 0\n",
    )];
    let entry = "from c.W use W\n\nx : Type 1\nunfolding W.diag\nx = Type 0\n";
    let c = run_as(&shared, "c.App", entry);
    let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
    let Some(Matter::Scope(finding)) = e.message.matter() else {
        panic!("no matter: {}", e.words())
    };
    assert!(
        matches!(
            &**finding,
            Finding::NamedToUnfoldIsWrittenLikeAMember {
                it_is: Is::ADerivedName,
                ..
            }
        ),
        "{finding:?}"
    );
    assert_eq!(e.message.since(), Since::SaysMore, "{}", e.words());
    assert!(e.message.advice().is_some(), "{}", e.words());
    for (rest, word, said) in [
        (
            "x : N\nunfolding Low.N\nx = N.z\n",
            UnfoldWord::Unfolding,
            "`Low.N` is not a definition that can be named here: `unfolding` names definitions",
        ),
        (
            "x : N\nx = unfold Low.N in N.z\n",
            UnfoldWord::Unfold,
            "`Low.N` is not a definition that can be named here: `unfold` names definitions",
        ),
    ] {
        let entry = format!("{HEAD}{rest}");
        let (stands_at, code, words, finding) = found(&files, "M", &entry);
        let Finding::NamedToUnfoldIsNoDefinitionOfItsModule { name, after } = &finding else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            ("Low.N", "named-to-unfold-is-no-definition-of-its-module"),
            "{entry}"
        );
        assert_eq!(
            (item(name), after),
            ((None, None, "Low.N"), &word),
            "{entry}"
        );
        assert_eq!(words, said, "{entry}");
    }
}

/// A name that is a row of the module's table already, wanted a second time: by a declaration, by a `mod` line, by a `use` line for the module that it brings. Each with every maker
/// of a row that can be set against it: every field, and the sentence whole. (`with_a_child`: the library has a module `M.A`, whether or not a `mod` line declares it.)
#[test]
fn a_name_that_is_a_row_already_is_wanted_again() {
    use crate::matter::scope::{MadeARow as By, WantedFor as For};
    let lower = [
        ("L", "pub mod A\n"),
        ("L.A", "pub x : Type 1\nx = Type 0\n"),
    ];
    let with_a_child = [lower[0], lower[1], ("M.A", "")];
    const CODE: &str = "already-a-name-of-this-module";
    const ONE: &str = "and a module has one thing under one name; rename this declaration";
    const DECLARES: &str = "A : Type 1\nA = Type 0\n";
    for (files, entry, at, by, said) in [
        (
            &lower[..],
            "from L.A use x\n\nx : Type 1\nx = Type 0\n".to_string(),
            "x",
            By::AUseLineBringsIt,
            format!(
                "`x` is already a name of this module (a `use` line brings it), {ONE}, or bring the other in `as` another name"
            ),
        ),
        (
            &lower[..],
            format!("use L.A\n\n{DECLARES}"),
            "A",
            By::AUseLineBringsAModuleUnderIt,
            format!(
                "`A` is already a name of this module (a `use` line brings a module under it), {ONE}, or bring the other in `as` another name"
            ),
        ),
        (
            &with_a_child[..],
            "mod A\n\nrecord A : Type 0 where\n".to_string(),
            "A",
            By::AModLineDeclaresAChild,
            format!(
                "`A` is already a name of this module (a `mod` line declares a child module of that name), {ONE} or the child module (only a definition or an axiom may be spelled like a child)"
            ),
        ),
        (
            &with_a_child[..],
            DECLARES.to_string(),
            "A",
            By::TheLibraryHasAChild,
            format!(
                "`A` is already a name of this module (the library has a child module of that name), {ONE} or the child module"
            ),
        ),
    ] {
        let (stands_at, code, words, finding) = found(files, "M", &entry);
        let Finding::AlreadyANameOfThisModule {
            name,
            made_by,
            wanted_for: For::ADeclaration,
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!((&*stands_at, code), (at, CODE), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, at), &by), "{entry}");
        assert_eq!(words, said, "{entry}");
    }
    // (the name is looked at before the child's file is: there is none here)
    for (entry, at, by, said) in [
        (
            "from L.A use x\nmod x\n",
            "x",
            By::AUseLineBringsIt,
            "`x` is already a name of this module (a `use` line brings it), so the child module `x` cannot have it too; rename one of the two",
        ),
        (
            "use L.A\nmod A\n",
            "A",
            By::AUseLineBringsAModuleUnderIt,
            "`A` is already a name of this module (a `use` line brings a module under it), so the child module `A` cannot have it too; rename one of the two",
        ),
    ] {
        let (stands_at, code, words, finding) = found(&lower, "M", entry);
        let Finding::AlreadyANameOfThisModule {
            name,
            made_by,
            wanted_for: For::AModLine,
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!((&*stands_at, code), (at, CODE), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, at), &by), "{entry}");
        assert_eq!(words, said, "{entry}");
    }
    for (entry, by, said) in [
        (
            "mod A\nuse L.A\n",
            By::AModLineDeclaresAChild,
            "`A` is already a name of this module (a `mod` line declares a child module of that name); bring the module in under another name (`use L.A as …`)",
        ),
        (
            "use L.A\n",
            By::TheLibraryHasAChild,
            "`A` is already a name of this module (the library has a child module of that name); bring the module in under another name (`use L.A as …`)",
        ),
    ] {
        let (stands_at, code, words, finding) = found(&with_a_child, "M", entry);
        let Finding::AlreadyANameOfThisModule {
            name,
            made_by,
            wanted_for: For::AModuleBrought { write },
        } = &finding
        else {
            panic!("{entry}: {finding:?}")
        };
        assert_eq!((&*stands_at, code), ("L.A", CODE), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, "A"), &by), "{entry}");
        assert_eq!(
            **write,
            crate::message::Import::module("L.A")
                .by_the_path("L.A")
                .renamed("…"),
            "{entry}"
        );
        assert_eq!(words, said, "{entry}");
    }
}

/// The value of an `open` line is a term, and is refused as a term is.
#[test]
fn the_value_of_an_open_line_is_refused_as_a_term_is() {
    let files = [
        ("L", "pub mod A\n"),
        ("L.A", "pub record R : Type 1 where\n  pub fld : Type 0\n"),
    ];
    for value in ["nope", "A.nope", "lib.Nope.v", "A.R.none"] {
        let told = |text: String| {
            let (stands_at, code, words, _) = found(&files, "M", &format!("use L.A\n\n{text}\n"));
            (stands_at, code, words)
        };
        assert_eq!(
            told(format!("open {value} use fld")),
            told(format!("t : A.R\nt = {value}"))
        );
    }
}

/// A module's name stands in a sentence as a text writes it: a child called `in` is `«in»`, and a library called `package` is `«package»`, or the reader who
/// copies the name gets a parse error. A file's name stays as the folder has it.
#[test]
fn a_modules_name_is_stated_as_a_text_writes_it() {
    let lower = [
        ("L", "pub mod A\n"),
        ("L.A", "pub «in» : Type 1\n«in» = Type 0\n"),
    ];
    let told = |files: &[(&str, &str)], module: &str, entry: &str| {
        let c = run_as(files, module, entry);
        let stopped = c.stopped.iter().map(|e| e.words().into_owned());
        let refused = c
            .decls
            .iter()
            .flat_map(|d| &d.errors)
            .map(|e| e.words().into_owned());
        stopped.chain(refused).collect::<Vec<_>>().join("\n")
    };
    for (module, entry, said) in [
        (
            "M",
            "from L.A use «in»\nmod «in»\n",
            "`«in»` is already a name of this module (a `use` line brings it), so the child module `«in»` cannot have it too; rename one of the two",
        ),
        (
            "M",
            "mod «in»\n",
            "module `M.in`: not found (no module `M.in` in this library). `mod «in»` declares the child whose text stands in this module's folder, as `in.antt` or `in/Lib.antt` (the folder is named after this file; a `Lib.antt` lies in it)",
        ),
        (
            "package",
            "mod K\n",
            "module `«package».K`: not found (no module `«package».K` in this library). `mod K` declares the child whose text stands in this module's folder, as `K.antt` or `K/Lib.antt` (the folder is named after this file; a `Lib.antt` lies in it)",
        ),
    ] {
        assert_eq!(told(&lower, module, entry), said, "{module}: {entry}");
    }
    // (a library called `package`: its modules' names in what is said of a `use` line and of a path)
    let package = [
        ("package", "pub mod B\n"),
        ("package.B", "pub data D : Type 0 where\n  d : D\n"),
    ];
    let mut wrong = Vec::new();
    for (entry, said) in [
