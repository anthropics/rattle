// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt hands a host as data, through the public API alone, as a host uses it. Without these calls a host would take a string apart or go by a spelling: the
//! path of a text's syntax import, a comment's kind, what an exported name is, who may name a module, a numeral from a number, a tactic's shape by its places, one segment of a
//! module's name, a child of a module.

use antt_elab::build::{Group, Lhs, Node};
use antt_elab::exports::{self, What};
use antt_elab::message::WhyNot;
use antt_elab::names::{Name, NameRef, NameTable, branded};
use antt_elab::plugin::{
    comments, comments_by_kind, syntax_of_the_header, uses_in_file, uses_in_term,
};
use antt_elab::project::{Project, check_module_name, check_module_segment};
use antt_elab::session::entry::{Built, Entry, GuestBrings, GuestScope, GuestUse};
use antt_elab::session::{
    CheckOptions, Child, MemoryModules, Modules, NoModules, ProjectModules, may_name, prim_tactics,
};
use antt_elab::span::Span;
use antt_elab::tactic::{Mode, Place, Shape, ill_shaped, shape_with};
use antt_elab::token::{Comment, ImportPath};
use antt_terms::StackBudget;

// ------------------------------------------------------------------------------- the path of a syntax import

/// A path as a test states it: whether it is rooted, and each segment's text with the segment as it is written.
type Stated = (bool, &'static [(&'static str, &'static str)]);

/// `path`, which a text wrote, in that form.
fn written<'a>(src: &'a str, path: &'a ImportPath) -> (bool, Vec<(&'a str, &'a str)>) {
    let ImportPath::Written { rooted, segments } = path else {
        panic!("a `use` line of the text wrote it: {path:?}");
    };
    let segment = |s: &'a antt_elab::token::PathSegment| (&*s.text, s.at.text(src));
    (*rooted, segments.iter().map(segment).collect())
}

const UNROOTED: bool = false;
const ROOTED: bool = true;

/// Each header, with the path of each of its syntax imports in the order written.
const HEADERS: &[(&str, &[Stated])] = &[
    ("from L use syntax ⟦◌⟧\n", &[(UNROOTED, &[("L", "L")])]),
    (
        "from L.a.b use syntax ⟦◌⟧\n",
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b")])],
    ),
    // (groups in groups: every group's path counts, and not the innermost alone)
    (
        "use L.{a.b.{syntax ⟦◌⟧}}\n",
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b")])],
    ),
    (
        "use L.{x, a.{y, b.c.{z, syntax ⟦◌⟧ as ⟪◌⟫}}}\n",
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b"), ("c", "c")])],
    ),
    // (a group that has been closed is no part of a later leaf's path)
    (
        "use L.{a.{syntax ⟦◌⟧}, b.{syntax ⟪◌⟫}, syntax quote {◌}}\n",
        &[
            (UNROOTED, &[("L", "L"), ("a", "a")]),
            (UNROOTED, &[("L", "L"), ("b", "b")]),
            (UNROOTED, &[("L", "L")]),
        ],
    ),
    // (`package.` is no segment)
    (
        "from package.L.a use syntax ⟦◌⟧\n",
        &[(ROOTED, &[("L", "L"), ("a", "a")])],
    ),
    (
        "use package.L.{a.{syntax ⟦◌⟧}, syntax ⟪◌⟫}\n",
        &[(ROOTED, &[("L", "L"), ("a", "a")]), (ROOTED, &[("L", "L")])],
    ),
    // (it is said of the line, and each line says it for itself)
    (
        "from package.L use syntax ⟦◌⟧\nfrom M use syntax ⟪◌⟫\nfrom package.N use syntax quote {◌}\n",
        &[
            (ROOTED, &[("L", "L")]),
            (UNROOTED, &[("M", "M")]),
            (ROOTED, &[("N", "N")]),
        ],
    ),
    // (the word is a name where it is escaped, and in a later segment)
    (
        "from «package».a use syntax ⟦◌⟧\n",
        &[(UNROOTED, &[("package", "«package»"), ("a", "a")])],
    ),
    (
        "from L.package.M use syntax ⟦◌⟧\n",
        &[(UNROOTED, &[("L", "L"), ("package", "package"), ("M", "M")])],
    ),
    (
        "from L.«in».a_b use syntax ⟦◌⟧\n",
        &[(UNROOTED, &[("L", "L"), ("in", "«in»"), ("a_b", "a_b")])],
    ),
    // (a comment before the path is no part of the line's words)
    (
        "from {- package. -} L use syntax ⟦◌⟧\n",
        &[(UNROOTED, &[("L", "L")])],
    ),
];

/// The path of a text's syntax import is handed over as the tokens have it: segment by segment, each at its place, over all the groups around the item, with whether the line is
/// rooted. `module` is those segments joined, and `module_at` is the innermost group's place alone.
#[test]
fn the_path_of_a_syntax_import_is_given_segment_by_segment() {
    for (src, stated) in HEADERS {
        let imports = syntax_of_the_header(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        let got: Vec<_> = imports.iter().map(|i| written(src, &i.path)).collect();
        let want: Vec<_> = (stated.iter().map(|(r, s)| (*r, s.to_vec()))).collect();
        assert_eq!(got, want, "{src}");
        for (import, (_, segments)) in imports.iter().zip(&got) {
            let texts: Vec<&str> = segments.iter().map(|(text, _)| *text).collect();
            assert_eq!(*import.module, texts.join("."), "{src}");
        }
    }
    // (what `module_at` gives for groups in groups, which is why a host could not cut the path out of the text by it)
    let src = "use L.{a.b.{syntax ⟦◌⟧}}\n";
    let import = &syntax_of_the_header(src).expect("lexes")[0];
    assert_eq!(
        (&*import.module, import.module_at.text(src)),
        ("L.a.b", "a.b")
    );
}

/// It says of a line what the parse tree's leaf says of it: `rooted` is [`antt_elab::cst::UseLeaf::rooted`], and each segment ends where the loader reports the beginning of the
/// path that ends with it ([`antt_elab::cst::UseLeaf::places`]).
#[test]
fn the_path_agrees_with_the_leaf_of_the_parse_tree() {
    for (src, _) in HEADERS {
        let imports = syntax_of_the_header(src).expect("lexes");
        let (toks, cst) = antt_elab::parse_file(src, StackBudget::UNLIMITED).expect("parses");
        let leaves: Vec<_> = cst.uses().into_iter().filter(|l| l.syntax).collect();
        assert_eq!(leaves.len(), imports.len(), "{src}");
        for (leaf, import) in leaves.iter().zip(&imports) {
            let ImportPath::Written { rooted, segments } = &import.path else {
                panic!("{src}: {:?}", import.path);
            };
            assert_eq!(*rooted, leaf.rooted(src, &toks), "{src}");
            let ends: Vec<u32> = segments.iter().map(|s| s.at.end).collect();
            let places = leaf.places(src, &toks);
            let reported: Vec<u32> = places[..ends.len()].iter().map(|p| p.end).collect();
            assert_eq!(ends, reported, "{src}");
            // (what is left of the leaf's whole path is the item's own name)
            assert_eq!(places.len(), ends.len() + 1, "{src}");
        }
    }
}

/// A use of syntax has the path of the line that brought the syntax, whichever of several lines that is.
#[test]
fn a_use_of_syntax_has_the_path_of_its_import_line() {
    let src = "\
from package.L.a use syntax ⟦◌⟧
from M.b use syntax ⟦◌⟧ as ⟪◌⟫
x = ⟪p⟫ ⟦q⟧ ⟪r⟫
";
    let uses = uses_in_file(src).expect("lexes");
    let got: Vec<_> = (uses.iter())
        .map(|u| (u.body.text(src), &*u.module, written(src, &u.path)))
        .collect();
    let (l, m) = (
        (ROOTED, vec![("L", "L"), ("a", "a")]),
        (UNROOTED, vec![("M", "M"), ("b", "b")]),
    );
    assert_eq!(
        got,
        [("p", "M.b", m.clone()), ("q", "L.a", l), ("r", "M.b", m)]
    );
    // (the places are the import line's, not the use's)
    let ImportPath::Written { segments, .. } = &uses[0].path else {
        unreachable!()
    };
    assert_eq!(segments[0].at.start as usize, src.find("M.b").unwrap());
}

/// Of a leaf that a host gives as data antt reports the module by its whole name, and its path as `ImportPath::Given`, with no segments.
#[test]
fn a_line_given_as_data_has_no_segments() {
    let brings = GuestBrings::Syntax {
        name: "⟦◌⟧".into(),
        rename: None,
    };
    let path = ["L", "a", "b"].map(|name| Name::read(name).expect("a name"));
    let scope = GuestScope {
        uses: vec![GuestUse::new(path.into(), true, brings)],
        ..GuestScope::default()
    };
    let syntax = scope.syntax();
    let said: Vec<_> = syntax.iter().map(|s| (&*s.module, &s.path)).collect();
    assert_eq!(said, [("L.a.b", &ImportPath::Given)]);
    let src = "f ⟦x⟧";
    let uses = uses_in_term(src, Span::new(0, src.len()), &syntax).expect("lexes");
    let said: Vec<_> = (uses.iter())
        .map(|u| (u.body.text(src), &*u.module, &u.path))
        .collect();
    assert_eq!(said, [("x", "L.a.b", &ImportPath::Given)]);
}

// ------------------------------------------------------------------------------- a comment's kind

#[test]
fn a_comment_comes_with_its_kind() {
    const CLOSED: Comment = Comment::Block { closed: true };
    const OPEN: Comment = Comment::Block { closed: false };
    let src =
        "a -- one\nb {- two {- in -} -- -} c \"-- no {- no\" x--y {--} -- {- three\n{- open -- ";
    let within = |at: Span| -> Vec<(&str, Comment)> {
        let found = comments_by_kind(src, at);
        // (the places are those of `comments`)
        let places: Vec<Span> = found.iter().map(|(place, _)| *place).collect();
        assert_eq!(places, comments(src, at));
        (found
            .into_iter()
            .map(|(place, kind)| (place.text(src), kind)))
        .collect()
    };
    assert_eq!(
        within(Span::new(0, src.len())),
        [
            ("-- one", Comment::Line),
            ("{- two {- in -} -- -}", CLOSED),
            ("{--}", CLOSED),
            ("-- {- three", Comment::Line),
            ("{- open -- ", OPEN),
        ]
    );
    // nothing after the stretch's end is read: a block comment that the end cuts is not closed there, and a line comment is a line comment still
    let to = |what: &str| Span::new(0, src.find(what).unwrap() + what.len());
    assert_eq!(within(to("a -- o")), [("-- o", Comment::Line)]);
    assert_eq!(
        within(to("{- two {- in -}")),
        [("-- one", Comment::Line), ("{- two {- in -}", OPEN)]
    );
    assert!(within(to("a ")).is_empty());
    // nor is anything before its start
    let from = |what: &str| Span::new(src.find(what).unwrap(), src.len());
    assert_eq!(
        within(from("c \"")),
        [
            ("{--}", CLOSED),
            ("-- {- three", Comment::Line),
            ("{- open -- ", OPEN)
        ]
    );
}

#[test]
#[should_panic(expected = "comments_by_kind: no range of the text between characters")]
fn a_stretch_that_cuts_a_character_is_a_misuse() {
    let src = "⟦ x";
    comments_by_kind(src, Span::new(1, src.len()));
}

// ------------------------------------------------------------------------------- what an exported name is

#[test]
fn an_exported_name_comes_with_what_it_is() {
    let src = "\
pub data Tri : Type 0 where
  lo mid : Tri

pub record Pair (A : Type 0) : Type 0 where
  pub fst : A
  kept : A
  pub ◌∙◌ : A
  pub «in» : A
  pub a_b : A

pub twice : Tri → Tri
twice t = t

pub ruleset Tri·simp = (twice)

helper : Tri → Tri
helper t = t

mod _ (a : Tri) where
  pub same : Tri
  same = a

  mod _ (b : Tri) where
    hidden : Tri
    hidden = b

    pub data Empty : Type 0 where

mod _ (p : Pair Tri) where
  open p use fst as first

  mutual
    pub via-open : Tri
    via-open = first
";
    let (toks, cst) = antt_elab::parse_file(src, StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{}", e.render(src)));
    let rows = exports::list("Lib.M", src, &toks, &cst);
    let field = |field: &str| What::Field {
        record: "Pair".into(),
        field: field.into(),
    };
    let got: Vec<_> = (rows.iter())
        .map(|r| (&*r.name, r.kind, r.what.clone()))
        .collect();
    assert_eq!(
        got,
        [
            ("Tri", "data", What::Data),
            ("lo", "constructor", What::Constructor),
