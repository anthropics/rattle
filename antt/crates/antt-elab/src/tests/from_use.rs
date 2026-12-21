// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `from a.b use c`, `use a.b t` and `open r use c`: each beside the form with brackets that means the same.

use super::sexp;
use crate::cst::{Cst, Decl, UseLeaf};
use crate::session::{CheckOptions, MemoryModules, check_modules};
use crate::span::Span;
use crate::token::{Rw, TokKind, Tokens};
use antt_terms::StackBudget;

const ANY: StackBudget = StackBudget::UNLIMITED;

/// A text with no brackets, and the text with brackets that it turns from.
const TWINS: [(&str, &str); 27] = [
    (
        "from M use a, b as c, N.d, syntax ⟦◌⟧\nx = ⟦ ( ⟧",
        "use M.{a, b as c, N.d, syntax ⟦◌⟧}\nx = ⟦ ( ⟧",
    ),
    (
        "unfoldable pub from a.b use c as d",
        "unfoldable pub use a.b.{c as d}",
    ),
    ("from M x {ℓ} y use a", "use (M x {ℓ} y).{a}"),
    ("from M {0, 1} use a", "use (M {0, 1}).{a}"),
    ("pub from M .. use f", "pub use (M ..).{f}"),
    ("from Basic use *", "use Basic.*"),
    ("pub from a.«in» use *", "pub use a.«in».*"),
    ("from package.a.b use *", "use package.a.b.*"),
    ("from M use * as x", "use M.* as x"),
    ("from M use N.*, «*», T.«*»", "use M.{N.*, *, T.«*»}"),
    ("from M use\nx = y", "use M.{}\nx = y"),
    ("from M x use\nx = y", "use (M x).{}\nx = y"),
    ("from package.M use a", "use package.M.{a}"),
    ("from package.M x use a", "use (package.M x).{a}"),
    ("use M x y", "use (M x y)"),
    ("pub use package.M x y as N", "pub use (package.M x y) as N"),
    ("use M ..\nuse M .. as N", "use (M ..)\nuse (M ..) as N"),
    ("use M\nuse a.b as N", "use M\nuse a.b as N"),
    (
        "from from from use from, syntax\nfrom : T",
        "use (from from).{from, syntax}\nfrom : T",
    ),
    (
        "from P use syntax quote {◌} as q (◌), a\nx = q ( { )",
        "use P.{syntax quote {◌} as q (◌), a}\nx = q ( { )",
    ),
    (
        "from P use syntax ⟦◌⟧\nfrom M ⟦ (f {x = y}) use a\nuse M ⟧\nx = ⟦ ( ⟧",
        "use P.{syntax ⟦◌⟧}\nuse (M ⟦ (f {x = y})).{a}\nuse (M ⟧)\nx = ⟦ ( ⟧",
    ),
    (
        "x = y\nfrom M x use a\nuse M x as N\nmod _ where\n  from M x use b\n  use M {0}",
        "x = y\nuse (M x).{a}\nuse (M x) as N\nmod _ where\n  use (M x).{b}\n  use (M {0})",
    ),
    ("mod _ where from M x use b", "mod _ where use (M x).{b}"),
    (
        "open r use a, b as c, f.d, f.{g, h.{i}}, 0 as z, «*», f.*\nx = M.y",
        "open r use {a, b as c, f.d, f.{g, h.{i}}, 0 as z, *, f.*}\nx = M.y",
    ),
    (
        "f = a.b where open r.s use a, f.d\ng = a.b",
        "f = a.b where open r.s use {a, f.d}\ng = a.b",
    ),
    (
        "record R : T where\n  f : S\n  pub open f use a, g.b\n  h : M.S\n  open h use *",
        "record R : T where\n  f : S\n  pub open f use {a, g.b}\n  h : M.S\n  open h use *",
    ),
    ("open f\n    from use from", "open f\n    from use {from}"),
];

#[track_caller]
fn parsed(text: &str) -> (Tokens, Cst) {
    crate::parse_file(text, ANY).unwrap_or_else(|e| panic!("{text}: {}", e.render(text)))
}

/// All that the tree says of a text, but for places.
#[track_caller]
fn told(text: &str) -> String {
    let (toks, cst) = parsed(text);
    let word = |t| (toks.text(text, t), toks.kind(t));
    let leaf = |it: &UseLeaf| {
        let groups = Vec::from_iter(it.groups.iter().map(|t| word(*t)));
        let marks = (it.public, it.unfoldable, it.syntax);
        let last = |at: &Span| (at.text(text).rsplit('.').next()).map(crate::token::name_spelled);
        let places = Vec::from_iter(it.places(text, &toks).iter().map(last));
        let asked = (it.rooted(text, &toks), it.glob(text, &toks));
        assert_eq!(it.places(text, &toks).last(), Some(&toks.span(it.path)));
        let places = (places.len(), &places[..places.len() - 1]);
        let names = (word(it.path), it.alias.map(word), it.whole(text, &toks));
        format!("{groups:?} {names:?} {marks:?} {asked:?} {places:?}")
    };
    let applied = cst.decls.iter().filter_map(|d| match d {
        Decl::Use(line) => line.applied.as_ref().map(|it| {
            let (first, last) = cst.expr_toks(it.whole);
            let words = Vec::from_iter((first.0..=last.0).map(|k| word(crate::token::TokIx(k))));
            let levels = it.levels.as_ref().map(Vec::len);
            format!(
                "{words:?} {levels:?} {:?} {}",
                it.rest.map(word),
                line.in_the_body
            )
        }),
        _ => None,
    });
    let syntax = (toks.syntax.iter()).map(|it| format!("{} {} {}", it.module, it.export, it.open));
    let leaves = [cst.uses(), cst.uses_in_the_body()].map(|all| all.iter().map(leaf).collect());
    let all: [Vec<String>; 2] = leaves;
    let rest = Vec::from_iter(applied.chain(syntax));
    format!("{}\n{all:#?}\n{rest:#?}", sexp::file(text, &toks, &cst))
}

#[track_caller]
fn turned(text: &str) -> String {
    let new = crate::fmt::with_the_new_imports((text, None), ANY, &Default::default(), None);
    // (with no plug-in at hand, a use of syntax is read by its pair alone)
    new.unwrap_or_else(|_| {
        let (toks, cst) = parsed(text);
        Some(crate::fmt::uses::with_no_brackets(text, &toks, &cst, None).text)
    })
    .expect(text)
}

fn words(text: &str) -> Vec<&str> {
    text.split_whitespace().collect()
}

#[test]
fn each_form_has_the_tree_of_its_twin() {
    for (new, old) in TWINS {
        assert_eq!(told(new), told(old), "{new}");
        let (scanned, parsed) = crate::session::header_scanned_and_parsed(new, ANY);
        assert_eq!(Some(scanned), parsed, "{new}");
        assert_eq!((turned(old), turned(new)), (new.into(), new.into()));
    }
}

#[test]
fn a_list_goes_on_over_indented_lines_and_may_end_in_a_comma() {
    for (new, old) in [
        (
            "from M\n  x\n  use\n  a\n  , b,\nx = y",
            "use (M x).{a, b}\nx = y",
        ),
        ("pub\n  from M use a,\n b\nx = y", "pub use M.{a, b}\nx = y"),
        ("from M (f\n  x\n) use a", "use (M (f x)).{a}"),
        ("use M\n  x\n  as N\nx = y", "use (M x) as N\nx = y"),
        (
            "from P use syntax ⟦◌⟧,\n⟦ ( ⟧ = y",
            "use P.{syntax ⟦◌⟧}\n⟦ ( ⟧ = y",
        ),
        ("from P use syntax\n◌+◌ = y", "use P.{syntax}\n◌+◌ = y"),
        (
            "open r use a,\n  f.b,\nM.c + x = y",
            "open r use {a, f.b}\nM.c + x = y",
        ),
        (
            "open (f\n  x\n) use a.b\n! x = M.y",
            "open (f x) use {a.b}\n! x = M.y",
        ),
        (
            "open do\n    x\n    use a.b",
            "open do\n    x\n    use {a.b}",
        ),
    ] {
        assert_eq!(told(new), told(old), "{new}");
        let (scanned, parsed) = crate::session::header_scanned_and_parsed(new, ANY);
        assert_eq!(Some(scanned), parsed, "{new}");
    }
}

#[test]
fn which_tokens_stand_for_the_brackets() {
    let text = "from M x y use a, b,\nuse M x as N\nfrom M use *\nfrom M use\nopen r use a, f.b\n";
    let (toks, cst) = parsed(text);
    let word = |t| toks.written(text, t);
    let of = |d: &Decl| match d {
        Decl::Use(line) => {
            let applied = (line.applied.iter()).flat_map(|it| [it.open, it.close]);
            let group = match line.tree {
                crate::cst::UseTree::Group {
                    dot, open, close, ..
                } => vec![dot, open, close],
                _ => Vec::new(),
            };
            let ends = <[_; 2]>::from(line.span_tokens());
            Vec::from_iter(applied.chain(group).chain(ends).map(word)).join(" ")
        }
        Decl::Open(line) => [line.using.open, line.using.close].map(word).join(" "),
        _ => unreachable!("no other line"),
    };
    assert_eq!(
        Vec::from_iter(cst.decls.iter().map(of)),
        [
            "M y use use , from ,",
            "M x use N",
            "from *",
            "use use use from use",
            "use b"
        ]
    );
}

#[test]
fn elsewhere_from_is_a_name() {
    for text in [
        "from : T\nfrom = x",
        "from {ℓ} : T\nfrom x (c y) = x\nfrom package.a.c = y\nuse M x",
        "pub from : T\nuse M x",
        "record R : T where\n  from : S\n  open from use a",
        "data D : T where\n  from to : D",
        "f = λ from. from\ng from = record {\n  from = from }",
        "f = do\n  from x\n  from ← y\n  from",
        "f = g\n  from\nuse M x",
        "x =\n  from zero\n    where open r use {from}",
        "x = do\n  from zero\n  where\n    open r use {from}",
        "use P.{syntax ⟦◌⟧}\nmodule (x :\n  from ⟦ use ⟧)\ny : T",
        "use P.{syntax ⟦◌⟧}\nmod A (x :\n  from ⟦ use ⟧) where\ny =\n  from ⟦ use ⟧",
        "f r =\n  from a where open r use {a}",
        "f r from = k a\n  from\n   where open r use {a}",
        "f r = let y = a in\n  from y\n   where open r use {a}",
        "mod _ (x : T) where\n f =\n  from x\n use (M x).{a}",
        "data D :\n  from T where\nuse (M x).{a}",
        "use M.{\n  from,\n  to\n}\nuse N",
        "use from\nuse from as x\nuse M.{from as x}",
        "open r use {\n  from\n}\nopen s use a",
        "«from» x = y",
    ] {
        let from = TokKind::Rw(Rw::From);
        assert!(parsed(text).0.toks.iter().all(|t| t.kind != from), "{text}");
    }
}

#[test]
fn what_is_refused() {
    for (text, code, at) in [
        ("from M use {a}", "brace-on-a-from-line", "{"),
        ("from M use a, N.{b}", "brace-on-a-from-line", "{"),
        ("from M use *, a", "star-beside-more", "*"),
        ("from M use a, *", "star-beside-more", "*"),
        ("from M x use *", "star-beside-more", "*"),
        ("open r use a, *", "star-beside-more", "*"),
        ("open r use *", "expected-and-found", "*"),
        ("open r use\nx = y", "expected-and-found", ""),
        ("from M, N use a", "expected-and-found", ","),
        ("from (M x) use a", "expected-and-found", "("),
        ("from M use (from N use a)", "expected-and-found", "("),
        ("from M use from N use a", "cannot-continue", "N"),
        ("from M use a b", "cannot-continue", "b"),
        ("from M ? use a", "hole-given-to-a-module", "?"),
        ("use M ?", "hole-given-to-a-module", "?"),
        ("use M x.{a}", "module-applied-in-another-form", "."),
        ("from M x .. use a", "module-applied-in-another-form", ".."),
        (
            "from M use package.a",
            "package-elsewhere-in-a-header",
            "package.a",
        ),
        (
            "x = y\nfrom M use a",
            "header-line-below-a-declaration",
            "from",
        ),
        ("x = y where from M x use a", "not-in-a-where-block", "from"),
        (
            "abbrev from M use a",
            "marks-before-what-takes-none",
            "from",
        ),
        ("from M .. use a\nx = y", "two-dots-beside-more", ".."),
        ("from M t use a\nx = @", "unexpected-character", "@"),
        (
            "from package.package use M",
            "package-after-use-package",
            "p",
        ),
        (
            "from M t use\nuse N t as P\nx = @",
            "unexpected-character",
            "@",
        ),
        // (the parser's refusal goes before the lexer's, which lacks the syntax)
        (
            "use P {syntax ⟦◌⟧}\nx = ⟦ \" ⟧",
            "expected-and-found",
            "⟦◌⟧",
        ),
    ] {
        let e = crate::parse_file(text, ANY).expect_err(text);
        let said = e.message.matter().map_or("", |it| it.code());
        assert_eq!((said, e.span.text(text)), (code, at), "{text}");
    }
}

#[test]
fn a_file_as_read_has_the_word_package() {
    for text in [
        "from package.M use a",
        "use (package.M x)",
        "use package.M x",
    ] {
        let read = crate::plugin::file_as_read(text, crate::token::Guests::NONE).expect(text);
        assert!(read.iter().any(|it| it.text == "package.M"), "{text}");
    }
}

#[test]
fn a_hosts_tree_has_the_forms_with_brackets_alone() {
    for text in ["from M use a", "M x", "M .."] {
        let all = Span::new(0, text.len());
        assert!(crate::plugin::use_tree_at(text, all, ANY).is_err());
        let end = crate::plugin::use_tree_end(text, 0).expect("an end");
        assert_eq!(&text[..end], words(text)[0]);
    }
}

#[test]
fn a_hosts_line_has_either_form() {
    use crate::plugin::{import_line_at, use_tree_at};
    let all = |text: &str| Span::new(0, text.len());
    let said = |leaves: Vec<crate::session::entry::GuestUse>| {
        Vec::from_iter(
            (leaves.into_iter())
                .map(|it| (it.path, it.rooted, it.brings, it.places.len(), it.applied)),
        )
    };
    let line = |text: &str| said(import_line_at(text, all(text), ANY).expect(text));
    let place = crate::fmt::Place {
        column: 8,
        indent: 0,
