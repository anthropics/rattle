// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Layout tests (spec §2.2, docs/elaborator/s2-lexing-layout-mixfix.md).

use crate::error::SyntaxErrorKind;
use crate::layout::layout;
use crate::token::{TokKind, lex};

/// The laid-out stream rendered with `⟨ ;; ⟩` for the virtual tokens.
fn lay(src: &str) -> String {
    let toks = layout(src, lex(src).unwrap()).unwrap_or_else(|e| panic!("{}", e.render(src)));
    toks.toks
        .iter()
        .map(|t| match t.kind {
            TokKind::VOpen => "⟨".to_string(),
            TokKind::VSep => ";;".to_string(),
            TokKind::VClose => "⟩".to_string(),
            TokKind::Eof => "$".to_string(),
            _ => t.span.text(src).to_string(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn lay_err(src: &str) -> String {
    match layout(src, lex(src).unwrap()) {
        Ok(_) => panic!("expected a layout error for:\n{src}"),
        Err(e) => {
            assert_eq!(e.kind, SyntaxErrorKind::Layout, "{}", e.render(src));
            e.render(src)
        }
    }
}

#[test]
fn blocks_items_continuations() {
    let src = "\
data N : T where
  z : N
  s : N
    → N
f : N
f = s
  z";
    assert_eq!(
        lay(src),
        "⟨ data N : T where ⟨ z : N ;; s : N → N ⟩ ;; f : N ;; f = s z ⟩ $"
    );
}

#[test]
fn empty_and_one_line_blocks() {
    // empty at end of file, empty before a less-indented line, one-line block
    assert_eq!(lay("data E : T where"), "⟨ data E : T where ⟨ ⟩ ⟩ $");
    assert_eq!(
        lay("data E : T where\nf : E"),
        "⟨ data E : T where ⟨ ⟩ ;; f : E ⟩ $"
    );
    assert_eq!(
        lay("data B : T where tt ff : B\nx : B"),
        "⟨ data B : T where ⟨ tt ff : B ⟩ ;; x : B ⟩ $"
    );
    // a same-line block continues on later lines at its own column
    assert_eq!(
        lay("data B : T where tt : B\n                 ff : B"),
        "⟨ data B : T where ⟨ tt : B ;; ff : B ⟩ ⟩ $"
    );
}

#[test]
fn nested_where_and_mutual_close_together() {
    let src = "\
mutual
  f : A
  f = g where
    g : A
    g = a
h : B";
    assert_eq!(
        lay(src),
        "⟨ mutual ⟨ f : A ;; f = g where ⟨ g : A ;; g = a ⟩ ⟩ ;; h : B ⟩ $"
    );
    // `where` on its own continuation line opens the block at the next line's column
    let src = "f = g\n  where\n  g : A\n  g = a";
    assert_eq!(lay(src), "⟨ f = g where ⟨ g : A ;; g = a ⟩ ⟩ $");
}

#[test]
fn brackets_suspend_layout() {
    // inside a bracket, lines emit nothing — even at a column that would otherwise close or
    // separate — and the matching closer may return to the block column exactly
    let src = "\
f = elim [
  | z ↦ a
  | s n ↦ b
]
g = c";
    assert_eq!(lay(src), "⟨ f = elim [ | z ↦ a | s n ↦ b ] ;; g = c ⟩ $");
    let src = "\
r = record {
  x = a;
}";
    assert_eq!(lay(src), "⟨ r = record { x = a ; } ⟩ $");
    // nested groups close innermost-first, so each closer on its own line at the block column
    // closes the group that is innermost at that point
    let src = "f = g (h [\n  | z ↦ (k\n  x)\n  ]\n)";
    assert_eq!(lay(src), "⟨ f = g ( h [ | z ↦ ( k x ) ] ) ⟩ $");
}

/// §2.2 rule (5): a `do` block.
#[test]
fn do_blocks() {
    // on the next line, right of the block around it; on `do`'s own line; nested
    assert_eq!(
        lay("f = do\n  x ← a\n  b\ng = c"),
        "⟨ f = do ⟨ x ← a ;; b ⟩ ;; g = c ⟩ $"
    );
    assert_eq!(
        lay("f = do x ← a\n       b\n         c\ng = c"),
        "⟨ f = do ⟨ x ← a ;; b c ⟩ ;; g = c ⟩ $"
    );
    assert_eq!(
        lay("f = do\n  x ← a\n  k λ _. do\n    y ← b\n    c\n  d"),
        "⟨ f = do ⟨ x ← a ;; k λ _ . do ⟨ y ← b ;; c ⟩ ;; d ⟩ ⟩ $"
    );
    // empty: nothing right of the block around it follows
    assert_eq!(lay("f = do\ng = c"), "⟨ f = do ⟨ ⟩ ;; g = c ⟩ $");
    assert_eq!(lay("f = do"), "⟨ f = do ⟨ ⟩ ⟩ $");
    // inside a bracket: it opens there, and the closer ends it, wherever the closer stands
    assert_eq!(
        lay("f = g (do\n  x ← a\n  b) c"),
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
    );
    assert_eq!(
        lay("f = g (do\n    x ← a\n    b\n    ) c"),
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
    );
    assert_eq!(lay("f = g (do\n    b\n  ) c"), "⟨ f = g ( do ⟨ b ⟩ ) c ⟩ $");
    assert_eq!(lay("f = (do)"), "⟨ f = ( do ⟨ ⟩ ) ⟩ $");
    // …and so does a separator of that bracket, but not one of a bracket inside the block
    assert_eq!(
        lay("f = elim [ z ↦ do a | s n ↦ do b ]"),
        "⟨ f = elim [ z ↦ do ⟨ a ⟩ | s n ↦ do ⟨ b ⟩ ]  ⟩ $".replace("  ", " ")
    );
    assert_eq!(
        lay("f = (do\n  a\n  b , c)"),
        "⟨ f = ( do ⟨ a ;; b ⟩ , c ) ⟩ $"
    );
    assert_eq!(
        lay("r = record {\n  x = do\n    a\n    b;\n  y = c;\n}"),
        "⟨ r = record { x = do ⟨ a ;; b ⟩ ; y = c ; } ⟩ $"
    );
    assert_eq!(
        lay("f = (do\n  g (a , b)\n  [ φ ↦ c | ψ ↦ d ])"),
        "⟨ f = ( do ⟨ g ( a , b ) ;; [ φ ↦ c | ψ ↦ d ] ⟩ ) ⟩ $"
    );
    // a bracket opened inside the block suspends the block's layout, as any bracket does
    assert_eq!(
        lay("f = do\n  g (a\n    b)\n  c"),
        "⟨ f = do ⟨ g ( a b ) ;; c ⟩ ⟩ $"
    );
    assert!(lay_err("f = do\n  g (a\n  b)\n  c").contains("still open"));
    // the line that ends it may go on with the item around it
    assert_eq!(
        lay("f = do\n    a\n    b\n  where\n    a = c"),
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = let x = do\n          a\n          b\n    in x"),
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
    );
    // `where`, `in` and `=` begin no statement: at the block's own column they end it
    assert_eq!(
        lay("f = do\n  a\n  b\n  where\n    a = c"),
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = let x = do\n  a\n  b\n  in x"),
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
    );
    assert_eq!(
        lay("f = let x : do\n  a\n  = b in x"),
        "⟨ f = let x : do ⟨ a ⟩ = b in x ⟩ $"
    );
    // …right of it they are the statement's
    assert_eq!(
        lay("f = do\n  let x = a\n    in x\n  b"),
        "⟨ f = do ⟨ let x = a in x ;; b ⟩ ⟩ $"
    );
    // after a block of DECLARATIONS a line between two columns is the error it was
    assert!(lay_err("f = a where\n    a = do\n      b\n  c").contains("left of those items"));
}

/// §2.2 rule (6): a `;` ends a `do` block only where it is a record's; every other is left in the
/// block that it stands in.
#[test]
fn a_semicolon_ends_a_do_block_only_in_a_records_braces() {
    assert_eq!(lay("f = do a ; b"), "⟨ f = do ⟨ a ; b ⟩ ⟩ $");
    // beside new lines: the block's column is its first statement's
    assert_eq!(
        lay("f = do a ; b\n       c ; d\n         e\ng = h"),
        "⟨ f = do ⟨ a ; b ;; c ; d e ⟩ ;; g = h ⟩ $"
    );
    // the innermost open block holds it, so an inner block on one line takes the rest
    assert_eq!(
        lay("f = do a ; k λ r. do b ; c"),
        "⟨ f = do ⟨ a ; k λ r . do ⟨ b ; c ⟩ ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = do a ; k (λ r. do b ; c) ; d"),
        "⟨ f = do ⟨ a ; k ( λ r . do ⟨ b ; c ⟩ ) ; d ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = do a ; k do b\n                c\n         ; d"),
        "⟨ f = do ⟨ a ; k do ⟨ b ;; c ⟩ ; d ⟩ ⟩ $"
    );
    // no other bracket has a `;` of its own
    assert_eq!(lay("f = (do a ; b)"), "⟨ f = ( do ⟨ a ; b ⟩ ) ⟩ $");
    assert_eq!(lay("f = (do a ; b , c)"), "⟨ f = ( do ⟨ a ; b ⟩ , c ) ⟩ $");
    assert_eq!(
        lay("f = g {x = do a ; b}"),
        "⟨ f = g { x = do ⟨ a ; b ⟩ } ⟩ $"
    );
    assert_eq!(lay("f = {! do a ; b !}"), "⟨ f = {! do ⟨ a ; b ⟩ !} ⟩ $");
    assert_eq!(
        lay("f = elim [ z ↦ do a ; b | s n ↦ do c ; d ]"),
        "⟨ f = elim [ z ↦ do ⟨ a ; b ⟩ | s n ↦ do ⟨ c ; d ⟩ ] ⟩ $"
    );
    // a record's: it ends every block opened in the braces, and none opened in a bracket inside them
    assert_eq!(
        lay("r = record { x = do a ; y = b }"),
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record { x = k λ r. do a ; y = do k do b ; }"),
        "⟨ r = record { x = k λ r . do ⟨ a ⟩ ; y = do ⟨ k do ⟨ b ⟩ ⟩ ; } ⟩ $"
    );
    assert_eq!(
        lay("r = record\n  { x = do a ; y = b }"),
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record { x = (do a ; b) ; y = c }"),
        "⟨ r = record { x = ( do ⟨ a ; b ⟩ ) ; y = c } ⟩ $"
    );
    // (an update's braces are a record's; those that follow a record's value are not)
    assert_eq!(
        lay("r = record p { x = do a ; y = b }"),
        "⟨ r = record p { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record (do a ; b) { x = do a ; y = b }"),
        "⟨ r = record ( do ⟨ a ; b ⟩ ) { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = f record { x = a } { y = do a ; b }"),
        "⟨ r = f record { x = a } { y = do ⟨ a ; b ⟩ } ⟩ $"
    );
    // (nor are a declaration's; a statement may begin with an update)
    for mark in ["", "pub "] {
        assert_eq!(
            lay(&format!("x = y\n{mark}record R {{x : do a ; b}} : T where")),
            format!("⟨ x = y ;; {mark}record R {{ x : do ⟨ a ; b ⟩ }} : T where ⟨ ⟩ ⟩ $")
        );
    }
    assert_eq!(
        lay("r = record (f a).p.0 { x = do a ; y = b }"),
        "⟨ r = record ( f a ) .p .0 { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record ({ x = do a ; b })"),
        "⟨ r = record ( { x = do ⟨ a ; b ⟩ } ) ⟩ $"
    );
    assert_eq!(
        lay("r = do record p { x = do a ; y = b }"),
        "⟨ r = do ⟨ record p { x = do ⟨ a ⟩ ; y = b } ⟩ ⟩ $"
    );
    // …nor the block that the record stands in
    assert_eq!(
        lay("f = do x ← record { y = do a ; z = b } ; c"),
        "⟨ f = do ⟨ x ← record { y = do ⟨ a ⟩ ; z = b } ; c ⟩ ⟩ $"
    );
    // where no `do` block is open, or a bracket was opened since, it is the parser's to refuse
    assert_eq!(lay("f = a ; b"), "⟨ f = a ; b ⟩ $");
    assert_eq!(lay("f = do g (a ; b)"), "⟨ f = do ⟨ g ( a ; b ) ⟩ ⟩ $");
}

/// A term by itself stands in no block: only its own `do`s open any, a line may begin anywhere, and
/// a term with no `do` comes back token for token.
#[test]
fn a_term_by_itself() {
    use crate::layout::layout_term;
    use crate::span::{LineMap, Span};
    use crate::token::lex_stretch;
    let lay = |src: &str, from: usize| {
        let at = Span {
            start: from as u32,
            end: src.len() as u32,
        };
        let raw =
            lex_stretch(src, at, &[], &LineMap::new(src), crate::token::Guests::NONE).unwrap();
