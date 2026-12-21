// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings of the reader (the lexer, the layout pass, the parser), each on a real text: what a Rust caller gets, field by field.

use super::matter_term::{check, short};
use serde_json::Value;

/// A syntax error's matter, every field ([`short`]): for the tests of what only a plug-in draws, which stand beside their plug-ins (`super::extent`, `super::plugin`).
pub(super) fn of_a_syntax_error(e: &crate::error::SyntaxError, src: &str) -> Value {
    let e = crate::elab::error::ElabError::from(e.clone());
    assert_eq!(
        e.message.matter().map(|found| found.kind()),
        Some(e.kind.clone())
    );
    assert_eq!(e.message.since(), crate::message::Since::Whole);
    short(&e, src)
}

/// Holds what `e` says, whole, to `wanted`: for the tests of [`of_a_syntax_error`].
#[track_caller]
pub(super) fn says(e: &crate::error::SyntaxError, wanted: &str) {
    assert_eq!(e.message.to_string(), wanted);
}

/// Each row: a whole file, which a syntax error stops; the matter of that error, EVERY FIELD ([`short`]). In the order of the codes.
const ROWS: &[(&str, &str)] = &[
    (
        "t : Type 1\nt = f do\n      x\n   → y\n",
        r#"{"code":"arrow-after-a-do-block"}"#,
    ),
    (
        "t : Type 1\nt = coe {x = a} 1 (i. A) b\n",
        r#"{"code":"atomic-expression-wanted-here"}"#,
    ),
    (
        "t : Type 1\nt = do\n  (x y : A) ← e\n  x\n",
        r#"{"code":"bind-of-a-do-block-binds-several"}"#,
    ),
    (
        "t : Type 1\nt = do\n  suc x ← e\n  x\n",
        r#"{"code":"bind-of-a-do-block-matches"}"#,
    ),
    (
        "t : Type 1\nt = Type 0\n{- never closed\n",
        r#"{"code":"block-comment-not-closed"}"#,
    ),
    (
        "from M use syntax quote {◌}\n\nt : Type 1\nt = quote {! x !}\n",
        r#"{"code":"brace-of-a-syntax-is-another-token","comment":false,"syntax":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"}}"#,
    ),
    (
        "from M use syntax quote {◌}\n\nt : Type 1\nt = quote {- x -}\n",
        r#"{"code":"brace-of-a-syntax-is-another-token","comment":true,"syntax":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"}}"#,
    ),
    (
        "t : Type 1\nt = Type 0 )\n",
        r#"{"code":"cannot-continue","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1\nt = Type 0 in x\n",
        r#"{"code":"cannot-continue","found":{"form":"word","word":"in"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1\nt = do\n  x )\n",
        r#"{"code":"cannot-continue","found":{"form":"right-parenthesis"},"in_a_do_block":true}"#,
    ),
    (
        "t : Type 1\nt = do\n  x where y = z\n",
        r#"{"code":"cannot-continue","found":{"form":"word","word":"where"},"in_a_do_block":true}"#,
    ),
    (
        "t : Type 1\nt = f axiom\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"if-meant-as-a-name","word":"axiom"}}],"code":"cannot-continue","found":{"form":"word","word":"axiom"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1\nt = λ_. x )\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"code":"cannot-continue","found":{"form":"dot"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1 = Type 0\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"stray-sign","sign":"="}}],"code":"cannot-continue","found":{"form":"word","word":"="},"in_a_do_block":false}"#,
    ),
    (
        "t : [ x, ] → A\n",
        r#"{"code":"comma-after-a-cofibration"}"#,
    ),
    (
        "data D : Type 0 where\n  c {ℓ} : D\n",
        r#"{"code":"constructor-declares-level-parameters"}"#,
    ),
    (
        "t : Type 1\nt = {!--x !}\n",
        r#"{"before":"!","code":"dashes-right-after-a-character","not_drawn":null}"#,
    ),
    (
        "t : Type 1\nt = (a).--b\n",
        r#"{"code":"dashes-want-a-space"}"#,
    ),
    (
        "t : Type 1\nt = a.--b\n",
        r#"{"code":"dashes-want-a-space"}"#,
    ),
    ("do : Type 1\n", r#"{"code":"declaration-begins-with-do"}"#),
    (
        "t : Type 1\nt = do\n",
        r#"{"code":"do-block-with-no-statement"}"#,
    ),
    (
        "t : Type 1\nt = a.(b)\n",
        r#"{"code":"dot-after-a-name-has-no-use"}"#,
    ),
    (
        "t : Type 1\nt = ...\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"..."}}],"code":"dot-by-itself-has-no-use"}"#,
    ),
    (
        "t : Type 1\nt = a .(b)\n",
        r#"{"code":"dot-by-itself-has-no-use"}"#,
    ),
    (
        "t : Type 1\nt = elim x []\n",
        r#"{"code":"empty-brackets-are-a-name","group":{"form":"the-cases"}}"#,
    ),
    (
        "t : Type 1\nt = hcom 0 1 a []\n",
        r#"{"code":"empty-brackets-are-a-name","group":{"form":"the-tubes"}}"#,
    ),
    ("t : Type 1\nt = «»\n", r#"{"code":"empty-escape"}"#),
    (
        "t : (i : 𝕀) → Type 0 [ 0 ↦ a ]\nt = a\n",
        r#"{"code":"equals-wanted-in-a-cofibration"}"#,
    ),
    (
        "t : Type 1\nt = x»\n",
        r#"{"code":"escape-closer-with-no-opener"}"#,
    ),
    ("t : Type 1\nt = «in\n", r#"{"code":"escape-not-closed"}"#),
    (
        "t : Type 1\nt = a«in»\n",
        r#"{"code":"escape-set-tight-after-a-part"}"#,
    ),
    (
        "data \"a\" : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"quoted-text","text":"\"a\""}}"#,
    ),
    (
        "data D (x : A).f : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-binder-or","stop":":"},"found":{"form":"projection","text":".f"}}"#,
    ),
    (
        "data ?x : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"hole","text":"?x"}}"#,
    ),
    (
        "data A.b : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"qualified-name","text":"A.b"}}"#,
    ),
    (
        "data D 0 : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-binder-or","stop":":"},"found":{"form":"numeral","text":"0"}}"#,
    ),
    (
        "data do : Type 0 where\n",
        r#"{"as_a_name":"do","code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"do"}}"#,
    ),
    (
        "data in : Type 0 where\n",
        r#"{"as_a_name":"in","code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"in"}}"#,
    ),
    (
        "data deriving : Type 0 where\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"deriving"}}"#,
    ),
    (
        "infixl x ◌+◌\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-precedence-level"},"found":{"form":"name","text":"x"}}"#,
    ),
    (
        "open x\n\nt : Type 1\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"the-list-of-an-open"},"found":{"form":"new-declaration"}}"#,
    ),
    (
        "open x use (y)\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"the-list-of-an-open"},"found":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : (A : Type 0) -> (x : A) A\nt = Type 0\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"->"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"arrow-after-the-binders"},"found":{"form":"name","text":"->"}}"#,
    ),
    (
        "t : Type 1\nt =\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"end-of-file"}}"#,
    ),
    (
        "t : Type 1\nt = (x : A)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"ascription"}}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"arrow-after-the-binders"},"found":{"form":"end-of-file"}}"#,
    ),
    (
        "t : Type 1\nt = elim x [zero ↦ a ]\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name","name":"[zero"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"bracket-beginning","group":{"form":"the-cases"}},"found":{"form":"name","text":"[zero"}}"#,
    ),
    (
        "t : Type 1\nt = elim x as P zero\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-atomic-expression"},"found":{"form":"end-of-file"}}"#,
    ),
    (
        "t : Type 1\nt = f ()\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"()"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"right-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = hcom 0 1 (λ x. x) let y = z in y [ ]\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"bracket-beginning","group":{"form":"the-tubes"}},"found":{"form":"word","word":"let"}}"#,
    ),
    (
        "t : Type 1\nt = let x = Type 0 Type 0\n\nu : Type 1\nu = Type 0\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"let-with-no-in"}}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"word","word":"in"},"found":{"form":"new-declaration"}}"#,
    ),
    (
        "t : Type 1\nt = open ? use x in x\n",
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"word","word":"open"}}"#,
    ),
    (
        "t : Type 1\nt = record { f = do a; b ← c; g = d }\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":";","form":"semicolon-ended-a-do-block"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"word","word":"="},"found":{"form":"name","text":"←"}}"#,
    ),
    (
        "record R : Type 0 where\n  f {ℓ} : R\n",
        r#"{"code":"field-declares-level-parameters"}"#,
    ),
    (
        "t : Type 1\nt =\tx\n",
        r#"{"code":"forbidden-character","why":{"not_yet_data":"what-antt-text-says"}}"#,
    ),
    (
        "t : Type 1\nt = «a\tb»\n",
        r#"{"code":"forbidden-character","why":{"not_yet_data":"what-antt-text-says"}}"#,
    ),
    (
        "t : Type 1\nt = (Type 0 }\n",
        r#"{"closer":{"form":"right-parenthesis"},"code":"group-closed-by-another-closer","found":{"form":"right-brace"}}"#,
    ),
    (
        "t : Type 1\nt = {! f {x !} !}\n",
        r#"{"closer":{"form":"right-brace"},"code":"group-closed-by-another-closer","found":{"form":"hole-close"}}"#,
    ),
    (
        "t : Type 1\nt = (\n",
        r#"{"code":"group-never-closed","opened_at":"(","opener":{"form":"left-parenthesis"},"reached":{"form":"end-of-file"}}"#,
    ),
    (
        "t : Type 1\nt = (Type 0 in Type 0)\n",
        r#"{"closer":{"form":"right-parenthesis"},"code":"group-not-closed","found":{"form":"word","word":"in"},"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = a.{b}\n",
        r#"{"code":"group-outside-the-header"}"#,
    ),
    (
        "t : Type 1\nt = Type 0\n\nuse a.b\n",
        r#"{"code":"header-line-below-a-declaration","line":"use"}"#,
    ),
    (
        "open (?).f use x\n",
        r#"{"code":"hole-in-the-value-of-an-open"}"#,
    ),
    (
        "t : Type 1\nt = a◌◌b\n",
        r#"{"code":"hole-of-no-operator","word":"a◌◌b"}"#,
    ),
    (
        "t : Type 1\nt = f {x : A}\n",
        r#"{"code":"implicit-binder-inside-an-expression"}"#,
    ),
    (
        "t : Type 1\nt = do\n  let x = y\n",
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"something-else"}}"#,
    ),
    (
        "t : Type 1\nt = do\n  let x = y\n  in x\n",
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"an-in-on-the-next-line"}}"#,
    ),
    (
        "t : Type 1\nt = do\n  x ← y\n",
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"something-else"}}"#,
    ),
    (
        "t : Type 1\nt = record { f = do let x = y; g = z }\n",
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"the-semicolon-of-a-record"}}"#,
    ),
    (
        "t : Type 1\nt = x\n  where\n      x : Type 1\n    y : Type 1\n",
        r#"{"code":"line-between-two-blocks","column":5,"enclosing_column":1,"items_column":7}"#,
    ),
    (
        "  t : Type 1\nu : Type 1\n",
        r#"{"code":"line-left-of-the-first-declaration","column":1,"first_column":3}"#,
    ),
    (
        "t : Type 1\nt = Type 0\n  ) x\n",
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1\nt = Type 0\n  x )\n",
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
    ),
    (
        "t : Type 1\nt = do\n  x\n    ) y\n",
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":true}"#,
    ),
    (
        "mod _ (A : Type 0)\n  t : Type 1\n",
        r#"{"code":"line-under-a-module-header-with-no-where","header_at":"mod"}"#,
    ),
    (
        "t : Type 1\nt = (a\nb)\n",
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = (a\nλ_ b)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = (elim x [zero ↦ a\nb)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name-in-short","name":"[zero"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = (elim x [zero ↦ λ_. a\nb)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name-in-short","name":"[zero"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = («λ_» a\nb)\n",
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = (λ_. a\nb)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
    ),
    (
        "t : Type 1\nt = [ a\nb ]\n",
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"[","opener":{"form":"word","word":"["}}"#,
    ),
    (
        "t : Type 1\nt = {! a\nb !}\n",
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"{!","opener":{"form":"hole-open"}}"#,
    ),
    (
        "abbrev axiom t : Type 1\n",
        r#"{"code":"mark-of-a-body-on-an-axiom","mark":"abbrev"}"#,
    ),
    (
        "unfoldable axiom t : Type 1\n",
        r#"{"code":"mark-of-a-body-on-an-axiom","mark":"unfoldable"}"#,
    ),
    (
        "pub pub t : Type 1\nt = Type 0\n",
        r#"{"code":"mark-written-twice","mark":"pub"}"#,
    ),
    (
        "abbrev data D : Type 0 where\n",
        r#"{"before":{"form":"mark-of-a-body-before-no-definition"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"data"},"last":"abbrev"}"#,
    ),
    (
        "axiom data D : Type 0 where\n",
        r#"{"before":{"form":"axiom-before-no-signature"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"data"},"last":"axiom"}"#,
    ),
    (
        "pub 0\n",
        r#"{"before":{"form":"no-declaration"},"code":"marks-before-what-takes-none","found":{"form":"numeral","text":"0"},"last":"pub"}"#,
    ),
    (
        "pub mutual\n  t : Type 1\n  t = Type 0\n",
        r#"{"before":{"form":"pub-before-a-block"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"mutual"},"last":"pub"}"#,
    ),
    (
        "pub unfolding f\n",
        r#"{"before":{"form":"an-unfolding-line"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"unfolding"},"last":"pub"}"#,
    ),
    (
        "unfoldable pub 0\n",
        r#"{"before":{"form":"no-declaration"},"code":"marks-before-what-takes-none","found":{"form":"numeral","text":"0"},"last":"pub"}"#,
    ),
    (
        "pub abbrev t : Type 1\nt = Type 0\n",
        r#"{"code":"marks-out-of-order"}"#,
    ),
    (
        "instance pub data D : Type 0 where\n",
        r#"{"code":"instance-before-no-signature"}"#,
    ),
    (
        "mutual\n\nt : Type 1\nt = Type 0\n",
        r#"{"code":"mutual-block-with-no-declaration"}"#,
    ),
    (
        "t : Type 1\nt = M.f.@where.g n\n",
        r#"{"code":"name-that-antt-made","of":{"form":"a-function-of-a-where-block"}}"#,
    ),
    (
        "t : Type 1\nt = f.@unfolding\n",
        r#"{"code":"name-that-antt-made","of":{"form":"a-body"}}"#,
    ),
    (
        "t : Type 1\nt = f.@abbrev›\n",
        r#"{"code":"name-that-antt-made","of":{"form":"an-abbrev-of-a-block"}}"#,
    ),
    (
        "t : Type 1\nt = D (x.@unfold-1 n)\n",
        r#"{"code":"name-that-antt-made","of":{"form":"an-unfold-in"}}"#,
    ),
    (
        "t : Type 1\nt = M.@{a,b}\n",
        r#"{"code":"name-that-antt-made","of":{"form":"something-else"}}"#,
    ),
    ("t : Type 1\nt = x@1\n", r#"{"code":"name-with-a-mark"}"#),
    (
        "t : Type 1\nt = 1@0\n",
        r#"{"code":"name-with-the-mark-zero"}"#,
    ),
    (
        "t : Type 1\nt = hcom 0 1 coe 0 1 (i. A) λ x. x [ ]\n",
        r#"{"code":"needs-parentheses-here","found":{"form":"word","word":"λ"}}"#,
    ),
    (
        "f : Type 1\nf as bs = as\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"if-meant-as-a-name","word":"as"}}],"before":{"form":"word","word":"as"},"begins":"f","code":"neither-signature-nor-definition"}"#,
    ),
    (
        "t := Type 0\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":":="}}],"before":{"form":"end-of-file"},"begins":"t","code":"neither-signature-nor-definition"}"#,
