// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks tools/words/words.json against the lexer. The tools and the editor's grammar go by that file, because they read antt's text without running antt.

use crate::cst::{Decl, Mark};
use crate::ide::lexical_kind;
use crate::parse::{is_the_mark_instance, is_the_mark_pattern, is_the_word_instances};
use crate::token::{RESERVED, Rw, TokKind, Trivium, is_name_char, segments};
use antt_ide::TokenKind;
use antt_terms::StackBudget;
use serde_json::json;

/// Texts on which a copy of a lexical rule is likely to go wrong. The table has each with what antt makes of it.
const SAMPLES: &[&str] = &[
    "x=--y a--b →--c [--d :--e",
    "\"x\"-- c",
    "«in» -- c",
    "(-- c",
    "⦄-- c",
    "f x -- \"c\" in 0",
    "\"-- in 0 \\\" λ\" 1",
    "b'\"' b'(' b' ' b'\\'' b'\\\\' b'\\n' b'\\x7F' b'a'.x (b'-')",
    "b'ab' b'a'c xb'a' p.b'a' b'λ' b''",
    "0 31 1_000 0x1f 0o37 0b1_1111 0≤n 3kg p.0 (p).1 1.x x_1 -1",
    "in in' M.in in.M (x).in «in» ◌«in»◌ let_ λx λ x. Type",
    "package.lib.x «package».x lib.package",
    "→ a→b × ◌×◌ : :: = == ↦ | || [ [] [a] ] _ _a",
    "𝕀 𝔽 ∀ ∧ ∨ 𝕀' a∧b",
    "? ?h ?12 ?ℓ3 a? (?)",
    "{! a !} {!!} {!(a)!} {x = n!} 99999999999",
    "use M.{!}",
    "the rw simp Path V syntax ← ⊔",
    "pattern abbrev f : T",
    "pattern unfoldable abbrev f : T",
    "«pattern» abbrev pattern : pattern",
    "instance f : T",
    "instance pub f {ℓ} : T",
    "instance «in» : T",
    "instance pattern abbrev f : T",
    "instance : instance",
    "f = let instance x = y in let instance = y in instance",
    "pub from M {x = from} use from, a",
    "from x = from where open x use a",
];

fn color(word: Rw) -> &'static str {
    match lexical_kind(TokKind::Rw(word)) {
        Some(TokenKind::Keyword) => "keyword",
        Some(_) => "sort",
        None => "sign",
    }
}

/// The tokens of `text` that an editor colors, in order, each with its kind. Names and brackets are left out.
fn read(text: &str) -> Vec<(&'static str, &str)> {
    let toks = crate::token::lex(text).and_then(|toks| crate::layout::layout(text, toks));
    let toks = toks.unwrap_or_else(|e| panic!("{}", e.render(text)));
    let mut found = Vec::new();
    for (at, t) in toks.toks.iter().enumerate() {
        let first = segments(text, t.span).next().expect("a first segment");
        let (what, span) = match t.kind {
            TokKind::Rw(Rw::LBrack | Rw::RBrack) => continue,
            TokKind::Rw(word) => (color(word), t.span),
            TokKind::QName if first.kind == TokKind::Rw(Rw::Package) => ("keyword", first.span),
            TokKind::Name if is_the_mark_pattern(text, &toks, at) => ("keyword", t.span),
            TokKind::Name if is_the_mark_instance(text, &toks, at) => ("keyword", t.span),
            TokKind::Name if is_the_word_instances(text, &toks, at) => ("keyword", t.span),
            kind => match lexical_kind(kind) {
                Some(TokenKind::Number) => ("numeral", t.span),
                Some(TokenKind::String) => ("text", t.span),
                Some(TokenKind::Hole) => ("hole", t.span),
                _ => continue,
            },
        };
        found.push((what, span));
    }
    found.extend(toks.trivia.iter().filter_map(|t| match t {
