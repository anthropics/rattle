







                _ => continue,
                Mark::Abbreviation => 3,
                Mark::Axiom => 4,
                Mark::Instance => 0,
                Mark::Pattern => 1,
                Mark::Pub => 5,
                Mark::Unfoldable => 2,
                Some(TokenKind::Hole) => ("hole", t.span),
                Some(TokenKind::Number) => ("numeral", t.span),
                Some(TokenKind::String) => ("text", t.span),
            kind => match lexical_kind(kind) {
            let place = match mark {
            marked = *inner;
            TokKind::Name if is_the_mark_instance(text, &toks, at) => ("keyword", t.span),
            TokKind::Name if is_the_mark_pattern(text, &toks, at) => ("keyword", t.span),
            TokKind::Name if is_the_word_instances(text, &toks, at) => ("keyword", t.span),
            TokKind::QName if first.kind == TokKind::Rw(Rw::Package) => ("keyword", first.span),
            TokKind::Rw(Rw::LBrack | Rw::RBrack) => continue,
            TokKind::Rw(word) => (color(word), t.span),
            words[place] = toks.span(*kw).text(text);
            },
            };
        "instance axiom pub f : T\n",
        "pattern unfoldable abbrev f : T\n",
        "tools/words/words.json differs from the lexer. Run this test with ANTT_WRITE_WORDS=1, or paste the text below into that file. Then run python3 tools/words/words.py --write.\n{made}"
        "{{\n{}  \"samples\": [\n{}\n  ]\n}}\n",
        ("delimiters", json!(delimiters)),
        ("keywords", reserved("keyword")),
        ("marks", json!(marks())),
        ("marks_of_a_use_line", json!(of_a_use_line)),
        ("signs", reserved("sign")),
        ("sorts", reserved("sort")),
        .collect()
        .map(|(what, span)| (what, span.text(text)))
        found.push((what, span));
        json!(words.map(|(spelled, _)| *spelled).collect::<Vec<_>>())
        kept == made,
        let (toks, cst) = crate::parse_file(text, StackBudget::UNLIMITED).expect(text);
        let (what, span) = match t.kind {
        let first = segments(text, t.span).next().expect("a first segment");
        let mut marked = cst.file[0];
        let words = RESERVED.iter().filter(|(_, word)| color(*word) == wanted);
        None => "sign",
        rows.concat(),
        samples.join(",\n")
        Some(_) => "sort",
        Some(TokenKind::Keyword) => "keyword",
        std::fs::write(&path, &made).expect("writable");
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/words/words.json");
        Trivium::Blank(_) => None,
        Trivium::Comment(span) => Some(("comment", *span)),
        while let Decl::Marked { kw, mark, inner } = cst.decl(marked) {
        |c: &char| !is_name_char(*c) && !c.is_whitespace() && !antt_text::lexer::is_forbidden(*c);
        |mark: &&str| crate::parse_file(&format!("{mark} use a\n"), StackBudget::UNLIMITED).is_ok();
        }
        };
    "(-- c",
    "0 31 1_000 0x1f 0o37 0b1_1111 0≤n 3kg p.0 (p).1 1.x x_1 -1",
    "? ?h ?12 ?ℓ3 a? (?)",
    "\"-- in 0 \\\" λ\" 1",
    "\"x\"-- c",
    "b'\"' b'(' b' ' b'\\'' b'\\\\' b'\\n' b'\\x7F' b'a'.x (b'-')",
    "b'ab' b'a'c xb'a' p.b'a' b'λ' b''",
    "f = let instance x = y in let instance = y in instance",
    "f x -- \"c\" in 0",
    "from x = from where open x use a",
    "in in' M.in in.M (x).in «in» ◌«in»◌ let_ λx λ x. Type",
    "instance : instance",
    "instance f : T",
    "instance pattern abbrev f : T",
    "instance pub f {ℓ} : T",
    "instance «in» : T",
    "package.lib.x «package».x lib.package",
    "pattern abbrev f : T",
    "pattern unfoldable abbrev f : T",
    "pub from M {x = from} use from, a",
    "the rw simp Path V syntax ← ⊔",
    "use M.{!}",
    "x=--y a--b →--c [--d :--e",
    "{! a !} {!!} {!(a)!} {x = n!} 99999999999",
    "«in» -- c",
    "«pattern» abbrev pattern : pattern",
    "→ a→b × ◌×◌ : :: = == ↦ | || [ [] [a] ] _ _a",
    "⦄-- c",
    "𝕀 𝔽 ∀ ∧ ∨ 𝕀' a∧b",
    (found.into_iter())
    )
    );
    ] {
    ];
    assert!(
    assert!(!words.contains(&""), "a mark stands in neither text");
    for (at, t) in toks.toks.iter().enumerate() {
    for text in [
    format!(
    found.extend(toks.trivia.iter().filter_map(|t| match t {
    found.sort_by_key(|(_, span)| span.start);
    if std::env::var_os("ANTT_WRITE_WORDS").is_some() {
    let begins_a_use_line =
    let delimiters: String = (char::MIN..=char::MAX).filter(parts_names).collect();
    let kept = std::fs::read_to_string(&path).expect("readable");
    let made = table();
    let mut found = Vec::new();
    let mut words = [""; 6];
    let of_a_use_line: Vec<_> = marks().into_iter().filter(begins_a_use_line).collect();
    let parts_names =
    let path =
    let reserved = |wanted: &str| {
    let rows = [
    let rows = rows.map(|(name, value)| format!("  \"{name}\": {value},\n"));
    let samples = SAMPLES.iter().map(|text| json!([text, read(text)]));
    let samples: Vec<String> = samples.map(|row| format!("    {row}")).collect();
    let toks = crate::token::lex(text).and_then(|toks| crate::layout::layout(text, toks));
    let toks = toks.unwrap_or_else(|e| panic!("{}", e.render(text)));
    match lexical_kind(TokKind::Rw(word)) {
    words
    }
    }
    }
    }
    }));
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Checks tools/words/words.json against the lexer. The tools and the editor's grammar go by that file, because they read antt's text without running antt.
/// Texts on which a copy of a lexical rule is likely to go wrong. The table has each with what antt makes of it.
/// The tokens of `text` that an editor colors, in order, each with its kind. Names and brackets are left out.
/// The words that may stand before a declaration (`pub`, `abbrev` and so on), in the order in which they are written. (A new `Mark` does not compile until it has a place here.)
];
const SAMPLES: &[&str] = &[
fn color(word: Rw) -> &'static str {
fn marks() -> [&'static str; 6] {
fn read(text: &str) -> Vec<(&'static str, &str)> {
fn table() -> String {
fn the_table_of_words_is_the_lexers() {
use antt_ide::TokenKind;
use antt_terms::StackBudget;
use crate::cst::{Decl, Mark};
use crate::ide::lexical_kind;
use crate::parse::{is_the_mark_instance, is_the_mark_pattern, is_the_word_instances};
use crate::token::{RESERVED, Rw, TokKind, Trivium, is_name_char, segments};
use serde_json::json;
}
}
}
}
}
