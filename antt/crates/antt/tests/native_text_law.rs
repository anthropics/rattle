// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The LAW of the `char` and `string` extensions' native operations (see
//! `antt_terms::native::ScalarLiterals::reduce`): at literals, what the extension computes IS what the module's checked
//! body computes. The kernel cannot check it. This test samples it, through the kernel, as `native_ops_law.rs` does for
//! `nat`: the modules' own definitions are admitted a second time under reference names (`lenᴿ`, …), which nothing binds,
//! so they compute by their clauses over the same `Char` and `String`. For a spread of texts conversion must find the
//! native answer and the reference's equal. The reference text is the modules' source with the operations' names changed
//! and its comments, marks, lemmas and data declarations dropped, so it cannot drift.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The operations, by their names in the two modules.
const OPS: [&str; 8] = [
    "len_utf8", "◌++◌", "len", "count", "compare", "char_at", "slice", "find",
];

/// The definitions of `module` from its first operation on, as abbreviations: no comment, mark, `use` line, fixity, data
/// declaration or lemma (the one that stands in a module itself ends in `-def`).
fn definitions(module: &str, from: &str) -> String {
    let body = &module[module.find(from).expect("the module has this line")..];
    let mut out = String::new();
    for block in body.split("\n\n") {
        let lines = block
            .lines()
            .filter(|l| !l.starts_with("--") && !l.starts_with("infix"));
        let lines: Vec<&str> = lines.collect();
        let Some(first) = lines.first() else { continue };
        let bare = ["abbrev ", "pub "]
            .iter()
            .fold(*first, |l, mark| l.strip_prefix(mark).unwrap_or(l));
        let name = bare.split(' ').next().expect("a signature");
        if bare.starts_with("data ") || name.ends_with("_def") {
            continue;
        }
        out += &format!("abbrev {bare}\n{}\n\n", lines[1..].join("\n"));
    }
    out
}

fn reference_module() -> String {
    let mut out = definitions(antt_native::char::MODULE, "abbrev width₃")
        + &definitions(antt_native::string::MODULE, "-- (native) Rust's `push_str`");
    out = out.replace("◌++◌", "◌++ᴿ◌").replace(" ++ ", " ++ᴿ ");
    // (`compare_ℕ` is `nat`'s, and stays; in `char`'s module it is written `compare`)
    out = out
        .replace("compare_ℕ", "\0")
        .replace("(compare (code c)", "(\0 (code c)");
    for f in [
        "len_utf8", "len", "count", "compare", "char_at", "slice", "find", "width₃", "width₂",
        "width", "then", "past", "fits", "same", "begins",
    ] {
        // (whole words: `len` begins `len_utf8`)
        let mut renamed = String::new();
        let mut rest = &*out;
        while let Some(at) = rest.find(f) {
            let after = &rest[at + f.len()..];
            let whole = !after
                .starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | 'ᴿ' | '₂' | '₃'))
                && !rest[..at].ends_with(char::is_alphanumeric);
            renamed += &rest[..at + f.len()];
            renamed += if whole { "ᴿ" } else { "" };
            rest = after;
        }
        out = renamed + rest;
    }
    out = out.replace('\0', "compare_ℕ");
    assert!(
        out.contains("abbrev lenᴿ : String → ℕ")
            && out.contains("len_utf8ᴿ c + lenᴿ s")
            && !out.contains("_def"),
        "renamed the operations, dropped the lemmas:\n{out}"
    );
    format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌-◌, Ordering, compare as compare_ℕ\n\
         from Prim.Native.Char use Char, char, code, nul, len_utf8, IsScalar\n\
         from Prim.Native.String use String, [], ◌∷◌, ◌++◌, len, count, compare, char_at, slice, find\n\
         infixl 65 ◌++ᴿ◌\n\n{out}"
    )
}

/// Texts of one to four bytes a character, the empty one, two in which a beginning repeats, what needs an escape, and the
/// ends of the ranges.
const TEXTS: [&str; 14] = [
    "",
    "a",
    "ab",
    "ba",
    "aab",
    "aaab",
    "λ",
    "aλb",
    "→𝕀",
    "𝕀→",
    "a\0b",
    "\u{7f}\u{80}\u{7ff}\u{800}",
    "\u{ffff}\u{10000}",
    "\u{d7ff}\u{e000}\u{10ffff}",
];

#[test]
fn native_operations_agree_with_their_checked_bodies_at_literals() {
    antt_terms::with_large_stack(|stack| {
        let (mut src, mut names) = (reference_module(), Vec::new());
        let mut law = |ty: &str, native: String, reference: String| {
            let name = format!("law-{}", names.len());
