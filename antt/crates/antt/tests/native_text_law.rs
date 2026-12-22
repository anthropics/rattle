






                        "String",
                        format!("slice {q} {i} {j}"),
                        format!("sliceᴿ {q} {i} {j}"),
                    "Char",
                    "Ordering",
                    "String",
                    );
                    format!("char_at {q} {i}"),
                    format!("char_atᴿ {q} {i}"),
                    format!("compare {q} {t}"),
                    format!("compareᴿ {q} {t}"),
                    format!("slice {q} {a} {b}"),
                    format!("sliceᴿ {q} {a} {b}"),
                    law(
                "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {native} | i = 1 ↦ {reference} ]\n{name} i = {reference}\n\n"
                "Char",
                && !rest[..at].ends_with(char::is_alphanumeric);
                ("0", far),
                ("1", far),
                (far, "1"),
                (far, farther),
                (farther, far),
                );
                );
                );
                ..CheckOptions::on(stack)
                .starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | 'ᴿ' | '₂' | '₃'))
                for j in 0..=s.len() + 1 {
                format!("char_at {q} {far}"),
                format!("char_atᴿ {q} {far}"),
                format!("{}: {:?} {why}", d.name, d.status)
                law(
                law(
                law(
                law("String", format!("{q} ++ {t}"), format!("{q} ++ᴿ {t}"));
                law("ℕ", format!("find {q} {t}"), format!("findᴿ {q} {t}"));
                law("ℕ", format!("len_utf8 {c}"), format!("len_utf8ᴿ {c}"));
                let c = lit(c.encode_utf8(&mut [0; 4]));
                let t = lit(t);
                let why = (d.errors.first()).map_or(String::new(), |e| e.message.finding());
                natives,
                }
            "the native result and the body disagree (or the reference module failed):\n{}",
            && !out.contains("_def"),
            && out.contains("len_utf8ᴿ c + lenᴿ s")
            &src,
            ));
            );
            .collect();
            .expect("all three are offered");
            .filter(|d| d.status != Status::Admitted)
            .filter(|l| !l.starts_with("--") && !l.starts_with("infix"));
            .fold(*first, |l, mark| l.strip_prefix(mark).unwrap_or(l));
            .iter()
            .lines()
            .map(|d| {
            .select("nat,char,string")
            // positions past 2⁶⁴
            0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x1_0000, 0x10_FFFF,
            ] {
            antt_native::char::OPS.len() + antt_native::string::OPS.len()
            assert!(checked.decls.iter().any(|d| &d.name == n), "{n} missing");
            CheckOptions {
            continue;
            failures.is_empty(),
            failures.join("\n")
            for (a, b) in [
            for c in s.chars() {
            for i in 0..=s.len() + 1 {
            for t in TEXTS {
            law(
            law("Char", format!("char {} tt", u32::from(c)), q);
            law("ℕ", format!("count {q}"), format!("countᴿ {q}"));
            law("ℕ", format!("len {q}"), format!("lenᴿ {q}"));
            let (far, farther) = ("18446744073709551617", "18446744073709551618");
            let after = &rest[at + f.len()..];
            let name = format!("law-{}", names.len());
            let q = lit(c.encode_utf8(&mut [0; 4]));
            let q = lit(s);
            let whole = !after
            names.push(name);
            OPS.len(),
            renamed += &rest[..at + f.len()];
            renamed += if whole { "ᴿ" } else { "" };
            rest = after;
            src.push_str(&format!(
            }
            }
            }
            }
            })
            },
         from Prim.Native.Char use Char, char, code, nul, len_utf8, IsScalar\n\
         from Prim.Native.String use String, [], ◌∷◌, ◌++◌, len, count, compare, char_at, slice, find\n\
         infixl 65 ◌++ᴿ◌\n\n{out}"
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌-◌, Ordering, compare as compare_ℕ\n\
        "len_utf8", "len", "count", "compare", "char_at", "slice", "find", "width₃", "width₂",
        "renamed the operations, dropped the lemmas:\n{out}"
        "width", "then", "past", "fits", "same", "begins",
        );
        );
        );
        + &definitions(antt_native::string::MODULE, "-- (native) Rust's `push_str`");
        .replace("(compare (code c)", "(\0 (code c)");
        .replace("compare_ℕ", "\0")
        // (whole words: `len` begins `len_utf8`)
        // every character that has a payload. Sampled: a constructor folds only where it does. (Where it does not hold:
        // fixtures/native/accept/ACharIsANumberWithAProof.antt.)
        // the clause that proof fields put on trust: the module's `IsScalar` holds at the number of
        // the upper end of the range, from both sides (its other ends are in that fixture)
        ];
        assert!(
        assert!(checked.stopped.is_none(), "{:?}\n{src}", checked.stopped);
        assert_eq!(
        eprintln!("{} law instances checked", names.len());
        for c in ends.into_iter().chain(spread).filter_map(char::from_u32) {
        for n in &names {
        for s in TEXTS {
        if bare.starts_with("data ") || name.ends_with("_def") {
        law("Type 0", "IsScalar 1114111".to_string(), "Unit".to_string());
        law("Type 0", "IsScalar 1114112".to_string(), "⊥".to_string());
        let (mut src, mut names) = (reference_module(), Vec::new());
        let bare = ["abbrev ", "pub "]
        let checked = check_file_with(
        let ends = [
        let failures: Vec<String> = (checked.decls.iter())
        let lines = block
        let lines: Vec<&str> = lines.collect();
        let lit = antt_text::quoted::write;
        let mut law = |ty: &str, native: String, reference: String| {
        let mut renamed = String::new();
        let mut rest = &*out;
        let name = bare.split(' ').next().expect("a signature");
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let Some(first) = lines.first() else { continue };
        let spread = (0..0x11_0000).step_by(4099);
        out += &format!("abbrev {bare}\n{}\n\n", lines[1..].join("\n"));
        out = renamed + rest;
        out.contains("abbrev lenᴿ : String → ℕ")
        while let Some(at) = rest.find(f) {
        }
        }
        }
        }
        }
        };
    "",
    "\u{7f}\u{80}\u{7ff}\u{800}",
    "\u{d7ff}\u{e000}\u{10ffff}",
    "\u{ffff}\u{10000}",
    "a",
    "a\0b",
    "aaab",
    "aab",
    "ab",
    "aλb",
    "ba",
    "len_utf8", "◌++◌", "len", "count", "compare", "char_at", "slice", "find",
    "λ",
    "→𝕀",
    "𝕀→",
    )
    );
    // (`compare_ℕ` is `nat`'s, and stays; in `char`'s module it is written `compare`)
    ] {
    antt_terms::with_large_stack(|stack| {
    assert!(
    for block in body.split("\n\n") {
    for f in [
    format!(
    let body = &module[module.find(from).expect("the module has this line")..];
    let mut out = definitions(antt_native::char::MODULE, "abbrev width₃")
    let mut out = String::new();
    out
    out = out
    out = out.replace("◌++◌", "◌++ᴿ◌").replace(" ++ ", " ++ᴿ ");
    out = out.replace('\0', "compare_ℕ");
    }
    }
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt_terms::native::ScalarLiterals::reduce`): at literals, what the extension computes IS what the module's checked
//! `nat`: the modules' own definitions are admitted a second time under reference names (`lenᴿ`, …), which nothing binds,
//! and its comments, marks, lemmas and data declarations dropped, so it cannot drift.
//! body computes. The kernel cannot check it. This test samples it, through the kernel, as `native_ops_law.rs` does for
//! native answer and the reference's equal. The reference text is the modules' source with the operations' names changed
//! so they compute by their clauses over the same `Char` and `String`. For a spread of texts conversion must find the
//! The LAW of the `char` and `string` extensions' native operations (see
/// declaration or lemma (the one that stands in a module itself ends in `-def`).
/// ends of the ranges.
/// Texts of one to four bytes a character, the empty one, two in which a beginning repeats, what needs an escape, and the
/// The definitions of `module` from its first operation on, as abbreviations: no comment, mark, `use` line, fixity, data
/// The operations, by their names in the two modules.
];
];
const OPS: [&str; 8] = [
const TEXTS: [&str; 14] = [
fn definitions(module: &str, from: &str) -> String {
fn native_operations_agree_with_their_checked_bodies_at_literals() {
fn reference_module() -> String {
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
}
}
