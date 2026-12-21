// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Native literals in core text.

use super::*;

const ALL: [&str; 2] = ["--allow-native-ext", "nat,list,char,string"];

fn of(sort: &str, term: &str) -> String {
    format!("t : \"Prim.Id\" {{0}} \"Prim.Native.{sort}\" ({term}) ({term})\nt = \"Prim.refl\"\n")
}

/// The main kernel has no room for so long a text in one term.
#[test]
fn a_body_that_fills_a_table_is_named_and_the_rest_is_checked() {
    let (text, long) = ("\"Prim.Native.String.String\"", "a".repeat(40 << 20));
    let module = format!(
        "symbol \"N.@{{f}}\" ≤ ⊤\n\n\"N.f.@unfolding\" : {text}\n\"N.f.@unfolding\" = \\string \"{long}\"\n\n\
         sealed \"N.f\" : Sub {text} [Υ \"N.@{{f}}\" ↦ \"N.f.@unfolding\"]\n"
    );
    let dir = Scratch::new("rows");
    let into = dir.checked("c", &[["N", &module, ""]]);
    let words = ["not checked: in the check of `N.f.@unfolding`", "is full"];
    ends(&[ALL[0], ALL[1], "--kernel", "new", &into], 3, &words);
}

#[test]
fn a_literal_is_read_as_it_is_printed() {
    let dir = Scratch::new("read");
    for (sort, term) in [
        ("Nat.ℕ", r"\nat 0"),
        ("Nat.ℕ", r"\nat 340282366920938463463374607431768211456"),
        ("Char.Char", r#"\char "\"""#),
        ("Char.Char", r#"\char "\0""#),
        ("String.String", r#"\string """#),
        ("String.String", r#"\string "a\" -- {- \\""#),
        ("String.String", r#"\string "\n\u{202e}λ) \\nat 1""#),
    ] {
        let text = of(sort, term);
        let stated = text.lines().next().expect("a line");
        let args = [
            ALL[0],
            ALL[1],
            "--show",
            "t",
            &dir.put("t.core.antt", &text),
        ];
        ends(&args, 0, &[&format!("\n{stated}\n")]);
    }
    // (where a face cannot hold, a literal may be applied or projected from)
    for term in [r"\nat 5 (\nat 6)", r"\nat 5 @ 0", r"(\nat 5).x"] {
        let stated = format!("t : Sub {{}} [⊥ ↦ {term}]");
        let text = dir.put("t.core.antt", format!("{stated}\nt = in_s (record {{}})\n"));
        let args = [ALL[0], ALL[1], "--show", "t", &text];
        ends(&args, 0, &[&format!("\n{stated}\n")]);
    }
}

#[test]
fn what_is_no_literal_is_refused() {
    let dir = Scratch::new("refused");
    for (sort, term, words) in [
        ("Nat.ℕ", r"\nat 007", r"write this literal `\nat 7`"),
        ("Nat.ℕ", r"\nat 5x", "is no literal"),
        ("Nat.ℕ", r#"\nat "5""#, "is no literal"),
        ("Nat.ℕ", r"\nat  5", "a backslash begins"),
        ("Nat.ℕ", "\\nat\n  5", "a backslash begins"),
        ("Nat.ℕ", r"\nat -5", "a backslash begins"),
        ("Nat.ℕ", r"\ 5", "a backslash begins"),
        ("Nat.ℕ", r"\list 5", "no literals of `list`"),
        ("Nat.ℕ", r"\Nat 5", "no literals of `Nat`"),
        ("Nat.ℕ", r#""Prim.Native.Nat.suc" \nat 5"#, "in parentheses"),
        ("Nat.ℕ", r#"\string "5""#, "t: "),
