







                "\0",
                "\u{10000}",
                "\u{7ff}",
                "\u{7f}",
                "\u{800}",
                "\u{80}",
                "\u{ffff}",
                "{t} : \"Prim.Id\" {{0}} {answer} (\"{op}\" {call}) ({body} {call})\n{t} = \"Prim.refl\"\n"
            "--show",
            "char",
            "nat" => format!("(\\nat {it})"),
            "String.String",
            "t",
            &[
            &dir.put("t.core.antt", &text),
            );
            ],
            _ => format!("(\\{ext} {})", antt_text::quoted::write(it)),
            ALL[0],
            ALL[1],
            calls = Vec::from_iter(calls.iter().flat_map(longer));
            let longer = |call| samples.iter().map(move |it| format!("{call} {it}"));
            let samples = samples(sort);
            let t = format!("t{}", text.len());
            r#"\string "\x41""#,
            r#"literal `\string "A"`"#,
            text += &format!(
         sealed \"N.f\" : Sub {text} [Υ \"N.@{{f}}\" ↦ \"N.f.@unfolding\"]\n"
        "symbol \"N.@{{f}}\" ≤ ⊤\n\n\"N.f.@unfolding\" : {text}\n\"N.f.@unfolding\" = \\string \"{long}\"\n\n\
        (
        ("Char.Char", r#"\char "\"""#),
        ("Char.Char", r#"\char "\0""#),
        ("Char.Char", r#"\char "\u{d800}""#, "is no literal"),
        ("Char.Char", r#"\char "ab""#, "is no literal"),
        ("Nat.ℕ", "\\nat\n  5", "a backslash begins"),
        ("Nat.ℕ", r"\ 5", "a backslash begins"),
        ("Nat.ℕ", r"\list 5", "no literals of `list`"),
        ("Nat.ℕ", r"\nat  5", "a backslash begins"),
        ("Nat.ℕ", r"\nat -5", "a backslash begins"),
        ("Nat.ℕ", r"\nat 0"),
        ("Nat.ℕ", r"\nat 007", r"write this literal `\nat 7`"),
        ("Nat.ℕ", r"\nat 340282366920938463463374607431768211456"),
        ("Nat.ℕ", r"\Nat 5", "no literals of `Nat`"),
        ("Nat.ℕ", r"\nat 5x", "is no literal"),
        ("Nat.ℕ", r#""Prim.Native.Nat.suc" \nat 5"#, "in parentheses"),
        ("Nat.ℕ", r#"\nat "5""#, "is no literal"),
        ("Nat.ℕ", r#"\string "5""#, "t: "),
        ("String.String", "\\string \"\u{202e}\"", "U+202E"),
        ("String.String", "\\string \"a\n  ", "a backslash begins"),
        ("String.String", r#"\string """#),
        ("String.String", r#"\string "\n\u{202e}λ) \\nat 1""#),
        ("String.String", r#"\string "a\" -- {- \\""#),
        ),
        ),
        ];
        _ => written(
        ends(&[ALL[0], ALL[1], &text], 1, &[words]);
        ends(&[ALL[0], ALL[1], &text], status.into(), &[]);
        ends(&args, 0, &[&format!("\n{stated}\n")]);
        ends(&args, 0, &[&format!("\n{stated}\n")]);
        for call in calls {
        for sort in sorts {
        let (answer, mut calls) = (sorts.pop().expect("a type"), vec![String::new()]);
        let args = [
        let args = [ALL[0], ALL[1], "--show", "t", &text];
        let body = format!("\"{op}.@unfolding\"");
        let mut sorts = Vec::from_iter(ty.split_whitespace().filter(|it| it.starts_with('"')));
        let stated = format!("t : Sub {{}} [⊥ ↦ {term}]");
        let stated = text.lines().next().expect("a line");
        let status = char::from_u32(n).is_none();
        let term = format!("\"Prim.Native.Char.char\" (\\nat {n}) record {{}}");
        let text = dir.put("t.core.antt", format!("{stated}\nt = in_s (record {{}})\n"));
        let text = dir.put("t.core.antt", of("Char.Char", &term));
        let text = dir.put("t.core.antt", of(sort, term));
        let text = of(sort, term);
        let ty = all.split(&format!("\n{body} ")).nth(1).expect("stated");
        Some("String\"") => written("string", &["", "a", "ab", "b", "λa", "a→", "𝔅λ", "aab"]),
        Some("ℕ\"") => written("nat", &["0", "1", "2", "3", "4", "6", "7", "12"]),
        Vec::from_iter(all.iter().map(|it| match ext {
        }
        }
        }))
    );
    // (the numbers that are characters)
    // (where a face cannot hold, a literal may be applied or projected from)
    ] {
    ] {
    ends(&[&text], 1, &["--allow-native-ext"]);
    ends(&[ALL[0], ALL[1], "--kernel", "new", &into], 3, &words);
    ends(&args, 0, &["checked: 1695 items"]);
    for (sort, term) in [
    for (sort, term, words) in [
    for n in [0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10_ffff, 0x11_0000] {
    for op in scalars.flat_map(|it| it.ops()) {
    for term in [r"\nat 5 (\nat 6)", r"\nat 5 @ 0", r"(\nat 5).x"] {
    format!("t : \"Prim.Id\" {{0}} \"Prim.Native.{sort}\" ({term}) ({term})\nt = \"Prim.refl\"\n")
    let (all, mut text) = (built_in::MODULES.map(|it| it.1).concat(), String::new());
    let (text, long) = ("\"Prim.Native.String.String\"", "a".repeat(40 << 20));
    let args = ["--kernel", "both", ALL[0], ALL[1], &text];
    let dir = Scratch::new("agree");
    let dir = Scratch::new("read");
    let dir = Scratch::new("refused");
    let dir = Scratch::new("rows");
    let into = dir.checked("c", &[["N", &module, ""]]);
    let module = format!(
    let samples = |sort: &str| match sort.rsplit('.').next() {
    let scalars = antt_native::ALL.iter().filter_map(|it| it.scalar());
    let text = dir.put("t.core.antt", "t : Type 0\nt = \\nat 5\n");
    let text = dir.put("t.core.antt", text);
    let words = ["not checked: in the check of `N.f.@unfolding`", "is full"];
    let written = |ext: &str, all: &[&str]| {
    }
    }
    }
    }
    }
    };
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Native literals in core text.
/// The main kernel has no room for so long a text in one term.
/// What the extensions are trusted for, at samples: each operation's answer is what its built-in definition computes.
const ALL: [&str; 2] = ["--allow-native-ext", "nat,list,char,string"];
fn a_body_that_fills_a_table_is_named_and_the_rest_is_checked() {
fn a_literal_is_read_as_it_is_printed() {
fn native_code_agrees_with_the_built_in_definitions() {
fn of(sort: &str, term: &str) -> String {
fn what_is_no_literal_is_refused() {
use super::*;
}
}
}
}
}
