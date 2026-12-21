// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Files that no check wrote.

use super::*;
use antt_text::binary::encode;

const TRUE: &str = "\"M.t\" : Type 1\n\"M.t\" = Type 0\n";
const FALSE: &str = "data \"N.E\" : Type 0 where\n\n\"N.f\" : \"N.E\"\n\"N.f\" = record {}\n";

/// Under each choice of kernel.
#[track_caller]
fn ends(args: &[&str], status: i32, words: &[&str]) {
    for kernel in ["proved", "new", "both"] {
        super::ends(&[&["--kernel", kernel], args].concat(), status, words);
    }
}

fn forged(module: &str, text: &str, lines: &str) -> Vec<u8> {
    written(&[[module, text, lines]], Written::Alone).remove(0)
}

#[test]
fn a_false_item_is_refused_in_every_form() {
    let dir = Scratch::new("false");
    let (good, bad) = (forged("M", TRUE, ""), forged("N", FALSE, ""));
    dir.put("good/M.oantt", &good);
    ends(
        &[&dir.at("good")],
        0,
        &["1 module checked", "checked: 1 item\n"],
    );
    ends(&[&dir.put("f.core.antt", FALSE)], 1, &["\"N.f\": "]);
    for place in ["N.oantt", "long/N.oantt", "x.oantt"] {
        let folder = place.replace('/', "-");
        dir.put(&format!("{folder}/M.oantt"), &good);
        dir.put(&format!("{folder}/{place}"), &bad);
        ends(&[&dir.at(&folder)], 1, &["\"N.f\": "]);
    }
    let stated = written(&[["N", FALSE, ""]], Written::WithNoBodies);
    dir.put("stated/N.oantt", &stated[0]);
    let args = ["--allow-axioms", "N.f", &dir.at("stated")];
    ends(&args, 1, &["was left out"]);
    // (names that an archive gives to what is not read)
    for name in ["N.oantt/", "// N.oantt", "//", "rests/N", "sum/all.oantt/"] {
        let last = archive(&[("M.oantt/", &good), (name, &bad)]);
        let first = archive(&[(name, &bad), ("M.oantt/", &good)]);
        ends(&[&dir.put("last.a", last)], 1, &["\"N.f\": "]);
        ends(&[&dir.put("first.a", first)], 1, &["\"N.f\": "]);
    }
    for text in [
        "u : Type 0\nu = Type 0\n",
        "data D : Type 0 where\n  c : (D → D) → D\n",
        "data E : Type 0 where\n\nf : E\nf = f\n",
        "data E : Type 0 where\n\nf : E\n",
    ] {
        ends(&[&dir.put("t.core.antt", text)], 1, &[]);
    }
}

/// On several threads such a body is checked last.
#[test]
fn a_false_body_under_a_seal_is_refused() {
    let dir = Scratch::new("sealed");
    let text = "data \"N.E\" : Type 0 where\n\nsymbol \"N.@{f}\" ≤ ⊤\n\n\"N.f.@unfolding\" : \"N.E\"\n\"N.f.@unfolding\" = record {}\n\n\
        sealed \"N.f\" : Sub \"N.E\" [Υ \"N.@{f}\" ↦ \"N.f.@unfolding\"]\n";
    dir.put("c/N.oantt", forged("N", text, ""));
    ends(&[&dir.at("c")], 1, &["N.f.@unfolding"]);
}

#[test]
fn a_body_that_meets_a_limit_is_named_and_the_rest_is_checked() {
    let dir = Scratch::new("left");
    let sealed = |f: &str, ty: &str, body: &str| {
        format!(
            "symbol \"N.@{{{f}}}\" ≤ ⊤\n\n\"N.{f}.@unfolding\" : {ty}\n\"N.{f}.@unfolding\" = {body}\n\n\
             sealed \"N.{f}\" : Sub ({ty}) [Υ \"N.@{{{f}}}\" ↦ \"N.{f}.@unfolding\"]\n\n"
        )
    };
    let long = |x: &str| format!("let y : {{}} = {x} in ").repeat(50_000) + x;
    let text = sealed("f", "{} → {}", &format!("λ x. {}", long("x")))
        + &sealed("g", "{} → {}", "λ x. \"N.f\" x")
        + &sealed("h", "{} → {} → {}", &format!("λ x z. {}", long("z")));
    dir.put("c/N.oantt", forged("N", &text, ""));
    ends(&[&dir.at("c")], 0, &["passed"]);
    for jobs in ["1", "4"] {
        let args = [
            "-j",
            jobs,
            "--kernel",
            "new",
            "--step-limit",
            "5000",
            &dir.at("c"),
        ];
        super::ends(
            &args,
            3,
            &[
                "`N.f.@unfolding`",
                "`N.h.@unfolding`",
                "2 checks met a limit",
            ],
        );
    }
}

#[test]
fn a_damaged_file_is_not_passed_over() {
    let dir = Scratch::new("damaged");
    let good = forged("M", TRUE, "");
    let beside = |tag: &str, bytes: &[u8], words: &str| {
        dir.put(&format!("{tag}/M.oantt"), &good);
        dir.put(&format!("{tag}/N.oantt"), bytes);
        ends(&[&dir.at(tag)], 1, &["N.oantt", words]);
        let both = archive(&[("M.oantt/", &good), ("N.oantt/", bytes)]);
        ends(&[&dir.put("both.a", both)], 1, &["N.oantt", words]);
    };
    let other = forged("N", &TRUE.replace('M', "N"), "");
    for at in [0, 20, other.len() / 2, other.len() - 1] {
        let mut bytes = other.clone();
        bytes[at] ^= 1;
        beside("bit", &bytes, "");
    }
    beside("cut", &other[..other.len() - 1], "is damaged");
    let changed = |from: &str, to: &str| {
        let at = place(from, &other).expect("it is there");
        [&other[..at], to.as_bytes(), &other[at + from.len()..]].concat()
    };
    beside("name", &changed("N.t", "N.u"), "is damaged");
    let count = resealed(&changed("items 1", "items 2"));
    beside("count", &count, "announces 2 items");
    let count = resealed(&changed("items 1", "items 100000000000000"));
    beside("count", &count, "announces 100000000000000 items");
    let twin = forged("M", &TRUE.replace(".t", ".u"), "");
    beside("twice", &twin, "a second file of the module M");
    beside("empty", b"", "has no checked file");
    beside("mark", b"--@ antt-source-only 1\n", "has no checked file");
    beside(
        "format",
        b"--@ antt-checked 1\n",
        "is not a checked file of format",
    );
    for (lines, words) in [
        ("--@ nonsense 1\n", "is damaged"),
        ("--@ module O\n", "is damaged"),
        ("--@ holes [1]\n", "has holes"),
        ("--@ refused []\n", "were not admitted"),
        ("--@ skipped []\n", "were not admitted"),
        ("--@ import O - -\n", "the module O has no whole file"),
        ("--@ saw O - -\n", "the module O has no whole file"),
        ("--@ part 0\n", "the module N has no whole file"),
    ] {
        beside("line", &forged("N", &TRUE.replace('M', "N"), lines), words);
    }
    beside("owner", &forged("N", &TRUE.replace('M', "O"), ""), "");
    let whole = archive(&[("M.oantt/", &good)]);
    let cut = dir.put("cut.a", &whole[..whole.len() - 9]);
    ends(&[&cut], 1, &["is cut short"]);
    let thin = dir.put("thin.a", [b"!<thin>\n", &whole[8..]].concat());
    ends(&[&thin], 1, &["is not a GNU archive"]);
    let named_inside = dir.put("bsd.a", archive(&[("#1/20", &good)]));
    ends(&[&named_inside], 1, &["is not a GNU archive"]);
    let packed = dir.put("z.a", [&whole[..66], b"Z", &whole[67..]].concat());
    ends(&[&packed], 1, &["is not a GNU archive"]);
}

/// A session hands its own definitions for the Kan rules over on trust. No text can name one, so a file is changed to.
#[test]
fn what_only_a_session_takes_is_refused() {
    let dir = Scratch::new("trust");
    let names = "\"M.t\" : (A : Type 0) → (B : (i : 𝕀) → Type 0) → (e : Equiv {0} A (B 0)) → (r s : 𝕀) → \
        (u : V r A (B r) e) → Sub (V s A (B s) e) [r = s ↦ u]\n\"M.t\" = \"L.stands_in\" {0}\n";
    let below = "axiom \"L.stands_in\" {α} : Type α\n";
    let mut file = written(&[["L", below, ""], ["M", names, ""]], Written::Alone).remove(1);
    let at = place("L.stands_in", &file).expect("it is there");
    file[at..at + 11].copy_from_slice(b"coe:V/along");
    dir.put("M.oantt", resealed(&file));
    ends(&[&dir.at("")], 1, &["as they are written"]);
}

#[test]
fn no_input_declares_a_name_under_prim() {
    let dir = Scratch::new("prim");
    for text in [
        "axiom \"Prim.Axiom.more\" : (A : Type 0) → A\n",
        "axiom Prim : (A : Type 0) → A\n",
