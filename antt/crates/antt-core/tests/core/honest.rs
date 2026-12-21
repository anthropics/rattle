// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts and files that a check could have left.

use super::*;
use antt_text::session::{print_items, with_what_they_mention};

const TWO: &str =
    "data \"l.A.Two\" : Type 0 where\n  \"l.A.a\" : \"l.A.Two\"\n  \"l.A.b\" : \"l.A.Two\"\n";

/// Whoever reads those texts trusts the printer, as for `--show`, and not the parser.
#[test]
fn the_built_in_texts_are_the_print_of_what_the_kernel_holds() {
    let printed = antt_terms::with_large_stack(|stack| {
        let g = session(Written::OverTheBuiltIn, stack);
        let all = g
            .item_refs()
            .filter(|it| !matches!(*it, ItemRef::Def(d) if g.is_prelude(d)));
        let all = with_what_they_mention(&g, &Vec::from_iter(all), &|_| true, &|_| None);
        print_items(&g, &all, stack).expect("it is printed")
    });
    let natives = antt_native::ALL.iter().filter(|it| it.scalar().is_some());
    let texts = [built_in::PRIM]
        .into_iter()
        .chain(natives.flat_map(|it| built_in::texts_of(*it)));
    let lines = texts
        .flat_map(str::lines)
        .filter(|it| !it.starts_with("--"));
    assert!((lines.flat_map(str::split_whitespace)).eq(printed.split_whitespace()));
}

/// The arguments are equal after many steps, and the calls are dear to compute: the run that gives that comparison up is not the last.
#[test]
fn a_long_comparison_that_holds_is_made_in_the_second_run() {
    let nat = "\"Prim.Native.Nat.ℕ\"";
    let text = format!(
        "data U : Type 0 where\n  z : U\n  s : U → U\n\n\
         un : {nat} → U\nun = λ n. elim {nat} {{0}} (λ _. U) z (λ _ h. s h) n\n\n\
         un2 : {nat} → U\nun2 = λ n. elim {nat} {{0}} (λ _. U) z (λ _ h. s (s h)) n\n\n\
         double : U → U\ndouble = λ n. elim U {{0}} (λ _. U) z (λ _ h. s (s h)) n\n\n\
         exp : U → U\nexp = λ n. elim U {{0}} (λ _. U) (s z) (λ _ h. double h) n\n\n\
         t : (P : U → Type 0) → P (exp (un2 (\\nat 10000))) → P (exp (un (\\nat 20000)))\nt = λ P k. k\n"
    );
    let dir = Scratch::new("second-run");
    let args = ["--allow-native-ext", "nat", "--memory-limit", "64MiB"];
    ends(
        &[&args[..], &[&dir.put("t.core.antt", text)]].concat(),
        0,
        &["passed"],
    );
}

/// The built-in texts are the elaborator's work, so under other names they serve as a library that it made.
#[test]
fn a_library_is_checked_again_and_a_theorem_is_shown() {
    let dir = Scratch::new("lib");
    let renamed = |text: &str| text.replace("\"Prim.", "\"Q.");
    let prim = renamed(built_in::PRIM);
    let nat = renamed(&String::from_iter(built_in::texts_of(antt_native::ALL[0])));
    let files = dir.checked("c", &[["Q", &prim, ""], ["Q.Native.Nat", &nat, ""]]);
    let text = dir.put("t.core.antt", prim + "\n" + &nat);
    let (axioms, shown) = ("Q.Axiom.lem,Q.Axiom.ac", "Q.Native.Nat.add.suc");
    let words = [
        "\"Q.Native.Nat.add.suc\" : (",
        "data \"Q.Native.Nat.ℕ\"",
        "axioms: none",
    ];
    for (jobs, input) in [("1", &files), ("3", &files), ("1", &text), ("3", &text)] {
        let args = ["-j", jobs, "--allow-axioms", axioms, "--show", shown, input];
        ends(&args, 0, &words);
        ends(&[&["--kernel", "new"], &args[..]].concat(), 0, &words);
        ends(&[input], 1, &["\"Q.Axiom.ac\", \"Q.Axiom.lem\""]);
    }
    ends(&["--step-limit", "50", &files], 3, &["--step-limit"]);
    assert!(
        !core(&["--step-limit", "50", &files])
            .1
            .contains("built in:")
    );
    let args = ["--allow-axioms", axioms, "--show", "Q.no", &files];
    ends(&args, 1, &["no definition named"]);
}

#[test]
fn native_code_answers_only_where_it_is_enabled() {
    let dir = Scratch::new("native");
    let text = r#"data "l.A.Is" : "Prim.Native.Nat.ℕ" → Type 0 where
  "l.A.it" : "l.A.Is" (\nat 1000000000000)

"l.A.big" : "l.A.Is" ("Prim.Native.Nat.◌*◌" (\nat 1000000) (\nat 1000000))
"l.A.big" = "l.A.it"
"#;
    let words = [
        "native code: 2\n",
        "native code: 2;",
        "enabled: nat;",
        "-- built in",
        "\\nat 1000000000000",
    ];
    let files = dir.checked("c", &[["l.A", text, ""]]);
    for input in [&files, &dir.put("t.core.antt", text)] {
        let args = ["--allow-native-ext", "nat", "--show", "l.A.big", input];
        ends(&args, 0, &words);
        ends(&[input], 1, &["--allow-native-ext"]);
        ends(&["--allow-native-ext", "none", input], 2, &["none"]);
    }
    let wrong = dir.checked("w", &[["l.A", &text.replace("*", "+"), ""]]);
    ends(&["--allow-native-ext", "nat", &wrong], 1, &["l.A.big"]);
}

#[test]
fn an_axiom_is_printed_and_must_be_allowed() {
    let dir = Scratch::new("axiom");
    let own = format!(
        "{TWO}\naxiom \"l.A.any\" : \"l.A.Two\"\n\n\"l.A.t\" : \"l.A.Two\"\n\"l.A.t\" = \"l.A.any\"\n"
    );
    let into = dir.checked("own", &[["l.A", &own, ""]]);
    let printed = "axiom \"l.A.any\" : \"l.A.Two\"";
    ends(&[&into], 1, &[printed, "does not name them: \"l.A.any\""]);
    let args = ["--allow-axioms", "l.A.any", "--show", "l.A.t", &into];
    ends(&args, 0, &[printed, "axioms: \"l.A.any\""]);
    // (a built-in axiom counts only where something rests on it)
    let plain = dir.checked("plain", &[["l.A", TWO, ""]]);
    assert!(!core(&[&plain]).1.contains("no proof"));
    ends(
        &["--show", "Prim.Axiom.lem", &plain],
        1,
        &["Prim.Axiom.lem"],
    );
}

#[test]
fn a_built_in_axiom_counts_at_any_depth() {
    let dir = Scratch::new("lem");
    for (name, of, at) in [("lem", "Lem", "0"), ("resize", "PropResizing", "0, 0")] {
        let text = format!(
            "\"A.t\" : \"Prim.Axiom.{of}\" {{{at}}}\n\"A.t\" = \"Prim.Axiom.{name}\" {{{at}}}\n"
        );
        let into = dir.checked(name, &[["A", &text, ""]]);
        ends(&[&into], 1, &["does not name them: \"Prim.Axiom.lem\"\n"]);
        ends(&["--allow-axioms", "Prim.Axiom.lem", &into], 0, &[]);
    }
}

#[test]
fn each_limit_ends_with_3() {
    let dir = Scratch::new("limits");
    let deep = format!("u : Type 1\nu = {}Type 0\n", "(".repeat(4_000_000));
    ends(&[&dir.put("deep.core.antt", deep)], 3, &[]);
    let wide = (0..20_000).map(|k| format!("a{k} : (x : Type 0) → x → x"));
    let wide = format!("u : Type 1\nu = {{{}}}\n", Vec::from_iter(wide).join("; "));
    let wide = dir.put("wide.core.antt", wide);
    ends(&[&wide], 0, &[]);
    ends(&["--memory-limit", "1MiB", &wide], 3, &[]);
    ends(&["--arena-nodes", "65536", &wide], 3, &["--arena-nodes"]);
    ends(
        &["--process-memory", "1MiB", &wide],
        3,
        &["--process-memory"],
    );
}

#[test]
fn a_stop_for_memory_names_what_was_being_checked() {
    let (nat, add) = ("\"Prim.Native.Nat.ℕ\"", "\"Prim.Native.Nat.◌+◌\"");
    let deep =
        format!("elim {nat} {{0}} (λ _. {nat}) (\\nat 0) (λ n r. {add} r n) (\\nat 90000000)");
    let text = format!("q : (P : {nat} → Type 0) → P ({deep}) → P (\\nat 0)\nq = λ P y. y\n");
    let dir = Scratch::new("busy");
    let text = dir.put("t.core.antt", text);
    for kernel in ["proved", "new"] {
        let limits = ["--step-limit", "900000000", "--process-memory", "256MiB"];
        let args = ["--allow-native-ext", "nat", "--kernel", kernel, &text];
        ends(
            &[&limits[..], &args].concat(),
            3,
            &["It was checking `q` (for "],
        );
    }
}

#[test]
fn the_stack_is_as_large_as_was_asked() {
    let (nat, add) = ("\"Prim.Native.Nat.ℕ\"", "\"Prim.Native.Nat.◌+◌\"");
    let deep = format!("elim {nat} {{0}} (λ _. {nat}) (\\nat 0) (λ n r. {add} r n) (\\nat 200000)");
    let text =
        format!("q : (P : {nat} → Type 0) → P ({deep}) → P (\\nat 19999900000)\nq = λ P y. y\n");
    let dir = Scratch::new("stack");
    let text = dir.put("t.core.antt", text);
    for (size, status) in [("64MiB", 3), ("2GiB", 0)] {
        let args = ["--allow-native-ext", "nat", "--stack-size", size, &text];
        ends(&args, status, &[]);
    }
}

#[test]
fn inputs_follow_those_that_they_use() {
    let dir = Scratch::new("order");
    let above = "\"l.B.t\" : \"l.A.Two\"\n\"l.B.t\" = \"l.A.a\"\n";
    // (a module that sorts first, and names what it uses in no line of its head)
    let first = "\"a.t\" : \"l.A.Two\"\n\"a.t\" = \"l.B.t\"\n";
    let import = "--@ import l.A - -\n";
    let into = dir.checked(
        "all",
        &[["l.A", TWO, ""], ["l.B", above, import], ["a", first, ""]],
    );
    ends(&[&into], 0, &["3 modules checked"]);
    let file = |m: &str| std::fs::read(format!("{into}/{m}.oantt")).expect("it is there");
    let low = dir.put("low.a", archive(&[("l.A.oantt/", &file("l.A"))]));
    dir.put("high/l.B.oantt", file("l.B"));
    let text = dir.put("t.core.antt", "u : \"l.A.Two\"\nu = \"l.B.t\"\n");
    let high = dir.at("high");
    ends(&[&low, &high, &text], 0, &["1 module checked"]);
    ends(
        &[&high, &low],
        1,
        &["give the input that declares it first"],
    );
    ends(
        &[&text, &low, &high],
        1,
        &["give the input that declares it first"],
    );
}

/// The two kernels count steps apart, so a limit between their counts shows which one ran.
#[test]
fn the_kernel_that_was_asked_for_checks() {
