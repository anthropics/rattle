























                &[&args[..], &["--allow-native-ext", "nat", &text]].concat(),
                &[],
                status,
             all : ({nat} → {nat} → L → L) → L → LL\nall = λ f t. elim {nat} {{0}} (λ _. LL) e (λ k r. {each}) (\\nat 128)\n\n\
             data LL : Type 0 where\n  e : LL\n  c : LL → L → LL\n\n\
             g : N → N\ng = λ a. {callee} (dear a)\n\n\
             head : L → {nat}\nhead = λ l. elim L {{0}} (λ _. {nat}) (\\nat 0) (λ x _ _. x) l\n\n\
             p : {nat} → {nat} → L → L\np = λ x n t. elim {nat} {{0}} (λ _. L) t (λ _ r. cons x r) n\n\n\
             q : (f g : {nat} → {nat}) → (P : {ty} → Type 0) → P {a} → P {b}\nq = λ f g P y. y\n"
             q : (P : N → Type 0) → P (g {zero}) → P {other}\n\
             q : {nat} → {nat} → L → L\nq = λ x n t. elim {nat} {{0}} (λ _. L → L) (λ u. u) (λ _ r u. cons x (r u)) n t\n\n\
             q = let w : [Υ p] → (P : N → Type 0) → P {} → P {zero} = λ [Υ p]. λ P y. y in λ P y. y\n",
             sealed f : Sub (N → N) [Υ p ↦ λ a. {}]\n\nh : N → N\nh = λ a. {}\n\n\
             t : (P : LL → Type 0) → P (all p (p (\\nat 0) (\\nat 50000) nil)) → P (all q (q (\\nat 0) (\\nat {tail}) nil))\n\
             t = λ P y. y\n"
            "\"A.t\" : \"Prim.Axiom.{of}\" {{{at}}}\n\"A.t\" = \"Prim.Axiom.{name}\" {{{at}}}\n"
            "data L : Type 0 where\n  nil : L\n  cons : ({nat} → {nat}) → L → L\n\n\
            "data L : Type 0 where\n  nil : L\n  cons : {nat} → L → L\n\n\
            "N : Type 0\nN = {nat}\n\ndear : N → N\ndear = λ a. {}\n\nsymbol p\n\n\
            "{to}N → Type 0 where\n  b : D {zs}z\n  c : (i : 𝕀) → D {zs}z [i = 0 ↦ hcom 0 1 (D {zs}{last}) [] b]"
            &["It was checking `q` (for "],
            &[&limits[..], &args].concat(),
            );
            .1
            .contains("built in:")
            .filter(|it| !matches!(*it, ItemRef::Def(d) if g.is_prelude(d)));
            .item_refs()
            3,
            ends(
            ends(&["--kernel", kernel, &text], status, &[]);
            ends(&["--kernel", kernel, &text], status, &[]);
            ends(&args, status, &[]);
            ends(&args, status, &[]);
            let args = ["--kernel", kernel, "--allow-native-ext", "nat", &text];
            let args = ["--kernel", kernel, "--step-limit", "3000000"];
            let args = [option, value, "--allow-native-ext", "nat", &text];
            read("(f a)", zero),
            read("a", &times("a", "r", 1 << 40)),
            read("a", zero),
            times(zero, &read(&format!("({callee} j)"), "r"), 64),
         data D : Type 0 where\n  d : (h : A → A) → G h → D\n\n\
         double : N → N\ndouble = λ n. elim N {{0}} (λ _. N) zero (λ k ih. suc (suc ih)) n\n\n\
         double : U → U\ndouble = λ n. elim U {{0}} (λ _. U) z (λ _ h. s (s h)) n\n\n\
         exp : U → U\nexp = λ n. elim U {{0}} (λ _. U) (s z) (λ _ h. double h) n\n\n\
         none : N → N\nnone = λ n. elim N {{0}} (λ _. N) zero (λ k ih. ih) n\n\n\
         q : (k : 𝕀) → (P : D → Type 0) → P (hcom 0 1 D [k = 0 ↦ j. d (λ x. f j x) (g j)] (d (λ x. f 0 x) (g 0))) \
         q = λ (k : 𝕀). λ P y. y\n"
         t : (P : U → Type 0) → P (exp (un2 (\\nat 10000))) → P (exp (un (\\nat 20000)))\nt = λ P k. k\n"
         t : Path N (none ({})) zero\nt = ⟨_⟩ zero\n",
         un : {nat} → U\nun = λ n. elim {nat} {{0}} (λ _. U) z (λ _ h. s h) n\n\n\
         un2 : {nat} → U\nun2 = λ n. elim {nat} {{0}} (λ _. U) z (λ _ h. s (s h)) n\n\n\
         → P (d ({end}) (hcom 0 1 (G ({end})) [k = 0 ↦ j. coe j 1 {line} (g j)] (coe 0 1 {line} (g 0))))\n\
        !core(&["--step-limit", "50", &files])
        "-- built in",
        "\"Q.Native.Nat.add.suc\" : (",
        "\\nat 1000000000000",
        "all",
        "axiom A : Type 0\n\naxiom G : (A → A) → Type 0\n\naxiom f : 𝕀 → A → A\n\naxiom g : (j : 𝕀) → G (λ x. f j x)\n\n\
        "axioms: none",
        "data \"Q.Native.Nat.ℕ\"",
        "data D : Type 0 where\n  r : {record} → D\n  w : {wide}D\n  c : (a : N) → {own}(i : 𝕀) → D [i = 0 ↦ w {args}]\n\n"
        "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n\
        "data U : Type 0 where\n  z : U\n  s : U → U\n\n\
        "enabled: nat;",
        "native code: 2;",
        "native code: 2\n",
        "{TWO}\naxiom \"l.A.any\" : \"l.A.Two\"\n\n\"l.A.t\" : \"l.A.Two\"\n\"l.A.t\" = \"l.A.any\"\n"
        &["--process-memory", "1MiB", &wide],
        &["--process-memory"],
        &["--show", "Prim.Axiom.lem", &plain],
        &["give the input that declares it first"],
        &["give the input that declares it first"],
        &["passed"],
        &["Prim.Axiom.lem"],
        &[&args[..], &[&dir.put("t.core.antt", text)]].concat(),
        &[&high, &low],
        &[&text, &low, &high],
        &[["l.A", TWO, ""], ["l.B", above, import], ["a", first, ""]],
        ("0 = 1 ∨ i = 0 ↦ [0 = 1 ↦ [] | i = 0 ↦ a]", 0),
        ("f", format!("(f (dear {zero}))"), 0),
        ("f", zero.into(), 1),
        ("h", format!("(h (dear {zero}))"), 0),
        ("h", zero.into(), 1),
        ("i = 0 ↦ a | ⊥ ↦ []", 1),
        ("i = 0 ∨ 0 = 1 ↦ [i = 0 ↦ a | 0 = 1 ↦ []]", 0),
        ("L", twos("(cons f nil)"), &ones, 0),
        ("L", twos("(cons g nil)"), &ones, 1),
        ("L", twos("nil"), &ones, 1),
        ("⊥ ↦ []", 1),
        (field(""), 1),
        (field("z z"), 1),
        (field("z"), 0),
        (format!("c r (cons (head ({list})) nil)"), 50_001, 0),
        (format!("c r ({list})"), 50_000, 0),
        (format!("c r ({list})"), 50_001, 1),
        (nat, twice(1_000_000), "(\\nat 2000000)", 0),
        (nat, twice(3000), "(\\nat 5999)", 1),
        (nat, twice(3000), "(\\nat 6001)", 1),
        (path("i"), 0),
        (path("z"), 1),
        (sort("(s z)"), 1),
        (sort("z"), 0),
        )
        );
        );
        );
        );
        );
        .chain(natives.flat_map(|it| built_in::texts_of(*it)));
        .filter(|it| !it.starts_with("--"));
        .flat_map(str::lines)
        .into_iter()
        0,
        1,
        1,
        1,
        3,
        double(17)
        ends(
        ends(&["--allow-axioms", "Prim.Axiom.lem", &into], 0, &[]);
        ends(&["--allow-native-ext", "none", input], 2, &["none"]);
        ends(&["--kernel", "new", &text], 0, &[]);
        ends(&[&["--kernel", "new"], &args[..]].concat(), 0, &words);
        ends(&[&into], 1, &["does not name them: \"Prim.Axiom.lem\"\n"]);
        ends(&[input], 1, &["--allow-native-ext"]);
        ends(&[input], 1, &["\"Q.Axiom.ac\", \"Q.Axiom.lem\""]);
        ends(&args, 0, &words);
        ends(&args, 0, &words);
        ends(&args, status, &[]);
        ends(&args, status, &[]);
        ends(args, 2, &[]);
        for [option, value] in [["--step-limit", "1500000"], ["--kernel", "new"]] {
        for kernel in ["proved", "new"] {
        for kernel in ["proved", "new"] {
        for kernel in ["proved", "new"] {
        for kernel in ["proved", "new"] {
        format!(
        format!("(elim {nat} {{0}} (λ _. N) {end} (λ j r. {step}) (\\nat {n}))")
        format!("(elim {nat} {{0}} (λ _. {ty}) {end} (λ _ r. {step}) (\\nat {n}))")
        format!("elim {nat} {{0}} (λ _. {nat}) (\\nat 0) (λ n r. {add} r n) (\\nat 90000000)");
        format!("q : (P : {nat} → Type 0) → P ({deep}) → P (\\nat 19999900000)\nq = λ P y. y\n");
        format!("Type 0 where\n  p : {to}(i : 𝕀) → D\n  c : (i : 𝕀) → D [i = 0 ↦ p {zs}{last}]")
        let all = g
        let all = with_what_they_mention(&g, &Vec::from_iter(all), &|_| true, &|_| None);
        let args = ["--allow-native-ext", "nat", "--kernel", kernel, &text];
        let args = ["--allow-native-ext", "nat", "--show", "l.A.big", input];
        let args = ["--allow-native-ext", "nat", "--stack-size", size, &text];
        let args = ["--kernel", kernel, "--step-limit", "120000", &text];
        let args = ["-j", jobs, "--allow-axioms", axioms, "--show", shown, input];
        let g = session(Written::OverTheBuiltIn, stack);
        let into = dir.checked(name, &[["A", &text, ""]]);
        let limits = ["--step-limit", "900000000", "--process-memory", "256MiB"];
        let text = dir.put("t.core.antt", text);
        let text = dir.put("t.core.antt", text);
        let text = dir.put("t.core.antt", text);
        let text = dir.put("t.core.antt", text);
        let text = dir.put("t.core.antt", text);
        let text = dir.put("t.core.antt", text);
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!("data N : Type 0 where\n  z : N\n  s : N → N\n\ndata D : {declared}\n");
        let text = format!("data N : Type 0 where\n  z : N\n\n{a}{b}");
        let text = format!("q : (A : Type 0) → A → Type 0\nq = λ A a. Ext (i. A) [{faces}]\n");
        print_items(&g, &all, stack).expect("it is printed")
        |a: &str, then: &str| format!("elim {nat} {{0}} (λ _. N) {then} (λ _ _. {then}) {a}");
        |last| format!("Type 0 where\n  c : (f : {to}N → D) (i : 𝕀) → D [i = 0 ↦ f {zs}{last}]");
        }
        }
        }
        }
        }
    "data \"l.A.Two\" : Type 0 where\n  \"l.A.a\" : \"l.A.Two\"\n  \"l.A.b\" : \"l.A.Two\"\n";
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a built-in axiom counts only where something rests on it)
    // (a module that sorts first, and names what it uses in no line of its head)
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    assert!(
    assert!(!core(&[&plain]).1.contains("no proof"));
    assert!((lines.flat_map(str::split_whitespace)).eq(printed.split_whitespace()));
    assert!(made.expect("it runs").success());
    dir.put("high/l.B.oantt", file("l.B"));
    ends(
    ends(
    ends(
    ends(
    ends(
    ends(&["--allow-native-ext", "nat", &wrong], 1, &["l.A.big"]);
    ends(&["--arena-nodes", "65536", &wide], 3, &["--arena-nodes"]);
    ends(&["--help"], 2, &["usage: antt-core"]);
    ends(&["--kernel", "both", &text], 0, &both);
    ends(&["--kernel", "x", "x"], 2, &["proved, new or both"]);
    ends(&["--memory-limit", "1MiB", &wide], 3, &[]);
    ends(&["--process-memory", "256MiB", &text], 0, &[]);
    ends(&["--step-limit", "120000", &text], 0, &[]);
    ends(&["--step-limit", "50", &files], 3, &["--step-limit"]);
    ends(&["-j", "1", "-j", "2", "x"], 2, &["given twice"]);
    ends(&["-j", "\u{1b}"], 2, &["\\u{1b}"]);
    ends(&[&dir.at("")], 1, &["hold no item"]);
    ends(&[&dir.at("nothing")], 2, &["nothing"]);
    ends(&[&dir.put("\u{1b}", "")], 2, &["\\u{1b}\" is no folder"]);
    ends(&[&dir.put("deep.core.antt", deep)], 3, &[]);
    ends(&[&into], 0, &["3 modules checked"]);
    ends(&[&into], 1, &[printed, "does not name them: \"l.A.any\""]);
    ends(&[&low, &high, &text], 0, &["1 module checked"]);
    ends(&[&pipe], 2, &["not a regular file"]);
    ends(&[&wide], 0, &[]);
    ends(&args, 0, &[]);
    ends(&args, 0, &[printed, "axioms: \"l.A.any\""]);
    ends(&args, 1, &["no definition named"]);
    for (callee, other, status) in [
    for (declared, status) in [
    for (each, tail, status) in [
    for (faces, status) in [
    for (jobs, input) in [("1", &files), ("3", &files), ("1", &text), ("3", &text)] {
    for (kernel, status) in [("proved", 0), ("new", 3), ("both", 3)] {
    for (name, of, at) in [("lem", "Lem", "0"), ("resize", "PropResizing", "0, 0")] {
    for (size, status) in [("64MiB", 3), ("2GiB", 0)] {
    for (ty, a, b, status) in [
    for [a, b] in [[&data, &idle], [&idle, &data]] {
    for args in [&[][..], &["--help"], &["-j", "0", "x"], &["--show"]] {
    for input in [&files, &dir.put("t.core.antt", text)] {
    for kernel in ["proved", "new"] {
    let (axioms, shown) = ("Q.Axiom.lem,Q.Axiom.ac", "Q.Native.Nat.add.suc");
    let (end, line) = (filler("1"), format!("(z. G ({}))", filler("z")));
    let (nat, add) = ("\"Prim.Native.Nat.ℕ\"", "\"Prim.Native.Nat.◌+◌\"");
    let (nat, add) = ("\"Prim.Native.Nat.ℕ\"", "\"Prim.Native.Nat.◌+◌\"");
    let (nat, suc) = ("\"Prim.Native.Nat.ℕ\"", "\"Prim.Native.Nat.suc\"");
    let (nat, zero) = ("\"Prim.Native.Nat.ℕ\"", "(\\nat 0)");
    let (to, zs) = ("N → ".repeat(4096), "z ".repeat(4096));
    let [wide, own, args] = ["N → ", "D → ", "a "].map(|it| it.repeat(1500));
    let above = "\"l.B.t\" : \"l.A.Two\"\n\"l.B.t\" = \"l.A.a\"\n";
    let args = ["--allow-axioms", "l.A.any", "--show", "l.A.t", &into];
    let args = ["--allow-axioms", axioms, "--show", "Q.no", &files];
    let args = ["--allow-native-ext", "nat", "--memory-limit", "64MiB"];
    let args = ["--kernel", "both", "--allow-axioms", "A,G,f,g", &text];
    let both = ["kernel: new\nkernel: proved\nchecked: 4 items"];
    let data = format!(
    let deep =
    let deep = format!("elim {nat} {{0}} (λ _. {nat}) (\\nat 0) (λ n r. {add} r n) (\\nat 200000)");
    let deep = format!("u : Type 1\nu = {}Type 0\n", "(".repeat(4_000_000));
    let dir = Scratch::new("axiom");
    let dir = Scratch::new("busy");
    let dir = Scratch::new("chains");
    let dir = Scratch::new("costly");
    let dir = Scratch::new("faces");
    let dir = Scratch::new("field");
    let dir = Scratch::new("kernel");
    let dir = Scratch::new("lem");
    let dir = Scratch::new("lib");
    let dir = Scratch::new("limits");
    let dir = Scratch::new("native");
    let dir = Scratch::new("order");
    let dir = Scratch::new("second-run");
    let dir = Scratch::new("stack");
    let dir = Scratch::new("symbol");
    let dir = Scratch::new("tails");
    let dir = Scratch::new("unread");
    let dir = Scratch::new("usage");
    let dir = Scratch::new("wide");
    let double = |n| format!("{}suc zero{}", "double (".repeat(n), ")".repeat(n));
    let field =
    let file = |m: &str| std::fs::read(format!("{into}/{m}.oantt")).expect("it is there");
    let files = dir.checked("c", &[["l.A", text, ""]]);
    let files = dir.checked("c", &[["Q", &prim, ""], ["Q.Native.Nat", &nat, ""]]);
    let filler = |to| format!("hcom 0 {to} (A → A) [k = 0 ↦ j. λ x. f j x] (λ x. f 0 x)");
    let first = "\"a.t\" : \"l.A.Two\"\n\"a.t\" = \"l.B.t\"\n";
    let high = dir.at("high");
    let idle = format!("t : Type 0\nt = {record}\n\n");
    let import = "--@ import l.A - -\n";
    let into = dir.checked(
    let into = dir.checked("own", &[["l.A", &own, ""]]);
    let labels = (0..100).map(|k| format!("f{}{k} : N", "x".repeat(1000)));
    let lines = texts
    let list = "f k (\"Prim.Native.Nat.◌+◌\" k (\\nat 1100)) t";
    let low = dir.put("low.a", archive(&[("l.A.oantt/", &file("l.A"))]));
    let made = std::process::Command::new("mkfifo").arg(&pipe).status();
    let name = format!("{}.@{{{}}}", "a".repeat(40_000), ",".repeat(40_000));
    let nat = "\"Prim.Native.Nat.ℕ\"";
    let nat = "\"Prim.Native.Nat.ℕ\"";
    let nat = renamed(&String::from_iter(built_in::texts_of(antt_native::ALL[0])));
    let natives = antt_native::ALL.iter().filter(|it| it.scalar().is_some());
    let ones = times("L", "cons f r", "nil", 6001);
    let own = format!(
    let path = |last| {
    let pipe = dir.at("pipe.core.antt");
    let plain = dir.checked("plain", &[["l.A", TWO, ""]]);
    let prim = renamed(built_in::PRIM);
    let printed = "axiom \"l.A.any\" : \"l.A.Two\"";
    let printed = antt_terms::with_large_stack(|stack| {
    let read =
    let record = format!("{{{}}}", Vec::from_iter(labels).join("; "));
    let renamed = |text: &str| text.replace("\"Prim.", "\"Q.");
    let sort = |last| {
    let text =
    let text = dir.put("t.core.antt", "u : \"l.A.Two\"\nu = \"l.B.t\"\n");
    let text = dir.put("t.core.antt", format!("symbol \"{name}\" ≤ ⊤\n"));
    let text = dir.put("t.core.antt", prim + "\n" + &nat);
    let text = dir.put("t.core.antt", text);
    let text = dir.put("t.core.antt", text);
    let text = dir.put("t.core.antt", text);
    let text = dir.put("t.core.antt", text);
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("q : (P : {nat} → Type 0) → P ({deep}) → P (\\nat 0)\nq = λ P y. y\n");
    let text = r#"data "l.A.Is" : "Prim.Native.Nat.ℕ" → Type 0 where
    let texts = [built_in::PRIM]
    let times = |end: &str, step: &str, n: u64| {
    let times = |ty: &str, step: &str, end: &str, n| {
    let twice = |n| times(nat, &format!("{suc} ({suc} r)"), "(\\nat 0)", n);
    let twos = |last| times("L", "cons (λ x. f x) (cons f r)", last, 3000);
    let wide = (0..20_000).map(|k| format!("a{k} : (x : Type 0) → x → x"));
    let wide = dir.put("wide.core.antt", wide);
    let wide = format!("u : Type 1\nu = {{{}}}\n", Vec::from_iter(wide).join("; "));
    let words = [
    let words = [
    let wrong = dir.checked("w", &[["l.A", &text.replace("*", "+"), ""]]);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
  "l.A.it" : "l.A.Is" (\nat 1000000000000)
"#;
"l.A.big" : "l.A.Is" ("Prim.Native.Nat.◌*◌" (\nat 1000000) (\nat 1000000))
"l.A.big" = "l.A.it"
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Texts and files that a check could have left.
/// `dear a` takes more steps than the limit allows. `w` calls `f` often with its seal open. Outside `w` it is shut.
/// Each list has a different number of elements before the shared tail.
/// The arguments are equal after many steps, and the calls are dear to compute: the run that gives that comparison up is not the last.
/// The built-in texts are the elaborator's work, so under other names they serve as a library that it made.
/// The first numeral has more successors than the stack could hold calls. The other chains differ only far down, or want η throughout.
/// The proved kernel's loader cuts an application at 4,096 arguments, unless the declaration has a wider head.
/// The proved kernel's step limit is too low to walk the tail once for each list.
/// The two kernels count steps apart, so a limit between their counts shows which one ran.
/// What is derived from `D` is costly. The long labels are sent with whichever item comes first.
/// Whoever reads those texts trusts the printer, as for `--show`, and not the parser.
const TWO: &str =
fn a_built_in_axiom_counts_at_any_depth() {
fn a_composite_of_constructors_computes_at_a_field_that_is_a_function() {
fn a_costly_declaration_passes_in_either_order() {
fn a_face_may_apply_a_wide_head() {
fn a_library_is_checked_again_and_a_theorem_is_shown() {
fn a_long_chain_of_constructors_is_compared_to_its_end() {
fn a_long_comparison_that_holds_is_made_in_the_second_run() {
fn a_long_name_of_a_symbol_takes_little_memory() {
fn a_stop_for_memory_names_what_was_being_checked() {
fn a_wrong_call_ends_with_2() {
fn an_argument_of_a_sealed_function_is_not_computed() {
fn an_axiom_is_printed_and_must_be_allowed() {
fn each_face_of_an_extension_type_must_be_able_to_hold() {
fn each_limit_ends_with_3() {
fn inputs_follow_those_that_they_use() {
fn native_code_answers_only_where_it_is_enabled() {
fn the_built_in_texts_are_the_print_of_what_the_kernel_holds() {
fn the_kernel_that_was_asked_for_checks() {
fn the_proved_kernel_compares_a_shared_tail_once() {
fn the_stack_is_as_large_as_was_asked() {
use antt_text::session::{print_items, with_what_they_mention};
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
