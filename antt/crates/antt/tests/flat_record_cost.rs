



















                    "record N{k} : Type 0 where\n  n : ℕ\n  before : N{}\n\n",
                    k - 1
                "abbrev O{k} :{} → Type 0\nO{k}{} = ℕ\n\n",
                "abbrev O{k} :{} → Type 0\nO{k}{} = ℕ\n\n",
                "{head}t : (P : ℕ → Type 0) (Q : Two → Type 0) (c : Out) (x y : ℕ) → {from}{to}\nt P Q c x y p = p\n"
                )
                .collect::<String>()
                .collect::<String>()
                .map(|j| format!(" (f{j} : O{j}{})", names(j)))
                .map(|j| format!(" ({})", entry(j)))
                f : ℕ → ℕ\nf n = n\n\ng : ℕ → ℕ\ng n = n\n\nk {ℓ} : ℕ → ℕ\nk n = n\n\nh : ℕ → ℕ → ℕ\nh m n = m\n\n";
                format!(
                names(k)
                names(k, "")
                record Mid : Type 0 where\n  i : Two\n  j : Two\n\nrecord Out : Type 0 where\n  m : Mid\n\n\
                telescope(k),
                telescope(k),
             abbrev d : N{n} → N{n}\nd w = w\n\nt : (w : N{n}) (i : 𝕀) (P : ℕ → Type 0) → P ((d w){path}.p i) → P ((d w){path}.p i)\nt w i P h = h\n",
             t : (w : N{n}) (i j : 𝕀) (P : ℕ → Type 0) → let x : N0 = w{} in {}\nt w i j P = ({})\n",
            "  f{k} : At (m{k} 0)\n  m{} : (i : 𝕀) → ℕ [ 0 = 0 ↦ suc (m{k} 0) ]\n",
            ".before".repeat(n)
            ".before".repeat(n),
            "abbrev after{k} : (p : N{j}) → S{k} p → N{k}\nafter{k} p s = record {{ before = p ; now = s }}\n\n"
            "abbrev F{i} : (B → Ls) → B → Type 0\nF{i} f n = F{j} f (l n) × F{j} f (r n)\n\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  a : ℕ\n  p : Path ℕ a a\n  q : Path ℕ a a\n\n{chain}\
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  p : Path ℕ zero zero\n\n{chain}\
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord R (P : ℕ → Type 0) : Type 0 where\n  a : ℕ\n{fields}\nt : (P : ℕ → Type 0) (r : R P) → {pairs}ℕ{close}\nt P r = {parts}zero{close}\n"
            "down : In → N{n}\ndown c = {viewed}\n\nup : N{n} → In\nup p = record {{ f0 = p{}{up} }}\n",
            "P c.m.i.a → ".into(),
            "P c.m.i.a → ".into(),
            "P c.m.i.a".into(),
            "P c.m.i.a".into(),
            "P c.m.i.b".into(),
            "P c.m.j.a".to_string(),
            "record S{k} (p : N{j}) : Type 0 where\n  v : ℕ\n\nrecord N{k} : Type 0 where\n  before : N{j}\n  now : S{k} before\n\n"
            "{:?}",
            "{head}t : (Q : Two → Type 0) (x : ℕ) → {opened}{} → {to}\nt Q x o p = p\n",
            &format!("record R : Type 0 where\n{fields}\nt : (c : R) → O{n}{given}\nt c = zero\n");
            (0..k)
            (0..k)
            (t.memory.elaboration_peak_bytes, t.memory.kernel_peak_bytes)
            );
            );
            );
            .collect()
            .collect();
            .iter()
            .map(|d| (d.name.clone(), d.steps.elaboration + d.steps.kernel))
            .map(|k| {
            0 => format!("(after{k} {before} {now})"),
            _ => format!("(record {{ before = {before} ; now = {now} }})"),
            assert!(d.steps.elaboration + d.steps.kernel < 100_000, "{}", d.name);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(status_of_t(text.clone()), status, "{text}");
            assert_eq!(t.status, Status::Admitted);
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            c.decls.iter().all(|d| d.status == Status::Admitted),
            c.decls.last()
            format!(" (f{j} : O{j}{earlier})")
            format!("t : R → ℕ\nt r = r.{}\n", names[names.len() - 1])
            k + 1
            let c = check_file(&text, stack);
            let c = check_file(&text, stack);
            let c = check_file(&text, stack);
            let c = check_file(&text, stack);
            let c = check_file(&text, stack);
            let earlier: String = (0..j).map(|i| format!(" f{i}")).collect();
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let t = c.decls.last().expect("t");
            let text = format!(
            level(&built, format!("f{k}")),
            level(&viewed, format!("(c.f{k})")),
            path = ".before".repeat(n)
            String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev O0 : Type 0\nO0 = ℕ\n\n");
            String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev O0 : Type 0\nO0 = ℕ\n\n");
            t.steps.elaboration
            t.steps.elaboration
            t.steps.elaboration
            t.steps.elaboration + t.steps.kernel
            text += &format!(
            text += &format!(
            text += &format!("record O{k}{} : Type 0 where\n  v : ℕ\n\n", telescope(k));
            two("k {0} x", "y") + " → ",
            two("k {0} x", "y"),
            two("k {1} x", "y"),
            two("x", "x")
            vec!["(λ h. h)"; uses].join(", ")
            vec![format!("(P (x.p i) → P (x{at}))"); uses].join(" × "),
            })
         abbrev a1 : B → Ls\na1 n = k {list} (C{}) (M{} leaf)\n\nabbrev a2 : B → Ls\na2 n = k {list} (C{}) (M{} (node leaf leaf))\n\n\
         abbrev both : ℕ → ℕ → ℕ\nboth zero y = y\nboth (suc x) y = y\n\n\
         abbrev C : {}T\nC{} = leaf\n\nabbrev M : {}T → T\nM{} t = leaf\n\nabbrev k : Ls → T → T → Ls\nk xs c t = xs\n\n\
         abbrev dear : ℕ → ℕ → ℕ\ndear zero x = x\ndear (suc n) x = both (dear n x) (dear n (both x x))\n\n\
         abbrev g : R → R → R → ℕ → ℕ\ng p q r zero = zero\ng p q r (suc n) = dear 16 zero\n\nabbrev out : ℕ → ℕ\nout x = zero\n\n\
         data P : (B → Ls) → B → Type 0 where\n  mk : (f : B → Ls) (n : B) → P f n\n\nabbrev F0 : (B → Ls) → B → Type 0\nF0 f n = P f n\n\n",
         record R : Type 0 where\n  a : ℕ\n  b : ℕ\n\nabbrev at : (A : Type 0) → A → ℕ\nat A _ = zero\n\n\
         t : (c : R) → ℕ\nt c = let y = c.a in\n      let T0 : Type 0 = Box c.b in\n{lets}      at (And T20 (Box c.a)) zero\n"
         t : (P : ℕ → Type 0) (h : ℕ → R) (k : ℕ → ℕ) (y : ℕ) → P (out (g (h (k y)) (h (k y)) (h (k y)) zero)) → P (out (g (h (k y)) (h (k y)) (h (k y)) (suc zero)))\nt P h k y p = p\n"
        "c.f0".to_string(),
        "data B : Type 0 where\n  e : B\n  l r : B → B\n\ndata Ls : Type 0 where\n  nil : Ls\n  cons : B → Ls → Ls\n\ndata T : Type 0 where\n  leaf : T\n  node : T → T → T\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata At (n : ℕ) : Type 0 where\n  at : At n\n\nrecord X : Type 0 where\n  m0 : (i : 𝕀) → ℕ [ 0 = 0 ↦ zero ]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord R : Type 0 where\n{fields}\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Box (n : ℕ) : Type 0 where\n  box : Box n\n\ndata And (A B : Type 0) : Type 0 where\n  mk : And A B\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nabbrev Own : L → Type 0\nOwn l = ℕ\n\nrecord R : Type 0 where\n",
        "f0".to_string(),
        "{small:?} {large:?}"
        "{small:?} {large:?}"
        "{} {} {}",
        (
        (
        (
        (built, viewed) = (
        (by_steps.into(), " (u x)".into(), " (w x)".into()),
        (swapped.into(), " w.b".into(), " w.a".into()),
        (t.steps.elaboration, t.steps.kernel)
        (two("f x", "x"), Status::Rejected),
        (two("f x", "y") + " → ", two("f x", "y"), two("f y", "y")),
        (two("f x", "y") + " → ", two("f x", "y"), two("g x", "y")),
        (two("x", "x"), Status::Admitted),
        (two("x", "y") + " → ", two("x", "y"), two("y", "x")),
        )
        )
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .map(|k| format!("      let T{k} : Type 0 = And T{j} T{j} in\n", j = k - 1))
        .map(|k| format!(" ; f{k} = (p{}).now", ".before".repeat(n - k)))
        .map(|k| format!("record N{k} : Type 0 where\n  before : N{}\n\n", k - 1))
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        arrows(60),
        arrows(64),
        assert!(
        assert!(said.contains("And T20 (Box c.a)"), "{said}");
        assert!(t.steps.kernel < 100_000, "{}", t.steps.kernel);
        assert!(t.steps.kernel < 20_000, "{}", t.steps.kernel);
        assert_eq!(status_of_t(text(other)), Status::Rejected, "{other}");
        assert_eq!(status_of_t(text.clone()), status, "{text}");
        assert_eq!(t.status, Status::Admitted);
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        at(60)
        at(60),
        at(64),
        at(64),
        c.decls
        c.decls.iter().find(|d| d.name == "t").expect("t").status
        flat += &format!("  f{k} : S{k} {built}\n");
        for (to, status) in [(holds, Status::Admitted), (fails, Status::Rejected)] {
        for d in &c.decls {
        for k in 0..n {
        for k in 1..=n {
        for k in 1..n {
        format!(
        format!(
        format!("{}nil{}", "(cons n ".repeat(15), ")".repeat(15)),
        large.0 < 6 * small.0 && large.1 < 6 * small.1,
        large.0 < 6 * small.0 && large.1 < 6 * small.1,
        let (pairs, close) = ("P r.a × (".repeat(n), ")".repeat(n));
        let all: String = (0..n).map(|i| format!(" f{i}")).collect();
        let c = check_file(&holds, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let c = check_file(&text, stack);
        let chain: String = (1..=n)
        let earlier = (names[..k].iter()).fold("nil".to_string(), |l, f| format!("(cons {f} {l})"));
        let entry = |j: usize| format!("f{j} : O{j}{}", names(j, ""));
        let entry = |j: usize| {
        let fields: String = (0..n).map(|j| format!("  {}\n", entry(j))).collect();
        let fields: String = (0..n).map(|k| format!("  f{k} : P a\n")).collect();
        let given: String = (0..n).map(|j| format!(" (c.f{j})")).collect();
        let j = i - 1;
        let j = k - 1;
        let level = |before: &str, now: String| match k % 3 {
        let mut text =
        let mut text =
        let mut text = String::from("data ℕ : Type 0 where\n  zero : ℕ\n\n");
        let names = |k: usize, of: &str| (0..k).map(|i| format!(" {of}f{i}")).collect::<String>();
        let names = |k: usize| (0..k).map(|i| format!(" f{i}")).collect::<String>();
        let parts: String = (0..n).map(|k| format!("(r.f{k}, ")).collect();
        let said = c.decls.iter().find(|d| d.name == "t").expect("t").errors[0].words();
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let t = c.decls.last().expect("t");
        let telescope = |k: usize| (0..k).map(entry).collect::<String>();
        let telescope = |k: usize| {
        let telescope = |k: usize| {
        let text = format!(
        let text = format!(
        let text = format!(
        names(60),
        names(64),
        of("down"),
        of("In") < 100_000 && of("down") < 12_000 && of("up") < 50_000,
        of("In"),
        of("up")
        steps(n, |names| {
        String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  x : ℕ\n\n");
        String::from("record In : Type 0 where\n  f0 : N0\n"),
        t.steps.kernel
        text +=
        text += &format!(
        text += &format!(
        text += &format!(
        text += &format!(
        text += &format!("  f{k} : Own {earlier}\n");
        text += &format!("t :{} → ℕ\nt{all} = zero\n", telescope(n));
        text += &format!("t :{} → ℕ\nt{} = zero\n", telescope(n), names(n));
        |k| " n".repeat(k),
        |k| "B → ".repeat(k),
        |k| (0..k).map(|i| format!(" x{i}")).collect::<String>(),
        }
        }
        }
        }
        }
        })
        })
        })
        })
        })
        })
        };
        };
        };
        };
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
    // (a call is made anew wherever it is the type of an argument, at a step for some sixteen of its own)
    // (four times the fields: sixteen times the steps if each field's type is made)
    // (tables are weighed from time to time, so a short text shows none)
    // (twice the fields: the elaborator makes each type, at a step for some sixteen of its arguments)
    // (twice the length: four times the steps; with the cube it was over six)
    // a call that was made where `f` unfolds is not the call that is made where it does not
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(2 * large < 7 * small, "{small} {large}");
    assert!(kernel < 45_000, "{kernel}");
    assert!(large < 5 * small, "{small} {large}");
    assert!(large < 7 * small, "{small} {large}");
    assert!(long < 3 * short, "{short} {long}");
    assert_eq!(status_of_t(text.to_string()), Status::Admitted);
    for (from, holds, fails) in [
    for (to, status) in [
    for i in 1..=14 {
    for k in 0..40 {
    for k in 0..n {
    for k in 1..=n {
    for other in [".p j", ".q i"] {
    grows_with_the_fields(|n| {
    let (arrows, names) = (
    let (list, at) = (
    let (mut flat, mut built, mut viewed) = (
    let (n, uses) = (80, 40);
    let (short, long) = (steps(100), steps(200));
    let (small, large) = (bytes(2_000), bytes(8_000));
    let (small, large) = (cost(30), cost(60));
    let (small, large) = (cost(30), cost(60));
    let (small, large) = (cost(40), cost(160));
    let (small, large) = (cost(50), cost(100));
    let by_steps = "let u : ℕ → ℕ = h x in let w : ℕ → ℕ = h y in P (u x) → P";
    let bytes = |n: usize| {
    let chain: String = (1..=n)
    let cost = |n: usize| {
    let cost = |n: usize| {
    let cost = |n: usize| {
    let fields: String = (0..14).map(|k| format!("  f{k} : ℕ\n")).collect();
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord Two : Type 0 where\n  a : ℕ\n  b : ℕ\n\nrecord Owt : Type 0 where\n  b : ℕ\n  a : ℕ\n\n\
    let holds = text(".p i");
    let kernel = antt_terms::with_large_stack(move |stack| {
    let lets: String = (1..=20)
    let mut text =
    let mut text = format!(
    let mut text = String::from(
    let mut text = String::from(
    let n = 48;
    let names: Vec<String> = (0..n).map(|k| format!("f{k}")).collect();
    let of = |name: &str| rows.iter().find(|row| row.0 == name).expect("a row").1;
    let opened = format!("(unfold f in {}) → ", two("f x", "x"));
    let rows = flat_over_nested(n, |viewed| {
    let steps = |n: usize| {
    let swapped = "let u : Two = record { a = x ; b = y } in let w : Owt = record { b = x ; a = y } in P u.a → P";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Of (a : ℕ) : Type 0 where\n  of : Of a\n\nrecord R : Type 0 where\n  a : ℕ\n  law : (n : ℕ) → Of (elim n [ zero ↦ a | suc m ↦ m ])\n\nt : R → R\nt r = record r { law = λ n. search r.law }\n";
    let text = format!(
    let text = format!(
    let text = |at: &str| {
    let two = |a: &str, b: &str| format!("Q (record {{ a = {a} ; b = {b} }})");
    let up: String = (1..=n)
    text += "\nt : (c : X) → At (c.m40 0)\nt c = at\n";
    text += "t : F14 a1 e → F14 a2 e\nt x = x\n";
    text += &format!("\n{}", rest(&names));
    text += &format!("{flat}\n{}", rest(&viewed));
    }
    }
    }
    }
    }
    }
    }
    })
    })
    })
    })
    })
    })
    })
    });
    });
    });
    };
    };
    };
    };
    };
    };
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A record whose every field's type names the fields before it. To type a projection, antt makes the type of that field alone.
/// `search` tells the code of an `elim` by its node, so a projection's type and the type that an update expects are made from one term.
/// A field that is defined by its boundary, each over the one before: to type a use of the last took twice the steps for each field more.
/// A first field that decides spends the decisions in place that all the fields would have taken. Else the difference behind it shows at once, and the dear call is unfolded.
/// A goal too long to write out is shown with the `let`s named. A field of a variable is not taken for the `let` that happens to be bound to it.
/// A long call that is equal at sight spends the decisions in place that its arguments would have taken. Else the call beside it, which differs, is refused at once and unfolded
/// A path of fields is one node, and so is a record of the same parts: copies are not compared level by level.
/// A record each field of which has a type over all the fields before it, and a call that is given every field of a variable: its elaboration grows as its text does.
/// A record of `n` fields, the type of each an application to all the earlier ones, and `rest`. The steps of `t`: of its elaboration, and of the kernel's check.
/// A record of `n` steps nested by `before`, and the flat record whose field `k` has its step's type at the nested record rebuilt from the fields before it: every third level by a call of `after{k}`, the others by a literal. Returns each declaration's steps.
/// A telescope each entry of which applies a record type to all the entries before it: its elaboration grows with the square of its length, as its text does.
/// Every field of a wide record is projected, and each type names a parameter and the first field: memory grows with the fields, not with their square.
/// Paths, records and calls that differ in one part: a false text for each, beside the true one.
/// The same where each entry applies a definition: past 64 arguments two such calls are still one value at sight.
/// the work grows as the chain does.
/// To type a path applied at the end of a chain of fields on a folded call, whose types name no earlier field, no prefix of the chain is made:
/// Two applications of one path at the end of a long chain of fields are compared with no type made along the chain. The bound fails if each field's type is made.
/// where it stands, and the judgment round the two is too cheap to be remembered: 2¹⁴ meetings, 2,500,000 steps.
fn a_chain_of_defined_fields_is_not_walked_once_for_each_path() {
fn a_chain_of_fields_that_name_no_other_is_typed_without_its_prefixes() {
fn a_field_of_a_variable_is_shown_as_it_was_written() {
fn a_first_field_that_decides_leaves_its_neighbors_as_they_were() {
fn a_long_call_that_is_equal_at_sight_leaves_its_neighbors_as_they_were() {
fn a_path_of_fields_is_found_equal_at_sight() {
fn a_projection_binds_only_the_fields_that_its_type_names() {
fn a_projection_makes_the_type_of_its_own_field_alone() {
fn a_projections_type_is_made_from_the_fields_own_term() {
fn a_telescope_of_dependent_entries_costs_what_its_text_does() {
fn a_telescope_of_folded_calls_has_no_cliff_at_64_entries() {
fn flat_over_nested(n: usize, rest: impl Fn(&str) -> String) -> Vec<(String, u64)> {
fn grows_with_the_fields(cost: impl Fn(usize) -> (u64, u64)) {
fn status_of_t(text: String) -> Status {
fn steps(n: usize, rest: impl Fn(&[String]) -> String) -> (u64, u64) {
fn the_end_of_two_spines_is_compared_without_types() {
fn the_fields_of_a_variable_are_the_same_handles_wherever_they_are_written() {
fn what_differs_in_one_part_is_another_value() {
use antt_elab::session::{Status, check_file};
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
