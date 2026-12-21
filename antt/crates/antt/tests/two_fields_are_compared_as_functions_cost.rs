












                "(node (leaf ({})) (leaf ((table {a}).read {key})))",
                .replace("read (s z)", "read b")
                .replace("read z", "read a")
                long.replace('n', n)
             abbrev pass{k} : {{A : Type 0}} → Wide → A → A\npass{k} b x = pass{j} b x\n"
            "\nabbrev wide{k} : N → Wide\nwide{k} a = record {{ v = (wide{j} a).v; tag = (wide{j} a).tag }}\n\n\
            &more,
            )
            0,
            ["G", &shared(far(long, "a")), &shared(far(other, "b"))],
            assert!(long < 10 * short, "{claim:?}: {long} at 40, {short} at 20");
            format!(
            let [short, long] = [20, 40].map(|n| steps(n, "", claim, stack));
            side.replace("table", "tagged")
            stack,
         abbrev add : N → N → N\nadd z n = n\nadd (s m) n = s (add m n)\n\nabbrev last : N → N → N\nlast z a = a\nlast (s m) a = last m a\n\n\
         abbrev after : N → record {{ read : N → N }}\nafter z = table z\nafter (s n) = after n\n\nabbrev tagged : N → record {{ read : N → N }}\ntagged a = after (exp {1})\n",
         abbrev n13 : N\nn13 = {0}\n\nabbrev row : N → N → N\nrow a z = z\nrow a (s z) = z\nrow a (s (s _)) = last (exp {1}) a\n\n\
         abbrev none : N\nnone = z\n\nabbrev one : N\none = s z\n\nabbrev table : N → record {{ read : N → N }}\ntable a = record {{ read = row a }}\n\n\
        "\nabbrev dbl : N → N\ndbl z = z\ndbl (s m) = s (s (dbl m))\n\nabbrev exp : N → N\nexp z = s z\nexp (s m) = dbl (exp m)\n\n\
        "{more}\nclaim : (a b : N) (x : (r# b).D) → Path ({ty}) ({left}) ({right})\nclaim a b x = λ _. {right}\n"
        );
        );
        // (both tables unfold to one call, which is dear to run)
        ["(r# b).D → G", "(r# a).code", "(r# b).code"],
        ["G", "(r# a).code (pass60 (wide40 a) x)", passed],
        ["G", "(r# b).code (pass60 (wide40 a) x)", passed],
        ["Type 0", "(r# a).Fam x", "(r# b).Fam x"],
        [path, "(r# a).same", "(r# b).same"],
        for claim in claims {
        format!("node (leaf ({})) ({reads})", long.replace('n', "n13"))
        format!("node {} {}", read("n13", "z"), read("(s n13)", "(s z)"))
        let (long, other) = ("exp (s n)", "add (exp n) (exp n)");
        let read = |n, key| {
        let reads = format!("node (leaf ((table {a}).read none)) (leaf ((table {a}).read one))");
        let shared = |side: String| {
        nest(13),
        nest(30)
        steps(
        steps(0, &more, ["G", &far(long, "a"), &far(other, "b")], stack);
        steps(0, &more, ["G", &near(long, "a"), &near(other, "b")], stack);
        text += &format!(
        text += &format!("\nabbrev r{k} : N → Ty\nr{k} a = w (r{j} a)\n");
        }
        };
        };
    );
    );
    // (at data the reads may lie far apart; at names they follow each other)
    // (two chains so long that the refusal of `a` against `b` shows late)
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(claim.status, Status::Admitted, "{left} at {n}");
    claim.steps.elaboration + claim.steps.kernel
    for (k, j) in (1..=60).zip(0..) {
    for (k, j) in (1..=n).zip(0..) {
    let checked = check_file_with(&text, CheckOptions::on(on));
    let claim = (checked.decls.iter().find(|d| d.name == "claim")).expect("declared");
    let claim = format!(
    let claims = [
    let far = |long: &str, a| {
    let more = format!(
    let mut text = HEAD.to_string();
    let near = |long: &str, a| {
    let nest = |n| format!("{}z{}", "(s ".repeat(n), ")".repeat(n));
    let passed = "(r# b).code (pass60 (wide40 b) x)";
    let path = "(x : (r# b).D) → Path G ((r# b).code x) ((r# b).code x)";
    text += &claim.replace('#', &n.to_string());
    }
    }
    });
    });
    };
    };
  code : D → G
  code = λ p. node (T.code p.0) (T.code p.1);
  D : Type 0
  D = T.D × T.D;
  Fam : D → Type 0
  Fam = λ p. T.Fam p.0 × T.Fam p.1;
  leaf : N → G
  node : G → G → G
  s : N → N
  same : (x : D) → Path G (code x) (code x)
  same = λ p i. node (T.same p.0 i) (T.same p.1 i);
  tag : N
  tag : N
  tag = T.tag }
  v : N × N × N × N × N × N × N × N × N × N × N × N
  z : N
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: a nest of records in which a field calls the field below twice, compared at parameters that the fields drop. Unfolded, the two functions of a level are compared at
//! each argument, which doubles with each level. Conversion must compare them once, as functions.
/// The steps of the claim that `left` and `right` of type `ty` are equal, over the nest to depth `n`, for which `#` stands, and `more` declarations.
abbrev pass0 : {A : Type 0} → Wide → A → A
abbrev r0 : N → Ty
abbrev w : Ty → Ty
abbrev wide0 : N → Wide
const HEAD: &str = "data N : Type 0 where
data G : Type 0 where
fn a_case_that_no_argument_picks_is_not_computed() {
fn a_nest_of_40_levels_costs_at_most_ten_times_one_of_20() {
fn steps(n: usize, more: &str, [ty, left, right]: [&str; 3], on: antt_terms::StackBudget) -> u64 {
pass0 b x = x
r0 a = record { D = N; code = λ x. leaf x; same = λ x _. leaf x; Fam = λ _. N; tag = a }
record Ty : Type 1 where
record Wide : Type 0 where
use antt_elab::session::{CheckOptions, Status, check_file_with};
w T = record {
wide0 a = record { v = (z, z, z, z, z, z, z, z, z, z, z, z); tag = a }
}
}
}
