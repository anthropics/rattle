


































                    assert!(elaboration < 30_000 && kernel < 30_000, "{what}");
                    assert_eq!(status, Status::Admitted, "{what}");
                    let (status, elaboration, kernel) = tower(leaf, first, head, 1, body);
                    let what = format!("{leaf}{first}{head}, {body}: {elaboration}, {kernel}");
                 {name} load size obs (suc n) = let s : St = {state} in {uses}{name} load size obs n{close}\n"
                "abbrev {name} : (ℕ → St) → (St → ℕ) → ({seen} → ℕ) → ℕ → List\n{name} load size obs zero = nil\n\
                // (in a `where` function the elaborator makes the comparison too)
                for body in ["h", "k\n  where\n    k : RIGHT\n    k = h"] {
                }
            "\
            "{words}\ngoal : (w : W) (m n : ℕ) (f g : ℕ → Two) (line : f ≡ g) (l : 𝕀) (R : ℕ → Type 0) →\n    let y : ℕ → Two = line l in {ty}\ngoal w m n f g line l R h = h\n"
            )
            for head in ["shut", "line l", "y"] {
            format!(
            format!("record X{k} : Type 0 where\n{first}  a : Box X{below}\n  b : Box X{below}\n\n")
            let below = k - 1;
            let state = state.replace("STATE", value);
            }
        "  f : ℕ → ℕ\n",
        "  n : Sealed\n",
        "  n : ℕ\n  p : n ≡ n\n",
        "  n : ℕ\n",
        "  p : zero ≡ zero\n",
        "",
        "(u (same t)) ".repeat(arguments),
        "(u t) ".repeat(arguments),
        "\
        "\
        "\
        "\
        "cons (obs s) (".repeat(64),
        "cons (obs s.regs) (".repeat(64)
        "cons (size s) ({leaves}{}",
        "Inner",
        "let p : Two = y (first m {m}m) in let q : Two = y (first m {m}n) in
        "let p : Two = y m in let c : Two = first p {m}m in let d : Two = first p {m}n in
        "record (STATE) { pc = n }",
        "shut",
        "St",
        "STATE",
        "y",
        (0..n).map(|k| format!("  {name}{k} : ℕ\n")).collect()
        (t.status, t.steps.elaboration, t.steps.kernel)
        ));
        ));
        .collect();
        .map(|k| {
        16,
        2,
        40_000,
        70_000,
        assert!(kernel < 20_000, "{arguments}: {kernel} steps");
        assert!(kernel < 20_000, "{kernel} steps");
        assert!(kernel < most, "{seen}: {kernel} steps");
        assert_eq!(status, Status::Admitted);
        assert_eq!(status, Status::Admitted, "{arguments}");
        assert_eq!(status, Status::Admitted, "{ty}");
        body.replace("RIGHT", &format!("P ({head} {right})"))
        for first in ["", "  e : Empty\n", "  p : zero ≡ zero\n"] {
        format!("(both {size} (λ x. suc x) m)"),
        format!("(twice {size} (λ x. suc x) m)"),
        format!("{}{inner}{}", open.repeat(16), close.repeat(16))
        let (a, r) = (fields("a", 6), fields("r", plain));
        let (left, right) = (list("left", "go load n"), list("right", "load n"));
        let (status, _, kernel) = goal(format!(
        let (status, _, kernel) = goal(format!(
        let (status, _, kernel) = tower("  n : ℕ\n  p : n ≡ n\n", "", "shut", arguments, "h");
        let checked = check_file_with(&format!("{WORDS}\n{text}"), options);
        let close = ")".repeat(uses.matches("cons").count());
        let list = |name: &str, value: &str| {
        let mut options = CheckOptions::on(stack);
        let rounds = format!("({}zero{})", "suc (".repeat(40), ")".repeat(40));
        let t = checked.decls.iter().find(|d| d.name == "goal");
        let t = t.expect("goal");
        options.limits.max_steps = 1_000_000;
        regs,
        uses,
        }
        })
        };
    (((i : 𝕀) → R p.a) → R (drop (again w) m m p.b {left})) → ((i : 𝕀) → R q.a) → R (drop w m m q.b {right})"
    ))
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(elaboration < 20_000, "{elaboration} steps");
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted, "{kernel} steps");
    for (plain, more, seen, state, uses, head, most) in [whole, field] {
    for arguments in [15, 31, 70] {
    for leaf in leaves {
    for ty in [outside, calls] {
    goal(format!(
    let (arrows, unread, m) = ("ℕ → ".repeat(70), "_ ".repeat(70), "m ".repeat(69));
    let (left, blank) = (nest("f (once (", "r", "))"), nest("f (once (", "_", "))"));
    let (left, right) = (
    let (left, right) = (
    let (status, _, kernel) = goal(format!(
    let (status, elaboration, _) = goal(format!(
    let (w1, w2, w) = (four("Empty"), four("W1"), four("W2"));
    let arrows = "ℕ → ".repeat(arguments);
    let calls = format!(
    let field = (
    let fields = |name: &str, n: usize| -> String {
    let fields: String = (0..640).map(|k| format!("  f{k} : ℕ\n")).collect();
    let four = |t: &str| format!("  a : {t}\n  b : {t}\n  c : {t}\n  d : {t}\n");
    let leaves = [
    let leaves: String = (0..6).map(|k| format!("cons s.regs.a{k} (")).collect();
    let nest = |open: &str, inner: &str, close: &str| {
    let outside = format!(
    let records: String = (1..=40)
    let regs = "  regs : Inner\n  more : Inner\n";
    let right = nest("f (once (keep (", "r", ") t))");
    let size = format!("({}zero{})", "suc (".repeat(20), ")".repeat(20));
    let size = format!("{}suc zero{}", "double (".repeat(13), ")".repeat(13));
    let uses = format!(
    let whole = (
    let words = format!(
    R (drop (again w) c.a p.a c.b {left}) → R (drop w p.a d.a d.b {right})"
    }
    }
    }
    }
    })
    };
    };
  a : ℕ
  b : ℕ
  cons : ℕ → List → List
  nil : List
  pc : ℕ
  suc : ℕ → ℕ
  v : A
  zero : ℕ
"
"
"
"
",
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ("decisions in place").
//! At a record type the fields that wait on conversion's stack follow from a field whose head and spine were compared
/// `first`: what stands before the two. `head`: `shut`, a point of a line, or the variable `y`.
/// `p.b` against `q.b` fails inside the attempt on `drop`, from the stack, before the costly arguments are computed. It must not be answered there:
/// `Sealed` does not unfold outside an `unfolding` line.
/// A call against the neutral that it comes to, in another spelling, at forty records that hold the level below twice. `again` is declared
/// before `shut`, so the call of `shut` gives way to a neutral first. `leaf`: the fields of the lowest record.
/// Each of 8,192 levels leaves an empty field on the stack. To read the two spines whole for each would pass the limit on toil.
/// In each of forty rounds one pair is met 64 times, and must be in the record after the first. A record whose fields were answered before
/// it had cost enough would be paid for each time. So would a field that was answered and not recorded.
/// neither by a pair that was kept outside the attempt, nor, for two calls, by one that was kept inside.
/// The arguments of the first leaf wait on the stack too. The pair is kept once they have held.
/// The blank is solved beneath sixteen failed attempts. The unifier then begins again, if it is still shown the fields that wait.
/// The status of `goal`, and its steps in elaboration and in the kernel, under a limit of a million steps.
abbrev again : W → W
abbrev again : X → X
abbrev both : ℕ → (ℕ → ℕ) → ℕ → ℕ
abbrev double : ℕ → ℕ
abbrev drop : W → ℕ → ℕ → ℕ → ℕ → ℕ
abbrev first : {{A : Type 0}} → A → {arrows}A
abbrev go : (ℕ → St) → ℕ → St
abbrev keep : Wide → Wide → Wide
abbrev once : Wide → Wide
abbrev same : ℕ → ℕ
abbrev T : ℕ → Type 0
abbrev twice : ℕ → (ℕ → ℕ) → ℕ → ℕ
abbrev X : Type 0
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
again w = w
again x = x
again x = x
axiom f : Wide → Wide
axiom shut : {arrows}X40
axiom shut : ℕ → St
axiom shut : ℕ → X
both (suc n) f = λ x. both n f (both n f x)
both zero f = f
const WORDS: &str = "\
data List : Type 0 where
data ℕ : Type 0 where
double (suc n) = suc (suc (double n))
double zero = zero
drop w a b c dear = zero
first x {unread}= x
fn a_leaf_with_many_arguments_decides_too() {
fn a_long_spine_is_not_read_whole_for_each_field() {
fn after_a_solution_the_unifier_is_still_asked() {
fn an_attempt_fails_where_it_failed_before() {
fn goal(text: String) -> (Status, u64, u64) {
fn the_cost_does_not_double_with_each_level() {
fn tower(leaf: &str, first: &str, head: &str, arguments: usize, body: &str) -> (Status, u64, u64) {
fn what_eta_would_record_is_recorded() {
go load k = load (same k)
goal : (r t : Wide) → {left} ≡ {right}
goal : (u : ℕ → ℕ) (t : ℕ) (line : shut ≡ shut) (l : 𝕀) (y : {arrows}X40) (P : X40 → Type 0) → P (again ({head} {left})) → P ({head} {right})
goal : (u : ℕ → ℕ) (t : ℕ) (P : X → Type 0) → P (again (shut (u t))) → P (shut (u t))
goal : (y : ℕ → St) (size : St → ℕ) (obs : {seen} → ℕ) (P : List → Type 0) → P (left {head} size obs {rounds}) → P (right {head} size obs {rounds})
goal r t = let q : {blank} ≡ {right} = refl in q
goal u t line l y P h = {}
goal u t P h = h
goal y size obs P h = h
infix 4 ◌≡◌
keep a b = a
once a = f a
record Box (A : Type 0) : Type 0 where
record Empty : Type 0 where
record Inner : Type 0 where
record St : Type 0 where
record Two : Type 0 where
record W : Type 0 where
record W1 : Type 0 where
record W2 : Type 0 where
record Wide : Type 0 where
record X0 : Type 0 where
refl : {{A : Type 0}} {{x : A}} → x ≡ x
refl {{x = x}} = λ i. x
same t = t
Sealed : Type 0
Sealed = ℕ
T (suc n) = T n × Empty
T zero = ℕ
twice (suc n) f = λ x. twice n f (twice n f x)
twice zero f = f
use antt_elab::session::{CheckOptions, Status, check_file_with};
X = T ({size})
{a}
{fields}
{leaf}
{left}
{records}abbrev again : X40 → X40
{right}
{r}{more}
{w1}
{w2}
{w}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
