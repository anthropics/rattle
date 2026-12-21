// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two recursive calls at closed data are compared as calls: what that buys, what it must not accept, and where it must not look.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ _. a

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev drop : ℕ → L → L
drop zero xs = xs
drop (suc n) nil = nil
drop (suc n) (cons x xs) = drop n xs

abbrev twice : ℕ → ℕ → ℕ
twice zero m = m
twice (suc n) zero = zero
twice (suc n) (suc m) = twice n m + twice n m

abbrev mutual
  ev : ℕ → L → L
  ev zero xs = xs
  ev (suc n) nil = nil
  ev (suc n) (cons x xs) = od n xs
  od : ℕ → L → L
  od zero xs = xs
  od (suc n) nil = nil
  od (suc n) (cons x xs) = ev n xs

abbrev drop-to : (ℕ → ℕ) → ℕ → L → L
drop-to f zero xs = xs
drop-to f (suc n) nil = cons (f 0) nil
drop-to f (suc n) (cons x xs) = drop-to f n xs

abbrev both : ℕ → L → L × L
both zero xs = (xs, nil)
both (suc n) nil = (nil, nil)
both (suc n) (cons x xs) = ((both n xs).1, (both n xs).0)

abbrev past : ℕ → ℕ → L → L
past zero a xs = xs
past (suc n) a nil = nil
past (suc n) a (cons x xs) = past n a xs

data T : Type 0 where
  mk : ℕ → ℕ → T

abbrev staged : ℕ → T → (L → L)
staged zero a = λ b. b
staged (suc n) a = elim a as (λ _. L → L) [ mk d e ↦ λ b. elim b as (λ _. L) [ nil ↦ cons d nil | cons c r ↦ staged n a r ] ]

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev down : ℕ → ℕ → ℕ
down zero a = a
down (suc n) zero = zero
down (suc n) (suc a) = down n (pred (suc (suc a)))

abbrev copies : ℕ → ℕ → L
copies a zero = nil
copies a (suc n) = cons a (copies a n)

data Act : Type 0 where
  goto : ℕ → Act
  fork : Act → Act → Act

abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
Ok f zero x = L
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y

";

/// The verdict on `w`, which meets no limit and no internal error, and its steps.
fn checked(text: &'static str) -> (Status, u64) {
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let checked = check_file_with(&format!("{HEAD}{text}"), opts);
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
        let said = format!("{:?}", w.errors);
        assert!(
            w.errors.iter().all(|e| e.limit.is_none()) && !said.contains("Internal"),
            "{said}"
        );
        (w.status, w.steps.elaboration + w.steps.kernel)
    })
}

/// By cases, the first two double with each unit of the number, and the others take its square, or some 60 steps a unit. The last two
/// need a note that a projection inherits, and a note on a folded answer.
#[test]
fn a_call_against_its_clause_is_cheap() {
    for (text, most) in [
        (
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = refl\n",
            10_000,
        ),
        (
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = λ _. twice 40 k + twice 40 k\n",
            10_000,
        ),
        (
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 400 (cons x m)) → P (od 399 m)\nw P x m h = h\n",
            20_000,
        ),
        (
            "w : (x : ℕ) (m : L) → drop 400 (cons x m) ≡ drop 399 m\nw x m = refl\n",
            25_000,
        ),
        (
            "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 400 (cons x m) ≡ drop 399 o\nw x m o p = λ i. drop 399 (p i)\n",
            30_000,
        ),
        (
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 400 (cons x m)).0 → P (both 399 m).1\nw P x m h = h\n",
            20_000,
        ),
        (
            "w : (x : ℕ) → down 400 (suc x) ≡ down 399 (pred (suc (suc x)))\nw x = refl\n",
            25_000,
        ),
    ] {
        let (status, steps) = checked(text);
        assert!(
            status == Status::Admitted && steps < most,
            "{status:?} in {steps} steps: {text}"
        );
    }
}

/// The number, an argument, what the function holds, a projection of the answer, the function of a block, a point of a path, a hypothesis's code,
/// an argument that an earlier closure took.
#[test]
fn calls_that_differ_are_told_apart() {
    for text in [
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (drop 9 (cons x m)) → P (drop 7 m)\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m o : L) → P (drop 9 (cons x m)) → P (drop 8 o)\nw P x m o h = h\n",
        "w : (P : L → Type 0) (f g : ℕ → ℕ) (x : ℕ) (m : L) → P (drop-to f 9 (cons x m)) → P (drop-to g 8 m)\nw P f g x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 9 (cons x m)).0 → P (both 8 m).0\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 9 (cons x m)) → P (od 7 m)\nw P x m h = h\n",
        "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 9 (cons x m) ≡ drop 8 m\nw x m o p = λ i. drop 8 (p i)\n",
        "w : (P : L → Type 0) (a b : ℕ) → P (copies a 4) → P (cons a (copies b 3))\nw P a b h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (y : L) → P (staged 3 (mk 1 0) (cons x y)) → P (staged 3 (mk 0 0) (cons x y))\nw P x y h = h\n",
    ] {
        assert_eq!(checked(text).0, Status::Rejected, "{text}");
    }
}

/// The calls are types. By cases they double with each unit of the number.
#[test]
fn two_types_are_compared_as_calls() {
    let with = |g, n| {
        format!(
            "w : (f g : ℕ → Act) → Ok f 12 (fork (goto 0) (goto 1)) → Ok f 11 (goto 0) × Ok {g} 11 (goto {n})\nw f g p = p\n"
        )
        .leak()
    };
    let (status, steps) = checked(with("f", 1).replace("12", "60").replace("11", "59").leak());
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
    assert_eq!(checked(with("g", 1)).0, Status::Rejected);
    assert_eq!(checked(with("f", 0)).0, Status::Rejected);
}

/// The two types differ in an argument that is never read, so their attempt fails. Their cases are functions, and two calls in those are still compared as calls.
#[test]
fn a_failure_at_types_leaves_terms_their_attempt() {
    let text = "\
data Step : Type 0 where
  pass : ℕ → Step → Step
  to : ℕ → Step
  split : Step → Step → Step

abbrev H : (ℕ → Step) → ℕ → ℕ → Step → (ℕ → Type 0)
H f zero b x = λ m. m ≡ 0
H f (suc k) b (pass c x) = H f k c x
H f (suc k) b (to n) = H f k 0 (f n)
H f (suc k) b (split x y) = λ m. H f k 0 x m × H f k 0 y m

w : (f : ℕ → Step) (s : Step) → H f 20 9 (pass 1 s) 3 → H f 20 9 (pass 2 s) 3
w f s p = p
";
    let (status, steps) = checked(text);
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
}

/// The two calls agree, and the cases of the match that waits on their answers hold `a` and `b`.
#[test]
fn frames_on_two_equal_calls_are_compared() {
    let text = "\
abbrev g : ℕ → ℕ → L → L
g zero p xs = xs
g (suc n) p nil = nil
g (suc n) p (cons x xs) = elim (g n zero xs) as (λ _. L) [ nil ↦ cons p nil | cons c r ↦ r ]

w : (P : L → Type 0) (a b x y : ℕ) (m : L) → P (g 5 a (cons x (cons y m))) → P (g 5 b (cons x (cons y m)))
w P a b x y m h = h
";
    assert_eq!(checked(text).0, Status::Rejected);
}

/// The arguments differ, and are never read.
#[test]
fn a_failed_attempt_is_not_the_answer() {
    let text = "w : (P : L → Type 0) (a b x : ℕ) (m : L) → P (past 5 a (cons x m)) → P (past 5 b (cons x m))\nw P a b x m h = h\n";
    assert_eq!(checked(text).0, Status::Admitted);
}

/// Two functions differ in a case that never runs, where their values are equal by 2¹⁴ steps of computing.
#[test]
fn cases_with_other_code_are_not_compared() {
    let text = "\
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pw : ℕ → ℕ
pw zero = suc zero
pw (suc n) = dbl (pw n)

abbrev pw2 : ℕ → ℕ
pw2 zero = suc zero
pw2 (suc n) = let t : ℕ = pw2 n in t + t

