


































































            "w : (f g : ℕ → Act) → Ok f 12 (fork (goto 0) (goto 1)) → Ok f 11 (goto 0) × Ok {g} 11 (goto {n})\nw f g p = p\n"
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = refl\n",
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = λ _. twice 40 k + twice 40 k\n",
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 400 (cons x m)).0 → P (both 399 m).1\nw P x m h = h\n",
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 400 (cons x m)) → P (od 399 m)\nw P x m h = h\n",
            "w : (x : ℕ) (m : L) → drop 400 (cons x m) ≡ drop 399 m\nw x m = refl\n",
            "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 400 (cons x m) ≡ drop 399 o\nw x m o p = λ i. drop 399 (p i)\n",
            "w : (x : ℕ) → down 400 (suc x) ≡ down 399 (pred (suc (suc x)))\nw x = refl\n",
            "{said}"
            "{status:?} in {steps} steps: {text}"
            "{w:?}"
            .replace("CLOSE", &")".repeat(attempts));
            .replace("OPEN", &"(idn ".repeat(attempts))
            10_000,
            10_000,
            20_000,
            20_000,
            25_000,
            25_000,
            30_000,
            status == Status::Admitted && steps < most,
            w.errors.iter().all(|e| e.limit.is_none()) && !said.contains("Internal"),
            w.status == Status::Admitted && w.steps.elaboration < 5_000,
        "\
        "\
        "\
        "\
        "\
        "w : (P : L → Type 0) (a b : ℕ) → P (copies a 4) → P (cons a (copies b 3))\nw P a b h = h\n",
        "w : (P : L → Type 0) (f g : ℕ → ℕ) (x : ℕ) (m : L) → P (drop-to f 9 (cons x m)) → P (drop-to g 8 m)\nw P f g x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 9 (cons x m)).0 → P (both 8 m).0\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (drop 9 (cons x m)) → P (drop 7 m)\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 9 (cons x m)) → P (od 7 m)\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m o : L) → P (drop 9 (cons x m)) → P (drop 8 o)\nw P x m o h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (y : L) → P (staged 3 (mk 1 0) (cons x y)) → P (staged 3 (mk 0 0) (cons x y))\nw P x y h = h\n",
        "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 9 (cons x m) ≡ drop 8 m\nw x m o p = λ i. drop 8 (p i)\n",
        (
        (
        (
        (
        (
        (
        (
        (w.status, w.steps.elaboration + w.steps.kernel)
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        .leak()
        assert!(
        assert!(
        assert!(
        assert!(status == Status::Admitted && steps < 60_000, "{status:?} in {steps} steps");
        assert_eq!(checked(text).0, Status::Rejected, "{text}");
        assert_eq!(checked(text).0, Status::Rejected, "{text}");
        format!(
        let (status, steps) = checked(text);
        let (status, steps) = checked(text.leak());
        let attempts = 64;
        let c = check_file_with(&format!("{HEAD}{text}"), CheckOptions::on(stack));
        let checked = check_file_with(&format!("{HEAD}{text}"), opts);
        let opts = CheckOptions::on(stack);
        let said = format!("{:?}", w.errors);
        let text = (text.replace("DEEP", &(attempts + 4).to_string()))
        let w = c.decls.last().expect("w");
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
    // (the kernel does compare them; elaboration does not)
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
    assert_eq!(checked(text).0, Status::Admitted);
    assert_eq!(checked(text).0, Status::Admitted);
    assert_eq!(checked(text).0, Status::Admitted);
    assert_eq!(checked(text).0, Status::Admitted);
    assert_eq!(checked(text).0, Status::Rejected);
    assert_eq!(checked(with("f", 0)).0, Status::Rejected);
    assert_eq!(checked(with("g", 1)).0, Status::Rejected);
    for (text, most) in [
    for text in [
    for text in [
    for text in [
    let (status, steps) = checked(text);
    let (status, steps) = checked(with("f", 1).replace("12", "60").replace("11", "59").leak());
    let text = "\
    let text = "\
    let text = "\
    let text = "\
    let text = "\
    let text = "\
    let text = "w : (P : L → Type 0) (a b x : ℕ) (m : L) → P (past 5 a (cons x m)) → P (past 5 b (cons x m))\nw P a b x m h = h\n";
    let with = |g, n| {
    }
    }
    }
    }
    })
    });
    };
  abbrev F : ℕ → L → L
  abbrev F : ℕ → L → L
  abbrev F : ℕ → L → L
  cons : ℕ → L → L
  e
  e
  ev (suc n) (cons x xs) = od n xs
  ev (suc n) nil = nil
  ev : ℕ → L → L
  ev zero xs = xs
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ let p : (L → L) × ℕ = (F n, zero) in snd (elim (p.0 nil) as (λ _. L) [ nil ↦ g0 p.0 | cons a r ↦ g0 p.0 ]) (g p.0) | suc q ↦ elim q as (λ _. L → L) [ zero ↦ let p : (L → L) × ℕ = (F n, zero) in snd (elim (p.0 nil) as (λ _. L) [ nil ↦ g0 p.0 | cons a r ↦ g0 p.0 ]) (k2 p.0) | suc t ↦ λ x. cons y x ] ]
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ snd (g0 (F n)) (g (F n)) | suc q ↦ elim q as (λ _. L → L) [ zero ↦ snd (g0 (F n)) (k2 (F n)) | suc t ↦ λ x. cons y x ] ]
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ λ x. sn (F n m) (sn (F n m) nil) | suc q ↦ λ x. cons y x ]
  F zero = k0
  F zero = k0
  F zero = k0
  fork : Act → Act → Act
  fst : ℕ
  fst : ℕ
  goto : ℕ → Act
  let d : rx ≡ ry → x ≡ y = λ p. λ i. let a : R = p i in k i a in
  let d : rx ≡ ry → x ≡ y = λ p. λ i. let a : ℕ → R = λ _. p i in k i a in
  let e : P x → P y = λ h. h in
  let e : P x → P y = λ h. h in
  let e0 : P (k2 (λ x. x) m) → P m = λ h. h in
  let e0 : P (k2 (λ x. x) m) → P m = λ h. h in
  let e00 : P (g (λ x. x) nil) → P nil = λ h. h in
  let e00 : P (g (λ x. x) nil) → P nil = λ h. h in
  let e1 : Q (λ y. F sn g0 g k2 k0 y 2) (λ y. F sn g0 g k2 k1 y 2) → Q (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) = λ h. h in
  let e1 : Q (λ y. F sn g0 g k2 k0 y 2) (λ y. F sn g0 g k2 k1 y 2) → Q (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) = λ h. h in
  let e1 : Q (λ y. F sn k0 m y 1 nil) (λ y. F sn k1 m y 1 nil) → Q (λ y. nil) (λ y. nil) = λ h. h in
  let e3 : P (k0 m) → P (k1 m) = λ h. h in
  let e3 : P (k2 (g k0) m) → P (k2 (g k1) m) = λ h. h in
  let e3 : P (k2 (g k0) m) → P (k2 (g k1) m) = λ h. h in
  let g : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] | cons a r ↦ λ x. x ] in
  let g : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] | cons a r ↦ λ x. x ] in
  let g0 : (L → L) → L = λ k. nil in
  let g0 : (L → L) → L = λ k. nil in
  let k0 : L → L = λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] in
  let k0 : L → L = λ x. nil in
  let k0 : L → L = λ x. nil in
  let k1 : L → L = λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] in
  let k1 : L → L = λ x. nil in
  let k1 : L → L = λ x. nil in
  let k2 : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. k x | cons a r ↦ λ x. k x ] in
  let k2 : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. k x | cons a r ↦ λ x. k x ] in
  let q1 : x ≡ x = λ _. x in
  let q1 : x ≡ x = λ _. x in
  let q2 : y ≡ y = λ _. y in
  let q2 : y ≡ y = λ _. y in
  let rx : R = record { fst = x } in
  let rx : R = record { fst = x } in
  let ry : R = record { fst = y } in
  let ry : R = record { fst = y } in
  let sn : L → (L → L) → L → L = λ a b. b in
  let sn : L → (L → L) → L → L = λ a b. b in
  let sn : L → L → L = λ a b. b in
  let x : ℕ = elim m [ zero ↦ zero | suc n ↦ zero ] in
  let x : ℕ = elim m [ zero ↦ zero | suc n ↦ zero ] in
  let y : ℕ = elim m [ zero ↦ suc zero | suc n ↦ zero ] in
  let y : ℕ = elim m [ zero ↦ suc zero | suc n ↦ zero ] in
  mk : ℕ → ℕ → T
  never : C → C
  next : C → C
  nil : L
  od (suc n) (cons x xs) = ev n xs
  od (suc n) nil = nil
  od : ℕ → L → L
  od zero xs = xs
  pass : ℕ → Step → Step
  split : Step → Step → Step
  stop : C
  suc : ℕ → ℕ
  to : ℕ → Step
  zero
  zero
  zero
  zero : ℕ
",
",
",
",
",
";
";
";
";
";
";
";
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
//! Two recursive calls at closed data are compared as calls: what that buys, what it must not accept, and where it must not look.
/// A log that nothing reads differs in its oldest entry, so the comparison as calls fails late, inside an attempt on two calls of `+` or of `idn`.
/// A remembered call carries a computed hypothesis out of the scope of `y`, which its eliminator holds.
/// an argument that an earlier closure took.
/// By cases, the first two double with each unit of the number, and the others take its square, or some 60 steps a unit. The last two
/// Made again at each level, or remembered as a refusal (the third text), it would spend the attempts, and `cnt 16` would be unfolded on both sides: some 6,000,000 steps.
/// need a note that a projection inherits, and a note on a folded answer.
/// The arguments differ, and are never read.
/// The calls are types. By cases they double with each unit of the number.
/// The hypothesis is `k0`, which is older than its eliminator: the answer is remembered under `k0`, and is met again where `y` is out of scope.
/// The number, an argument, what the function holds, a projection of the answer, the function of a block, a point of a path, a hypothesis's code,
/// The same, where a projection hands the hypothesis on once it is computed.
/// The two calls agree, and the cases of the match that waits on their answers hold `a` and `b`.
/// The two types differ in an argument that is never read, so their attempt fails. Their cases are functions, and two calls in those are still compared as calls.
/// The verdict on `w`, which meets no limit and no internal error, and its steps.
/// Two functions differ in a case that never runs, where their values are equal by 2¹⁴ steps of computing.
/// Under a face a call hands back `x` or `y`, which are older than it. That says nothing of them elsewhere.
abbrev both : ℕ → L → L × L
abbrev cnt : ℕ → ℕ → ℕ
abbrev cnt : ℕ → ℕ → ℕ
abbrev cnt : ℕ → ℕ → ℕ
abbrev copies : ℕ → ℕ → L
abbrev dbl : ℕ → ℕ
abbrev down : ℕ → ℕ → ℕ
abbrev drop : ℕ → L → L
abbrev drop-to : (ℕ → ℕ) → ℕ → L → L
abbrev g : ℕ → (ℕ → R) → ℕ
abbrev g : ℕ → R → ℕ
abbrev g : ℕ → ℕ → L → L
abbrev go : ℕ → L → ℕ → L → ℕ
abbrev go : ℕ → L → ℕ → L → ℕ
abbrev go : ℕ → L → ℕ → L → ℕ
abbrev H : (ℕ → Step) → ℕ → ℕ → Step → (ℕ → Type 0)
abbrev idn : ℕ → ℕ
abbrev idn : ℕ → ℕ
abbrev idn : ℕ → ℕ
abbrev k : (i : 𝕀) (a : R) → ℕ [ i = 0 ↦ g 2 a | i = 1 ↦ g 2 a ]
abbrev k : (i : 𝕀) (a : ℕ → R) → ℕ [ i = 0 ↦ g 2 a | i = 1 ↦ g 2 a ]
abbrev kk : ℕ → ℕ → ℕ
abbrev len : L → ℕ
abbrev len : L → ℕ
abbrev len : L → ℕ
abbrev mutual
abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
abbrev one : C → L → ℕ
abbrev pad : L → L
abbrev past : ℕ → ℕ → L → L
abbrev pred : ℕ → ℕ
abbrev pw : ℕ → ℕ
abbrev pw2 : ℕ → ℕ
abbrev refl : {A : Type 0} {a : A} → a ≡ a
abbrev staged : ℕ → T → (L → L)
abbrev tower : ℕ → ℕ → ℕ → ℕ
abbrev twice : ℕ → ℕ → ℕ
abbrev two : C → L → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
both (suc n) (cons x xs) = ((both n xs).1, (both n xs).0)
both (suc n) nil = (nil, nil)
both zero xs = (xs, nil)
cnt (suc n) x = cnt n x + cnt n (suc x)
cnt (suc n) x = cnt n x + cnt n (suc x)
cnt (suc n) x = cnt n x + cnt n (suc x)
cnt zero x = x
cnt zero x = x
cnt zero x = x
const HEAD: &str = "\
copies a (suc n) = cons a (copies a n)
copies a zero = nil
data Act : Type 0 where
data C : Type 0 where
data L : Type 0 where
data Step : Type 0 where
data T : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
down (suc n) (suc a) = down n (pred (suc (suc a)))
down (suc n) zero = zero
down zero a = a
drop (suc n) (cons x xs) = drop n xs
drop (suc n) nil = nil
drop zero xs = xs
drop-to f (suc n) (cons x xs) = drop-to f n xs
drop-to f (suc n) nil = cons (f 0) nil
drop-to f zero xs = xs
fn a_call_against_its_clause_is_cheap() {
fn a_call_is_not_noted_on_a_value_older_than_itself() {
fn a_call_of_an_older_closure_is_not_noted() {
fn a_failed_attempt_is_not_the_answer() {
fn a_failure_at_types_leaves_terms_their_attempt() {
fn a_hypothesis_that_a_key_has_met_is_not_read() {
fn a_late_failure_is_the_last_on_its_path() {
fn calls_that_differ_are_told_apart() {
fn cases_with_other_code_are_not_compared() {
fn checked(text: &'static str) -> (Status, u64) {
fn frames_on_two_equal_calls_are_compared() {
fn nor_one_that_a_key_met_computed() {
fn two_types_are_compared_as_calls() {
g (suc n) a = g n a
g (suc n) a = g n a
g (suc n) p (cons x xs) = elim (g n zero xs) as (λ _. L) [ nil ↦ cons p nil | cons c r ↦ r ]
g (suc n) p nil = nil
g zero a = (a zero).fst
g zero a = a.fst
g zero p xs = xs
go (suc n) st q (cons x r) = x + go n (cons x st) q r
go (suc n) st q (cons x r) = x + go n (cons x st) q r
go (suc n) st q (cons x r) = x + go n (pad st) q r
go (suc n) st q nil = zero
go (suc n) st q nil = zero
go (suc n) st q nil = zero
go zero st q xs = cnt 16 q
go zero st q xs = cnt 16 q
go zero st q xs = q
H f (suc k) b (pass c x) = H f k c x
H f (suc k) b (split x y) = λ m. H f k 0 x m × H f k 0 y m
H f (suc k) b (to n) = H f k 0 (f n)
H f zero b x = λ m. m ≡ 0
idn x = x
idn x = x
idn x = x
infix 4 ◌≡◌
infixl 6 ◌+◌
k i a = g 2 a
k i a = g 2 a
kk a b = b
len (cons x r) = suc (len r)
len (cons x r) = suc (len r)
len (cons x r) = suc (len r)
len nil = zero
len nil = zero
len nil = zero
mod _ (sn : L → L → L) (k0 : L → L) (m : L) (y : ℕ) where
mod _ (snd : L → (L → L) → L → L) (g0 : (L → L) → L) (g k2 : (L → L) → L → L) (k0 : L → L) (y : ℕ) where
mod _ (snd : L → (L → L) → L → L) (g0 : (L → L) → L) (g k2 : (L → L) → L → L) (k0 : L → L) (y : ℕ) where
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f zero x = L
one (never c) xs = pw 14
one (next c) (cons x r) = one c r
one (next c) nil = zero
one stop xs = zero
pad t = cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (t))))))))))))))))))))))))))))))))))))))))
past (suc n) a (cons x xs) = past n a xs
past (suc n) a nil = nil
past zero a xs = xs
pred (suc n) = n
pred zero = zero
pw (suc n) = dbl (pw n)
pw zero = suc zero
pw2 (suc n) = let t : ℕ = pw2 n in t + t
pw2 zero = suc zero
record R : Type 0 where
record R : Type 0 where
refl {a = a} = λ _. a
staged (suc n) a = elim a as (λ _. L → L) [ mk d e ↦ λ b. elim b as (λ _. L) [ nil ↦ cons d nil | cons c r ↦ staged n a r ] ]
staged zero a = λ b. b
suc n + m = suc (n + m)
tower (suc n) a b = kk a (tower n a b)
tower zero a b = b
twice (suc n) (suc m) = twice n m + twice n m
twice (suc n) zero = zero
twice zero m = m
two (never c) xs = pw2 14
two (next c) (cons x r) = two c r
two (next c) nil = zero
two stop xs = zero
use antt_elab::session::{CheckOptions, Status, check_file_with};
w : (f : ℕ → Step) (s : Step) → H f 20 9 (pass 1 s) 3 → H f 20 9 (pass 2 s) 3
w : (m : ℕ) (P : ℕ → Type 0) → P (elim m [ zero ↦ zero | suc n ↦ zero ]) → P (elim m [ zero ↦ suc zero | suc n ↦ zero ])
w : (m : ℕ) (P : ℕ → Type 0) → P (elim m [ zero ↦ zero | suc n ↦ zero ]) → P (elim m [ zero ↦ suc zero | suc n ↦ zero ])
w : (P : L → Type 0) (a b x y : ℕ) (m : L) → P (g 5 a (cons x (cons y m))) → P (g 5 b (cons x (cons y m)))
w : (P : L → Type 0) (Q : (ℕ → L → L) → (ℕ → L → L) → Type 0) (m : L) → ℕ
w : (P : L → Type 0) (Q : (ℕ → L → L) → (ℕ → L → L) → Type 0) (m : L) → ℕ
w : (P : L → Type 0) (Q : (ℕ → L) → (ℕ → L) → Type 0) (m : L) → ℕ
w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P (go DEEP (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons a nil))))))))))))))))) (len m) m) → P (go DEEP (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons b nil))))))))))))))))) (idn (len m)) m)
w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P (tower DEEP (go 3 (cons a nil) (len m) m) (cnt 16 (len m))) → P (tower DEEP (go 3 (cons b nil) (idn (len m)) m) (cnt 16 (idn (len m))))
w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P OPEN(go 3 (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons a nil))))))))))))))))) (len m) m)CLOSE → P OPEN(go 3 (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons b nil))))))))))))))))) (idn (len m)) m)CLOSE
w : (P : ℕ → Type 0) (m : L) → P (one (next (next (next stop))) m) → P (two (next (next (next stop))) m)
w f s p = p
w m P =
w m P =
w P a b m h = h
w P a b m h = h
w P a b m h = h
w P a b x y m h = h
w P m h = h
w P Q m =
w P Q m =
w P Q m =
zero + m = m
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
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
