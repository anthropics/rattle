// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grind` (spec §4.13, "`grind L`"), through the built binary, over the real libraries: what it proves, what it refutes, and what it says where it does neither.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const HEAD: &str = r#"from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, ◌≤◌, ◌<◌, compare, Ordering, shift_left
from std.Path use ◌≡◌, refl, ap
from std.Logic use ◌⊎◌, inl, inr
from std.Bool use Bool, true, false, not, ◌&&◌
from std.Option use Option, none, some
from std.List use List, [], ◌∷◌, ◌++◌
from Prim.Native.Nat.Arith use arith

data Color : Type 0 where
  red : Color
  green : Color
  blue : Color

abbrev code : Color → ℕ
code red = 0
code green = 1
code blue = 2

record Pt : Type 0 where
  x : ℕ
  y : ℕ

record Below : Type 0 where
  n : ℕ
  bound : ℕ
  holds : n < bound

data Wr : Type 0 where
  wr : ℕ → Wr

data Em (A : Type 0) : Type 0 where
  e1 : Em A → Em A
  e2 : Em A → A → Em A

abbrev pick : Bool → ℕ → ℕ → ℕ
pick true a _ = a
pick false _ b = b

abbrev expN : ℕ → ℕ
expN zero = 1
expN (suc n) = expN n + expN n

abbrev evenb : ℕ → Bool
evenb zero = true
evenb (suc n) = not (evenb n)

abbrev ex : ℕ → Type 0
ex zero = ℕ
ex (suc n) = ex n × ex n

abbrev len {ℓ} : {A : Type ℓ} → List A → ℕ
len [] = 0
len (_ ∷ l) = suc (len l)

abbrev get : List ℕ → ℕ → ℕ
get [] _ = 0
get (a ∷ _) zero = a
get (_ ∷ l) (suc i) = get l i

abbrev All : (ℕ → Type 0) → List ℕ → Type 0
All P [] = Unit {0}
All P (a ∷ l) = P a × All P l

abbrev most : List ℕ → ℕ
most [] = 0
most (a ∷ l) = a + most l

all-below : (k : ℕ) (l : List ℕ) → most l < k → All (λ a. a < k) l
all-below k [] h = tt
all-below k (a ∷ l) h = (omega arith, all-below k l (omega arith))

record Inv (U : ℕ → ℕ → Type 0) (m : ℕ) : Type 0 where
  live : ((k : ℕ) × U m k) → ⊥
  also : ((k : ℕ) × (k < m) × U m k) → ⊥
  back : (k : ℕ) → U m k → U (suc m) k
  tip : (k : ℕ) → U (suc m) k → U m k

record Both (U : ℕ → ℕ → Type 0) (m : ℕ) : Type 0 where
  inv : Inv U m
  more : Inv U (suc m) × (m ≤ 9)

record Least (g : ℕ → ℕ) (x : ℕ) : Type 0 where
  at : g x ≡ 0
  below : (k : ℕ) → g x ≤ k

abbrev Tower : (ℕ → ℕ) → ℕ → Type 0
Tower h zero = h 0 ≡ 0
Tower h (suc n) = Tower h n × Tower h n

record Grows (h : ℕ → ℕ) : Type 0 where
  step : (n : ℕ) → h (suc n) ≡ h n + 2
  first : h 0 ≤ h 1

abbrev either : {A : Type 0} → Bool → A → A → A
either true a _ = a
either false _ b = b

abbrev isLeft : {A B : Type 0} → A ⊎ B → Bool
isLeft (inl _) = true
isLeft (inr _) = false

abbrev isLe : Ordering → Bool
isLe Ordering.lt = true
isLe Ordering.eq = true
isLe Ordering.gt = false

abbrev leb : ℕ → ℕ → Bool
leb a b = isLe (compare a b)

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Row (A : Type 0) : ℕ → Type 0 where
  end : Row A 0
  more : {n : ℕ} → A → Row A n → Row A (suc n)

abbrev Far : Type 0
Far = Option (Option (Option (Option (Option ℕ))))

abbrev far : ℕ → Bool ⊎ Far
far e = inr (some (some (some (some (some e)))))

abbrev flags : List Bool
flags = []

abbrev each : (ℕ → ℕ) → List ℕ → List ℕ
each f [] = []
each f (a ∷ l) = f a ∷ each f l

abbrev put {ℓ} : {A : Type ℓ} → List A → ℕ → A → List A
put [] _ _ = []
put (_ ∷ l) zero a = a ∷ l
put (b ∷ l) (suc i) a = b ∷ put l i a

len-put {ℓ} : (A : Type ℓ) (l : List A) (i : ℕ) (a : A) → len (put l i a) ≡ len l
len-put A [] i a = refl
len-put A (b ∷ l) zero a = refl
len-put A (b ∷ l) (suc i) a = ap suc (len-put A l i a)

get-same : (l : List ℕ) (i j a : ℕ) → j ≡ i → i < len l → get (put l i a) j ≡ a
get-same [] i j a e p = absurd (omega arith)
get-same (b ∷ l) zero zero a e p = refl
get-same (b ∷ l) zero (suc j) a e p = absurd (omega arith)
get-same (b ∷ l) (suc i) zero a e p = absurd (omega arith)
get-same (b ∷ l) (suc i) (suc j) a e p = get-same l i j a (omega arith) (omega arith)

get-other : (l : List ℕ) (i j a : ℕ) → (j ≡ i → ⊥) → get (put l i a) j ≡ get l j
get-other [] i j a n = refl
get-other (b ∷ l) zero zero a n = absurd (n refl)
get-other (b ∷ l) zero (suc j) a n = refl
get-other (b ∷ l) (suc i) zero a n = refl
get-other (b ∷ l) (suc i) (suc j) a n = get-other l i j a (λ e. n (ap suc e))

size {ℓ} : {A : Type ℓ} → List A → ℕ
size l = len l

size-cons {ℓ} : {A : Type ℓ} (a : A) (l : List A) → size (a ∷ l) ≡ size l + 1
unfolding size
size-cons a l = omega arith

ruleset lists = (arith, len-put, get-same, get-other, size-cons)

sealed : ℕ → ℕ
sealed n = n

"#;

/// What `antt report` says of each declaration of a file with `HEAD` and `text`: its status, and its first error's code and words.
fn report(tag: &str, text: &str) -> BTreeMap<String, (String, String, String)> {
    let out = run(tag, &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let text = |v: &serde_json::Value| {
        let words = v.as_str().unwrap_or("").split_whitespace();
        words.collect::<Vec<_>>().join(" ")
    };
    let declarations = doc["declarations"].as_array().expect("declarations");
    let of = |d: &serde_json::Value| {
        let first = &d["errors"][0];
        let said = (
            text(&d["status"]),
            text(&first["matter"]["code"]),
            text(&first["message"]),
        );
        (text(&d["name"]), said)
    };
    declarations.iter().map(of).collect()
}

/// The kernel's steps for each declaration that is admitted.
fn kernel_steps(tag: &str, text: &str) -> BTreeMap<String, u64> {
    steps_of("kernel", tag, text)
}

fn steps_of(whose: &str, tag: &str, text: &str) -> BTreeMap<String, u64> {
    let out = run(tag, &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let declarations = doc["declarations"].as_array().expect("declarations");
    let admitted = declarations.iter().filter(|d| d["status"] == "admitted");
    let of = |d: &serde_json::Value| {
        let name = d["name"].as_str().expect("a name").to_string();
        (name, d["steps"][whose].as_u64().expect("steps"))
    };
    admitted.map(of).collect()
}

/// `antt report Lib.antt` in a project of these files, with the cache's notes on stderr.
fn run(tag: &str, files: &[(&str, &str)]) -> std::process::Output {
    run_as("report", tag, files)
}

fn run_as(command: &str, tag: &str, files: &[(&str, &str)]) -> std::process::Output {
    run_with(&[command], tag, files)
}

fn run_with(words: &[&str], tag: &str, files: &[(&str, &str)]) -> std::process::Output {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let dir = tmp.join(format!("grind-{tag}-{}", common::unique()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let at = |p: &str| root.join(p).display().to_string();
    let project = format!(
        r#"{{ "name": "scratch", "src": ".", "native-extensions": ["nat"],
  "mounts": {{ "native": "{}", "std": "{}" }} }}"#,
        at("lib/native"),
        at("lib"),
    );
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    // (one cache for the whole test program: the libraries are elaborated once)
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            tmp.join(format!("grind-cache-{}", std::process::id())),
        )
        .env("ANTT_CACHE_DEBUG", "1")
        .args(words)
        .arg(dir.join("Lib.antt"))
        .output()
        .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// Each goal as a declaration `g0`, `g1`, … that `grind list` is to prove: the goal, with its status, code and words.
fn each<'a>(tag: &str, list: &str, goals: &[&'a str]) -> Vec<(&'a str, (String, String, String))> {
    let text: String = (goals.iter().enumerate())
        .map(|(i, goal)| format!("g{i} : {goal}\ng{i} = grind {list}\n\n"))
        .collect();
    let said = report(tag, &text);
    let of = |(i, goal): (usize, &&'a str)| match said.get(&format!("g{i}")) {
        Some(said) => (*goal, said.clone()),
        None => panic!("no report for {goal}: {said:?}"),
    };
    goals.iter().enumerate().map(of).collect()
}

fn proves(tag: &str, list: &str, goals: &[&str]) {
    for (goal, (status, _, words)) in each(tag, list, goals) {
        assert_eq!(status, "admitted", "{goal}: {words}");
    }
}

#[test]
fn goals_of_numbers_are_proved() {
    proves(
        "numbers",
        "arith",
        &[
            "(a b : ℕ) → a < b → a + 1 ≤ b",
            "(a b c : ℕ) → a ≤ b → b < c → a - c ≡ 0",
            "(a : ℕ) → 2 * (a / 2) + a % 2 ≡ a",
            "(a b : ℕ) → 3 * a ≡ 3 * b + 1 → ⊥",
            "(a b : ℕ) → (a ≡ b → ⊥) → a ≤ b → a < b",
            "(a : ℕ) → a < 18446744073709551616 → a + 1 ≤ 18446744073709551616",
        ],
    );
}

/// A power or a shift with a long result is left as it is.
#[test]
fn long_powers_do_not_use_up_the_steps() {
    proves(
        "long-powers",
        "arith",
        &[
            "(a k : ℕ) → k ≡ 10000000 → a < 2 ^ k → a ≤ 2 ^ k",
            "(a k : ℕ) → k ≡ 8388608 → a < shift_left 1 k → a ≤ shift_left 1 k",
        ],
    );
}

/// A closed power inside an open term is paid once, wherever it stands.
#[test]
fn a_closed_power_in_an_open_term_is_paid_once() {
    proves(
        "closed-powers",
        "arith",
        &[
            "(a b : ℕ) → 3 ^ 80000 % 7 + a ≤ b → a ≤ b",
            "(a b : ℕ) → a + 3 ^ 80000 % 7 ≤ b → a ≤ b",
            "(a b c : ℕ) → 3 ^ 100000 % 7 + a + c ≤ b → a ≤ b",
        ],
    );
}

/// A refusal shows a stuck call as the call, also where the function takes a tuple apart, or applies one of its arguments to fields of what it matched.
#[test]
fn a_call_whose_argument_is_applied_to_fields_is_shown_as_the_call() {
    let text = "abbrev find : {K : Type 0} → (K → Bool) → List (K × ℕ) → ℕ
find t [] = 0
find t (e ∷ es) = pick (t e.0) e.1 (find t es)

abbrev both : {K : Type 0} → (K → ℕ → Bool) → List (K × ℕ) → ℕ
both t [] = 0
both t ((k, v) ∷ es) = pick (t k v) v (both t es)

same : ℕ → ℕ → Bool
same a b = true

named : (a : ℕ) (l : List (ℕ × ℕ)) → find (same a) l + 1 ≡ 1
named a l = grind arith

variable : (f : ℕ → ℕ → Bool) (a : ℕ) (l : List (ℕ × ℕ)) → find (f a) l + 1 ≡ 1
variable f a l = grind arith

inside : (a : ℕ) (l : List (Pt × ℕ)) → find (λ k. same k.y a) l + 1 ≡ 1
inside a l = grind arith

two : (l : List (ℕ × ℕ)) → both (λ k v. same v k) l + 1 ≡ 1
two l = grind arith

abbrev total : List (ℕ × ℕ) → ℕ
total [] = 0
total ((k, v) ∷ es) = v + total es

tuple : (l : List (ℕ × ℕ)) → total l + 1 ≡ sealed 1
tuple l = grind arith

whole : (xs ys : List ℕ) (n : ℕ) → len xs ≤ n → len (xs ++ ys) ≤ n + len ys
whole xs ys n = grind arith

hole : (a : ℕ) (l : List (ℕ × ℕ)) → find (λ k. same k a) l ≡ 1
hole a l = refl
";
    let said = report("fields", text);
    for name in ["named", "variable", "inside", "two", "tuple"] {
        let (status, _, words) = &said[name];
        assert!(
            status != "admitted" && words.contains("did not look into"),
            "{words}"
        );
        assert!(!words.contains("elim "), "{name}: {words}");
    }
    let words = &said["whole"].2;
    assert!(words.contains("`xs ++ ys`"), "{words}");
    // (a call that stands written keeps its own words)
    let words = &said["hole"].2;
    assert!(!words.contains("λ x. same"), "{words}");
}

/// Two functions that are compared in vain take no more than their share of the steps, so some are left for the next case.
#[test]
fn functions_that_are_compared_in_vain_leave_steps_for_the_next_case() {
    let said = report(
        "compared-in-vain",
        "data Two : Type 0 where
  first second : Two

abbrev choose : Two → ℕ → ℕ → ℕ
choose first a b = a
choose second a b = b

abbrev over : {A B : Type 0} → (A → B) → List A → List B
over f [] = []
over f (x ∷ xs) = f x ∷ over f xs

over-over : {A B C : Type 0} (f : B → C) (g : A → B) (l : List A) → over f (over g l) ≡ over (λ x. f (g x)) l
over-over f g [] = refl
over-over f g (a ∷ l) = ap (◌∷◌ (f (g a))) (over-over f g l)

named : (c : Two) (l : List ℕ) (g : ℕ → ℕ) (a b : ℕ) (P : List ℕ → Type 0) (e : a ≡ b) → P (over (λ x. choose c (g x) b) (b ∷ l)) → P (over (λ z. choose c z a) (over g (a ∷ l)))
named c l g a b P e h = grind over-over

bound : (c : Two) (l : List ℕ) (g : ℕ → ℕ) (a b : ℕ) (P : List ℕ → Type 0) (e : a ≡ b) → P (over (λ x. choose c (g x) b) (b ∷ l)) → P (over (λ z. choose c z a) (over g (a ∷ l)))
bound = grind over-over
",
    );
    for name in ["named", "bound"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// A part that wants further means and a part that wants a truncation opened are proved in either order.
#[test]
fn a_look_for_further_means_leaves_the_look_with_proofs() {
    proves(
        "look-and-truncation",
        "arith",
        &[
            "(a k b c : ℕ) → ∥ b < c ∥₁ → (a ^ suc k ≡ a * a ^ k) × (b ≤ c)",
            "(a k b c : ℕ) → ∥ b < c ∥₁ → (b ≤ c) × (a ^ suc k ≡ a * a ^ k)",
        ],
    );
}

#[test]
fn equations_and_numbers_share_what_they_find() {
    proves(
        "equations",
        "arith",
        &[
            "(f : ℕ → ℕ) (a b : ℕ) → a ≤ b → b ≤ a → f a ≡ f b",
            "(f : ℕ → ℕ) (a b : ℕ) → f a < f b → a ≡ b → ⊥",
            "(f : ℕ → ℕ → ℕ) (a b : ℕ) → a + 1 ≡ b → f (a + 1) a ≡ f b (b - 1)",
            "(P : ℕ → Type 0) (a b : ℕ) → a ≤ b → b ≤ a → P a → P b",
            "(F : ℕ → ℕ → ℕ) (f g h : ℕ → ℕ) (b d : ℕ) → ((y z : ℕ) → F (suc (f y)) (g z) ≤ 7) → ((x : ℕ) → h x ≡ f x) → h b ≡ 2 → F 3 (g d) ≤ 9",
            "(A B : Type 0) (h : (X : Type 0) → X) → A ≡ B → len (h (List A)) ≡ len (h (List B))",
            "(X : Type 0) (f : X → X) (a : X) → f (f (f a)) ≡ a → f (f a) ≡ a → f a ≡ a",
        ],
    );
}

/// More steps do not help a search in which a computation nests too deep, so the refusal does not speak of them. It names the function, and its advice serves.
#[test]
fn a_search_that_nests_too_deep_says_so() {
    let said = report(
        "nests-too-deep",
        "abbrev tri : ℕ → ℕ
tri zero = 0
tri (suc n) = suc n + tri n

with_lemmas : (m : ℕ) → tri 900000 ≡ m → 5 ≤ m
with_lemmas m h = grind steps 10000000

facts_alone : (m : ℕ) → tri 900000 ≡ m → 5 ≤ m
facts_alone m h = grind_qf

beside : (m l : ℕ) → tri 900000 ≡ m → m < l → 2 < l
beside m l e h = grind arith

idle : (m l : ℕ) → tri 900000 ≡ m → 3 < l → 2 < l
idle m l e h = grind arith

shut : ℕ → ℕ
shut zero = 0
shut (suc n) = suc n + shut n

advised : (m l : ℕ) → shut 900000 ≡ m → 3 < l → 2 < l
advised m l e h = grind arith

abbrev outer : ℕ → ℕ
outer n = go n
  where
    go : ℕ → ℕ
    go zero = 0
    go (suc k) = suc k + go k

helper : (m l : ℕ) → outer 900000 ≡ m → m < l → 2 < l
helper m l e h = grind arith

sec : ℕ → ℕ → ℕ
sec a zero = a
sec a (suc n) = suc n + sec a n

opened : (z m : ℕ) → sec z 900000 ≡ m → 5 ≤ m
unfolding sec
opened z m h = grind_qf
",
    );
    for name in ["with_lemmas", "facts_alone", "beside"] {
        let (_, code, words) = &said[name];
        assert_eq!(code, "grind-count-met", "{name}: {words}");
        assert!(
            words.contains("depth in what it computes, in `tri`"),
            "{words}"
        );
        assert!(words.contains("take `abbrev` off `tri`"), "{words}");
        assert!(!words.contains("steps n"), "{name}: {words}");
    }
    assert_eq!(said["advised"].0, "admitted", "{:?}", said["advised"]);
    assert_eq!(said["idle"].0, "admitted", "{:?}", said["idle"]);
    assert!(
        !said["opened"].2.contains("`abbrev` off"),
        "{:?}",
        said["opened"]
    );
    assert!(
        said["helper"].2.contains("computes (no option"),
        "{:?}",
        said["helper"]
    );
}

#[test]
fn a_lemmas_levels_are_those_that_its_arguments_types_show() {
    let said = report(
        "levels-shown",
        "data F {ℓ} : Type (ℓ + 1) where
  emp : F
  pure : Type ℓ → F

axiom weight {ℓ} : F {ℓ} → ℕ

axiom weight-le {ℓ} : (P : F {ℓ}) → weight P ≤ 1

by_a_data_type {κ μ} : (P : F {κ}) (Q : F {μ + 1}) → weight P + weight Q ≤ 2
by_a_data_type P Q = grind (arith, weight-le)

axiom weight-at {ℓ} : (n : ℕ) (P : F {ℓ}) → weight P ≤ n + 1

left_open {κ} : (P : F {κ}) → weight P ≤ 2
left_open P = grind (arith, weight-at 1)

advised {κ} : weight {κ} emp ≤ 0
advised = grind (arith, weight-at 1)

data Fm {ℓ} : Type (ℓ + 1) where
  top : Fm
  and : Fm → Fm → Fm
  some-of : (A : Type ℓ) → (A → Fm) → Fm

abbrev big : ℕ → Fm {0}
big zero = top
big (suc n) = and (big n) (some-of ℕ (λ m. big n))

axiom sz {ℓ} : Fm {ℓ} → ℕ

axiom sz-le {ℓ} : (P : Fm {ℓ}) → sz P ≤ 7

a_value_is_not_read : sz (big 40) ≤ 7
a_value_is_not_read = grind (arith, sz-le)

abbrev Every {α π} : {X : Type α} → (X → Type π) → List X → Type π
Every P [] = Unit {π}
Every P (x ∷ l) = P x × Every P l

axiom every-++ {α π} : {X : Type α} (P : X → Type π) (l m : List X) → Every P l → Every P m → Every P (l ++ m)

by_a_family : (P : ℕ → Type 1) (l m : List ℕ) → Every P l → Every P m → Every P (l ++ (m ++ l))
by_a_family P l m p q = grind (arith, every-++)

by_a_lambda {κ} : (R : ℕ → ℕ → Type κ) (l m : List ℕ) → Every (λ x. R x 3) l → Every (λ x. R x 3) m → Every (λ x. R x 3) (l ++ m)
by_a_lambda R l m p q = grind (arith, every-++)

by_a_name : (P : ℕ → Type 1) (s t : List (List ℕ)) → Every (Every P) s → Every (Every P) t → Every (Every P) (s ++ t)
by_a_name P s t p q = grind (arith, every-++)

axiom count {α π} : {X : Type α} → (X → Type π) → List X → ℕ

axiom count-le {α π} : {X : Type α} (P : X → Type π) (l : List X) → count P l ≤ 1

one_lambda : (l : List (Type 0)) (m : List (Type 1)) → count (λ T. T) m + count (λ T. T) l ≤ 2
one_lambda l m = grind (arith, count-le)

abbrev Fam : ℕ → Type 1
Fam zero = Type 0
Fam (suc _) = Type 0

axiom K {π} : {X : Type 1} → (X → Type π) → ℕ

axiom size-K {π} : {X : Type 1} (l : List X) (P : X → Type π) → size l ≤ K P

over_another_type : (l : List ((n : ℕ) → Fam n)) → ((n : ℕ) → Fam n) ≡ (Bool → Type 0) → size l ≤ K {X = Bool → Type 0} (λ f. f true)
over_another_type l e = grind (arith, size-K)

axiom tag {ℓ} : List (Type ℓ) → ℕ

axiom light {ℓ} : (P : F {ℓ}) (l : List (Type ℓ)) → len l ≡ 1 → weight P + tag l ≤ tag l

at_one_level {κ} : (P : F {κ}) (R : F {0}) → tag ((ℕ → ℕ) ∷ []) ≡ 5 → weight P ≤ weight R → weight P ≤ 0
at_one_level P R e h = grind (arith, light)

abbrev Steps {p s} : Type 0 → Type ((p ⊔ s) + 1)
Steps A = record { pre : A → Type p; step : A → A → Type s }

axiom Good {p s} : {A : Type 0} → Steps {p, s} A → A → Type 0

axiom next {p s} : {A : Type 0} (g : Steps {p, s} A) (a b : A) → g.step a b → Good g a → Good g b

by_fields {κ} : {A : Type 0} (g : Steps {κ, 1} A) (a b : A) → g.step a b → Good g a → Good g b
by_fields g a b s h = grind (arith, next)

axiom cost {p s} : {A : Type 0} → Steps {p, s} A → ℕ

axiom cost-le {p s} : {A : Type 0} (g : Steps {p, s} A) → cost g ≤ 1

by_a_record {κ} : (P : ℕ → Type κ) → cost (record { pre = P; step = λ x y. P x × Type 0 }) ≤ 2
by_a_record P = grind (arith, cost-le)

axiom Held {ℓ} : Type ℓ → Type 0

axiom held {ℓ} : (M : Type (ℓ + 1)) → Held M

one_below {κ} : Held (F {κ})
one_below = grind (arith, held)

too_low : Held ℕ
too_low = grind (arith, held)

axiom at {ℓ} : {A : Type ℓ} → List A → ℕ → A

axiom at-++ {ℓ} : {A : Type ℓ} (l m : List A) (n i : ℕ) → size l ≡ n → n ≤ i → at (l ++ m) i ≡ at m (i - n)

by_an_equation : (A : Type 1) (l m : List A) (i : ℕ) → size l ≤ i → at (l ++ m) i ≡ at m (i - size l)
by_an_equation A l m i h = grind (arith, at-++)

record Sized {ℓ} (A : Type ℓ) : Type ℓ where
  unit : A

axiom measure {ℓ} : {A : Type ℓ} → A → ℕ

axiom measure-le {ℓ} : {A : Type ℓ} ⦃s : Sized A⦄ (a : A) → measure a ≤ measure s.unit

looked_up : (A : Type 1) ⦃s : Sized A⦄ (a : A) → ((t : Sized A) → measure t.unit ≤ 3) → measure a ≤ 3
looked_up A a h = grind (arith, measure-le)

abbrev slow : ℕ → ℕ → ℕ
slow zero a = a
slow (suc n) a = slow n (a * a % 1000003 + n)

axiom Q : ℕ → ℕ → Type 0

axiom slowly {ℓ} : (P : F {ℓ}) → ((k : ℕ) → Q (slow 3000000 7) k) → weight P ≤ 1

bounded {κ} : (P : F {κ}) → ((k : ℕ) → Q (slow 3000000 7) k) → weight P ≤ 2
bounded P h = grind (arith, slowly)
",
    );
    let proved = "by_a_data_type left_open a_value_is_not_read by_a_family by_a_lambda by_a_name one_lambda at_one_level by_fields by_a_record one_below by_an_equation looked_up bounded";
    for name in proved.split(' ') {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert!(
        said["too_low"].1.starts_with("grind-"),
        "{}",
        said["too_low"].2
    );
    let words =
        "`weight-at 1` leaves a level open, which is 0 unless a matching term shows the level";
    assert!(said["advised"].2.contains(words), "{}", said["advised"].2);
    // (either answer passes: the λ is over another type than the list's, and must only not be run on the list's terms)
    let other = &said["over_another_type"];
    assert!(
        other.0 == "admitted" || other.1.starts_with("grind-"),
        "{}",
        other.2
    );
}

#[test]
fn a_lemmas_levels_are_those_of_the_call_that_it_fits() {
    let said = report(
        "levels-called",
        "data F {ℓ} : Type (ℓ + 1) where
  emp : F
  pure : Type ℓ → F
  and : F → F → F

axiom weight {ℓ} : F {ℓ} → ℕ

axiom weight-le {ℓ} : (P : F {ℓ}) → weight P ≤ 1

a_value {κ} : (A : Type κ) → weight (pure A) ≤ 2
a_value A = grind (arith, weight-le)

two_levels {κ} : weight {κ} emp + weight {0} emp ≤ 2
two_levels = grind (arith, weight-le)

by_search {κ} : (A : Type κ) → weight (pure A) ≤ 2
by_search A = search (arith, weight-le)

axiom both {a b} : (P : F {a}) (Q : F {b}) → weight P + weight Q ≤ 1

each_its_own {κ} : weight {κ + 1} emp + weight {κ} emp ≤ 1
each_its_own = grind (arith, both)

axiom Ok {ℓ} : F {ℓ} → Type ℓ

axiom ok-emp {ℓ} : Ok {ℓ} emp

axiom ok-and {ℓ} : (P Q : F {ℓ}) → Ok P → Ok Q → Ok (and P Q)

no_variable {κ} : Ok {κ} (and emp emp)
no_variable = grind (arith, ok-emp, ok-and)

axiom cap {ℓ} : ℕ

axiom small {ℓ} : Ok {ℓ} emp → cap {ℓ} ≤ 7

a_premise {κ} : Ok {κ} emp → cap {κ} ≤ 8
a_premise h = grind (arith, small)

axiom up {ℓ} : cap {ℓ} ≤ cap {ℓ + 1}

two_up {κ} : cap {κ} ≤ cap {κ + 2}
two_up = grind (arith, up)

axiom up-by {ℓ} : (n : ℕ) × (cap {ℓ} + n ≤ cap {ℓ + 1})

ends {κ} : cap {κ} ≤ 3
ends = grind (arith, up, up-by)

axiom at {ℓ} : ℕ → ℕ

axiom at-both {ℓ} : (n : ℕ) → at {ℓ + 1} n + at {ℓ} n ≤ 5

no_level_fits : (n : ℕ) → at {0} n ≤ 5
no_level_fits n = grind (arith, at-both)

axiom at-up {ℓ} : ⦃p : Pt⦄ (n : ℕ) → at {ℓ} n ≤ at {ℓ + 1} n + p.x

read_anew : ⦃p : Pt⦄ (a : ℕ) → ((n : ℕ) → at {0} n ≤ n) → at {0} a ≤ a
read_anew a h = grind (arith, at-up)

axiom R {ℓ} : ℕ → ℕ → Type ℓ

axiom trans {ℓ} : (a b c : ℕ) → R {ℓ} a b → R {ℓ} b c → R {ℓ} a c

one_level {κ} : (a b c d e f g h i : ℕ) → R {κ} a b → R {0} a b → R {0} b c → R {0} c d → R {0} d e → R {0} e f → R {0} f g → R {0} g h → R {0} h i → R {0} a i
one_level a b c d e f g h i p q r s t u v w x = grind (arith, trans)

data G {ℓ} : Type (ℓ + 1) where
  yes : G
  under : ℕ → ℕ → G
  any : Type ℓ → G
  two : G → G → G

abbrev holds {ℓ} : G {ℓ} → Type 0
holds yes = Unit {0}
holds (under a b) = a < b
holds (any _) = Unit {0}
holds (two P Q) = holds P × holds Q

abbrev every {ℓ} : Bool → List ℕ → G {ℓ}
every b [] = yes
every b (a ∷ l) = two (under a (pick b 5 9)) (every b l)

axiom got {ℓ} : (b : Bool) (l : List ℕ) (i : ℕ) → holds {ℓ} (every b l) → get l i ≤ 9

a_stuck_match {κ} : (b : Bool) (l : List ℕ) (i : ℕ) → holds {κ} (every b l) → get l i < 10
a_stuck_match b l i h = grind got

axiom turned : List ℕ → List ℕ

at_a_call {κ} : (b : Bool) (l : List ℕ) (i : ℕ) → holds {κ + 1} (every b (turned l)) → get (turned l) i < 10
at_a_call b l i h = search (arith, got)

axiom got-turned {ℓ} : (b : Bool) (l : List ℕ) → holds {ℓ} (every b (turned l)) → get l 0 ≤ 9

over_a_call {κ} : (b : Bool) (l : List ℕ) → holds {κ} (every b (turned l)) → get l 0 < 10
over_a_call b l h = grind got-turned

axiom got-true {ℓ} : (l : List ℕ) (i : ℕ) → holds {ℓ} (every true l) → get l i ≤ 5

no_key {κ} : (l : List ℕ) (i : ℕ) → holds {κ} (every true l) → get l i < 6
no_key l i h = grind got-true

axiom got-ok {ℓ} : (l : List ℕ) → Ok {ℓ} emp → get (turned l) 0 ≤ 5

no_variable_in_it {κ} : (l : List ℕ) → Ok {κ} emp → get (turned l) 0 < 6
no_variable_in_it l h = grind got-ok

abbrev T {ℓ} : ℕ → Type 0
T n = holds {ℓ} (every true (turned (n ∷ [])))

axiom down {ℓ} : (n : ℕ) → T {ℓ + 1} n → T {ℓ} n

axiom low : (n : ℕ) → T {0} n → n ≤ 3

also_at_0 : (a : ℕ) → T {1} a → a ≤ 3
also_at_0 a h = grind (down, low)
",
    );
    for name in "a_value two_levels by_search each_its_own no_variable a_premise two_up no_level_fits read_anew one_level a_stuck_match at_a_call over_a_call no_key no_variable_in_it also_at_0"
        .split(' ')
    {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(
        said["ends"].1, "grind-not-looked-into",
        "{}",
        said["ends"].2
    );
}

#[test]
fn two_heads_at_two_levels_each_fit_by_themselves() {
    let said = report(
        "heads-kept",
        "axiom f {ℓ} : ℕ → ℕ

axiom k {ℓ} : ℕ → ℕ

axiom g : ℕ → ℕ

axiom lem {ℓ} : (x y : ℕ) → f {ℓ} x ≡ k {ℓ} (g y)

t : (a b : ℕ) → f {2} ≡ f {1} → f {1} a ≡ 7 → f {2} a ≡ 7 → k {1} (g b) ≡ 7
t a b q e r = grind lem
",
    );
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

/// A nest of 70 sums is too deep to be read, and that is told, though it was met in a try.
#[test]
fn a_statement_that_is_too_deep_is_told() {
    let nest = (0..70).rfold("n ≡ 70".to_string(), |rest, k| {
        format!("(n ≡ {k}) ⊎ ({rest})")
    });
    let text = format!(
        "t : (n : ℕ) → {nest} → ((a : ℕ) → a ≡ n → a ≤ 70) × (n ≤ 70)\nt n h = grind arith\n"
    );
    let said = report("deep", &text);
    assert!(
        said["t"].2.contains("nests over 64 deep"),
        "{}",
        said["t"].2
    );
}

/// Each link of the chain is an instance at what the one before has brought.
#[test]
fn a_law_that_regroups_is_followed_along_a_chain() {
    let each = |it: &dyn Fn(u32) -> String| Vec::from_iter((0..40).map(it)).join(" ");
    let whole = (0..39).rfold("c39".to_string(), |rest, k| format!("op c{k} ({rest})"));
    let said = report(
        "regroup",
        &format!(
            "axiom op : ℕ → ℕ → ℕ\n\naxiom assoc : (a b c : ℕ) → op (op a b) c ≡ op a (op b c)\n
t : ({} {} o40 : ℕ) {} → o40 ≡ op o0 ({whole})\nt = grind assoc\n",
            each(&|k| format!("c{k}")),
            each(&|k| format!("o{k}")),
            each(&|k| format!("→ o{} ≡ op o{k} c{k}", k + 1)),
        ),
    );
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_level_that_is_named_in_joins_alone_is_tried() {
    let said = report(
        "levels-joined",
        "record As {a b} (M : Type a) : Type (a ⊔ (b + 1)) where
  holds : M → Type b

axiom weight {ℓ h} : {M : Type ℓ} → As {ℓ, ℓ ⊔ h} M → ℕ

axiom weight-le {ℓ h} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ h} M) → weight {ℓ, ℓ ⊔ h} P ≤ 3

axiom Ent {ℓ h k} : {M : Type ℓ} → As {ℓ, h} M → As {ℓ, k} M → Type (ℓ ⊔ h ⊔ k)

axiom via {ℓ h k j} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ h} M) (Q : As {ℓ, ℓ ⊔ k} M) (R : As {ℓ, ℓ ⊔ j} M) → Ent P Q → Ent Q R → Ent P R

axiom ent-prop {ℓ h k} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ h} M) (Q : As {ℓ, ℓ ⊔ k} M) → IsProp (Ent P Q)

axiom F {ℓ h} : {M : Type ℓ} → As {ℓ, h} M → As {ℓ, h} M

axiom F-id {ℓ h} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ h} M) → F P ≡ P

mod _ {κ} {M : Type κ} (P R : As {κ, κ} M) (Q S T : As {κ, κ + 1} M) where
  by_omega : weight {κ, κ} P + weight {κ, κ + 1} Q ≤ 6
  by_omega = omega (arith, weight-le)

  by_grind : weight {κ, κ} P + weight {κ, κ + 1} Q ≤ 6
  by_grind = grind (arith, weight-le)

  by_search : Ent P Q → Ent Q R → Ent P R
  by_search p q = search via

  by_grw : Ent Q S → Ent S T → Ent Q T
  by_grw p q = grw (p, via) q

  by_hlevel : IsProp (Ent P Q)
  by_hlevel = hlevel ent-prop

  by_simp : F (F Q) ≡ Q
  by_simp = simp F-id

axiom size' {h} : ℕ

axiom named-alone {ℓ h} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ h} M) → weight {ℓ, h} P ≤ size' {h}

stays_at_0 {κ} : {M : Type κ} (P : As {κ, κ} M) → weight {κ, 0} P ≤ size' {0}
stays_at_0 P = grind (arith, named-alone)

axiom two {ℓ m h} : {M : Type ℓ} {N : Type m} (P : As {ℓ, ℓ ⊔ h} M) (Q : As {m, m ⊔ h} N) → Ent P P → Ent Q Q

in_two_joins {κ} : {M : Type κ} {N : Type 0} (P : As {κ, κ} M) (Q : As {0, 0} N) → Ent P P → Ent Q Q
in_two_joins P Q p = grind (arith, two)

axiom both {ℓ m h} : {M : Type ℓ} {N : Type m} (P : As {ℓ, ℓ ⊔ h} M) (Q : As {m, m ⊔ h} N) → weight {ℓ, ℓ ⊔ h} P + weight {m, m ⊔ h} Q ≡ 0

by_the_second : (M : Type 3) (N : Type 0) (P : As {3, 3} M) (Q : As {0, 2} N) → weight {3, 3} P + weight {0, 2} Q ≡ 0
by_the_second M N P Q = simp both

axiom F-up {ℓ h} : {M : Type ℓ} (P : As {ℓ, ℓ ⊔ (h + 1)} M) → F P ≡ P

one_up {κ μ} : (M : Type κ) (P : As {κ, κ ⊔ (μ + 1)} M) → F (F P) ≡ P
one_up M P = simp F-up

axiom W {a b} : Type a → ℕ

axiom to-b {a b} : (A : Type a) → W {a, a ⊔ b} A ≡ size' {b}

axiom to-0 {a} : (A : Type a) → W {a, a} A ≡ size' {0}

stays_idle {κ} : (A : Type κ) → W {κ, κ} A ≡ size' {0}
stays_idle A = simp (to-b, to-0)

axiom Over {a b} : Type a → (ℕ → ℕ) → Type 0

axiom At {b} : Type 0

axiom over {a b} : (A : Type a) (g : ℕ → ℕ) → At {b} → Over {a, a ⊔ b} A (λ y. g y + 1)

under_binders {κ} : (A : Type κ) (g : ℕ → ℕ) → At {κ} → Over {κ, κ} A (λ y. g y + 1)
under_binders A g r = search over

too_low : (M : Type 1) (P : As {1, 0} M) → F P ≡ P
too_low M P = search F-id
",
    );
    for name in
        "by_omega by_grind by_search by_grw by_hlevel by_simp stays_at_0 in_two_joins by_the_second one_up stays_idle under_binders".split(' ')
    {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(
        said["too_low"].1, "search-no-proof",
        "{}",
        said["too_low"].2
    );
}

#[test]
fn goals_of_data_and_records_are_proved() {
    proves(
        "data",
        "arith",
        &[
            "(c : Color) → code c < 3",
            "(c d : Color) → code c ≡ code d → c ≡ d",
            "(p : Bool) (a b : ℕ) → a ≤ 5 → b ≤ 5 → pick p a b ≤ 5",
            "(p q : Bool) → (p && q) ≡ true → q ≡ true",
            "(a b : ℕ) → ◌≡◌ {A = Option ℕ} (some a) (some b) → a ≡ b",
            "(a : ℕ) → ◌≡◌ {A = Option ℕ} (some a) none → ⊥",
            "(r s : Pt) → r.x ≡ s.x → r.y ≡ s.y → r ≡ s",
            "(c : Below) → c.bound ≤ 4 → c.n ≤ 3",
            "(p q : ℕ × ℕ) → p.0 ≡ q.0 → p.1 ≡ q.1 → ◌≡◌ {A = Option (ℕ × ℕ)} (some p) (some q)",
        ],
    );
}

#[test]
fn connectives_are_taken_apart() {
    proves(
        "connectives",
        "arith",
        &[
            "(a b : ℕ) → (a ≤ b) ⊎ (b < a)",
            "(a b : ℕ) → (a < b) ⊎ (a ≡ b) → a ≤ b",
            "(a b : ℕ) → (a ≤ b) × (b ≤ a) → (a ≡ b) × (b ≡ a)",
            "(a : ℕ) → (a < 3 → ⊥) → (5 < a → ⊥) → (a ≡ 3) ⊎ ((a ≡ 4) ⊎ (a ≡ 5))",
            "(a : ℕ) → ((a ≤ 3 → a ≤ 3) → a ≤ 3) → a ≤ 3",
            "(a : ℕ) → (b : ℕ) × (b ≡ a + 1)",
        ],
    );
}

const TRUNCATED: &str = "abbrev Ex : (ℕ → Type 0) → Type 0
Ex P = ∥ ((k : ℕ) × P k) ∥₁

abbrev Or : Type 0 → Type 0 → Type 0
Or A B = ∥ A ⊎ B ∥₁

abbrev When : Bool → Type 0 → Type 0
When true A = ∥ A ∥₁
When false A = Unit {0}

record Has (n : ℕ) : Type 0 where
  one : Ex (λ k. n ≡ k + 1)

axiom Fine : ℕ → Type 0

axiom fine_prop : (n : ℕ) → IsProp (Fine n)

";

/// Of each line `call ⊢ goal`, after `head`: the line, with its status, code and words.
fn called<'a>(tag: &str, head: &str, rows: &'a str) -> Vec<(&'a str, (String, String, String))> {
    let row = |(i, row): (usize, &str)| {
        let (call, goal) = row.split_once(" ⊢ ").expect("a call and a goal");
        format!("g{i} : {goal}\ng{i} = {call}\n\n")
    };
    let text: String = rows.lines().enumerate().map(row).collect();
    let said = report(tag, &format!("{head}{text}"));
    let of = |(i, row)| (row, said[&format!("g{i}")].clone());
    rows.lines().enumerate().map(of).collect()
}

#[test]
fn a_truncation_is_opened_where_a_proposition_is_proved() {
    let rows = "grind ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n
λ n h. grind ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n
grind_qf ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n
first_of (grind, omega) ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n
λ n h. grind only h ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n
grind ⊢ (n : ℕ) → Or (n ≡ 1) (n ≡ 2) → 0 < n
grind ⊢ (P : Type 0) → (((n : ℕ) → Ex (λ k. n ≡ k + 1) → 0 < n) → P) → P
grind ⊢ (n : ℕ) → Has n → 0 < n
grind ⊢ (n : ℕ) (b : Bool) → b ≡ true → When b (3 < n) → 2 < n
grind ⊢ (l m : List ℕ) → ∥ ((k : List ℕ) × (l ≡ k) × (m ≡ k)) ∥₁ → l ≡ m
grind ⊢ (A P : Type 0) → IsProp P → (A → P) → ∥ A ∥₁ → P
grind fine_prop ⊢ (A : Type 0) (n : ℕ) → (A → Fine n) → ∥ A ∥₁ → Fine n
grind ⊢ (n : ℕ) (A : Type 0) → Ex (λ k. n ≡ k + 1) → (0 < n) ⊎ A
grind ⊢ (f : ℕ → ℕ) → ((n : ℕ) → Or (f n ≡ 1) (f n ≡ 2)) → 0 < f 3
grind ⊢ (f : ℕ → ℕ) → ((n : ℕ) → Ex (λ k. f n ≡ k + 1)) → 0 < f 3
grind ⊢ (n m : ℕ) → n ≡ m + 1 → Ex (λ k. n ≡ k + 1)
grind ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 2) → Ex (λ k. n ≡ k + 1)
grind ⊢ (a b c : ℕ) → Ex (λ k. b ≡ a * k) → Ex (λ k. c ≡ b * k) → Ex (λ k. c ≡ a * k)
grind ⊢ (n : ℕ) → (Ex (λ k. n ≡ 2 * k) → n ≡ 4) → n ≡ 2 → ⊥
grind ⊢ (a b : ℕ) → Or (a ≤ b) (b ≤ a)
grind_qf ⊢ (A B : Type 0) → Or A B → Or B A
grind ⊢ (A : Type 1) (B : Type 0) → ∥ A × B ∥₁ → ∥ B ∥₁ × ∥ A ∥₁
grind ⊢ (P : Type 0) (n m : ℕ) → (Ex (λ k. n ≡ k + 1) → P) → n ≡ m + 1 → P";
    for (row, said) in called("truncated", TRUNCATED, rows) {
        assert_eq!(said.0, "admitted", "{row}: {}", said.2);
    }
}

#[test]
fn a_truncation_gives_no_data_and_its_values_are_checked() {
    let data = "grind ⊢ (A : Type 0) → ∥ A ∥₁ → A
grind ⊢ (A B : Type 0) → Or A B → A ⊎ B
grind ⊢ (P : ℕ → Type 0) → Ex P → (k : ℕ) × P k
grind ⊢ (A : Type 0) (a b : A) → ∥ a ≡ b ∥₁ → a ≡ b
grind ⊢ (A : Type 0) (n : ℕ) → (A → Fine n) → ∥ A ∥₁ → Fine n
λ A P p f x. grind only (f, x) ⊢ (A P : Type 0) → IsProp P → (A → P) → ∥ A ∥₁ → P";
    let false_ones = "grind ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1) → 1 < n
grind ⊢ (n : ℕ) → Or (n ≡ 1) (n ≡ 2) → n ≡ 1
grind ⊢ (n : ℕ) → Or (n ≡ 1) (n ≡ 2) → n ≡ 2
grind ⊢ (n : ℕ) → Ex (λ k. n ≡ k + 1)";
    for (rows, fail) in [(data, false), (false_ones, true)] {
        for (row, (status, code, words)) in called("not-truncated", TRUNCATED, rows) {
            assert_ne!(status, "admitted", "{row}");
            assert_eq!(code == "grind-goal-fails", fail, "{row}: {words}");
            assert_eq!(
                words.contains("`∥∥₁_rec (hlevel L) grind h`"),
                !fail,
                "{row}: {words}"
            );
        }
    }
}

#[test]
fn a_private_proof_is_not_joined() {
    let shut = "from Prim.Native.Nat use ℕ, ◌<◌\n\npub record Low : Type 0 where\n  pub v : ℕ\n  lt : v < 8\n";
    let text = format!(
        "mod Shut\nfrom scratch.Shut use Low\n{HEAD}{PROOFS}t : (a b : Low) → a.v ≡ b.v → a ≡ b\nt = grind le_prop\n"
    );
    let out = run("shut-proof", &[("Lib.antt", &text), ("Shut.antt", shut)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let mut all = doc["declarations"].as_array().expect("declarations").iter();
    let t = all.find(|d| d["name"] == "t").expect("it is told");
    assert_eq!(t["errors"][0]["matter"]["code"], "grind-not-looked-into");
}

#[test]
fn no_record_with_a_private_field_is_made_for_a_lemmas_variable() {
    let shut = "from Prim.Native.Nat use ℕ\n\npub record Box : Type 0 where\n  n : ℕ\n\nabbrev pub peek : Box → ℕ\npeek b = b.n\n";
    let text = format!(
        "mod Shut\nfrom scratch.Shut use Box, peek\n{HEAD}t : (P : ℕ → Type 0) → ((b : Box) → P (peek b)) → (a : ℕ) → P a\nt P h a = grind\n"
    );
    let out = run("shut-box", &[("Lib.antt", &text), ("Shut.antt", shut)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let mut all = doc["declarations"].as_array().expect("declarations").iter();
    let t = all.find(|d| d["name"] == "t").expect("it is told");
    assert_eq!(t["errors"][0]["matter"]["code"], "grind-not-looked-into");
}

#[test]
fn what_a_blank_or_a_dropped_argument_stands_for_is_not_made_up() {
    let said = report(
        "blanks",
        "abbrev c : ℕ → ℕ
c n = 0

data Q : ℕ → Type 0 where
  q : (n k : ℕ) → Q n

l : (n : ℕ) → Q (c n)
l n = q (c n) n

axiom u : (n : ℕ) → Type 0 → sealed n ≡ 0

a_datum : (a : ℕ) → Q (c a)
a_datum a = grind (l _)

a_type : (A : Type 0) (a : ℕ) → sealed a ≡ 0
a_type A a = grind (u a _)

bare : (a : ℕ) → Q (c a)
bare a = grind_qf l
",
    );
    for (name, code) in [
        ("a_datum", "grind-not-looked-into"),
        ("a_type", "grind-not-looked-into"),
        ("bare", "grind-qf-lemma-in-the-list"),
    ] {
        assert_eq!(said[name].1, code, "{name}: {}", said[name].2);
    }
}

#[test]
fn an_entry_stands_at_the_instance_that_is_looked_up() {
    let said = report(
        "made-up",
        "record C : Type 0 where
  v : ℕ

Q : ℕ → Type 0
Q n = ℕ

abbrev after : (n : ℕ) ⦃c : C⦄ → Q n
unfolding Q
after n ⦃c⦄ = c.v

abbrev at_hand : C → Q 3
at_hand h = grind_qf (after 3)

takes_it : (h : C) → at_hand h ≡ after 3 ⦃c = h⦄
unfolding Q
takes_it h = refl

instance abbrev c1 : C
c1 = record { v = 1 }

abbrev at_it : ⦃c : C⦄ → Q c.v
unfolding Q
at_it ⦃c⦄ = c.v + 10

made_up : Q 5
made_up = grind at_it

abbrev l : (n : ℕ) ⦃c : C⦄ → n ≤ c.v → Q n
unfolding Q
l n ⦃c⦄ _ = c.v

beside_a_binder : C → Q 1
beside_a_binder = grind (l 1)
",
    );
    for (name, status) in [
        ("takes_it", "admitted"),
        ("made_up", "rejected"),
        ("beside_a_binder", "admitted"),
    ] {
        assert_eq!(said[name].0, status, "{name}: {}", said[name].2);
    }
}

/// In a row, and in the lists of a row's call, a call gives by it the value that it gives alone.
#[test]
fn a_truncation_gives_one_value_wherever_the_call_stands() {
    let text = "axiom wit : (n : ℕ) → Ex (λ k. n ≡ k + 1) → (k : ℕ) × k < n

abbrev alone : (n : ℕ) → Ex (λ k. n ≡ k + 1) → (k : ℕ) × k < n
alone n h = grind

abbrev read : (n : ℕ) → Ex (λ k. n ≡ k + 1) → (k : ℕ) × k < n
read n h = first_of (grind, search wit)

kept : (n : ℕ) (h : Ex (λ k. n ≡ k + 1)) → read n h ≡ alone n h
kept n h = refl

field : (n : ℕ) (h : Ex (λ k. n ≡ k + 1)) → (p : (k : ℕ) × k < n) × (p ≡ alone n h)
field n h = (first_of (grind, search wit), refl)

axiom again : (n : ℕ) → ((k : ℕ) × k < n) → (k : ℕ) × k < n

listed : (n : ℕ) (h : Ex (λ k. n ≡ k + 1)) → (p : (k : ℕ) × k < n) × (p ≡ again n (alone n h))
listed n h = (first_of (search (again n grind), search wit), refl)

shut : Type 0
shut = ℕ

made : shut
unfolding shut
made = 0

in_a_case : (A : Type 0) → IsProp A ⊎ A → ∥ A ∥₁ → (shut → A) → A
in_a_case A d h c = first_of (grind, search only (c, made))

by_itself : (A : Type 0) → IsProp A ⊎ A → ∥ A ∥₁ → (shut → A) → A
by_itself A d h c = grind

later : in_a_case ≡ by_itself
unfolding in_a_case by_itself
later = refl

abbrev at_a_path : {A : Type 0} {a b : A} {G : Type 0} → (a ≡ b → G) → a ≡ b → G
at_a_path g p = g p

mod _ (s : ∥ Bool ∥₁ → ∥ Bool ∥₁) (c d : ∥ Bool ∥₁) (e : c ≡ d) where
  by_simp : s c ≡ s d
  by_simp = at_a_path (λ h. simp h) e

  waits : s c ≡ s d
  waits = at_a_path (λ h. first_of (simp h, grind only c)) e

  waited : waits ≡ by_simp
  unfolding waits by_simp
  waited = refl

no_value : (P : Type 0) → IsProp P → ∥ P ∥₁ → P
no_value P c h = first_of (omega, grind)

no_path : (a b : ∥ Bool ∥₁) → a ≡ b
no_path a b = first_of (omega, grind)
";
    let said = report("truncated-read", &format!("{TRUNCATED}{text}"));
    for name in [
        "kept", "field", "listed", "later", "waited", "no_value", "no_path",
    ] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

const PROOFS: &str = "axiom le_prop : {n m : ℕ} → IsProp (n ≤ m)

abbrev Upto : ℕ → Type 0
Upto n = (i : ℕ) × i < n

data Sub (n : ℕ) : Type 0 where
  sub : (v : ℕ) → v < n → Sub n

data At (a : Upto 8) : ℕ → Type 0 where
  here : At a 0

axiom at : (i : ℕ) → i < 8 → ℕ

axiom two : (i : ℕ) → i < 8 → ℕ → i < 9 → ℕ

axiom V : ℕ → Type 0

axiom lemma : (a b : ℕ) → V a → a ≡ b

axiom of : (n : ℕ) → Upto n → ℕ

abbrev by_cases : (i : ℕ) → i < 8 → ℕ
by_cases zero p = 1
by_cases (suc n) p = at (suc n) p

";

#[test]
fn proofs_of_a_proposition_keep_no_terms_apart() {
    let two = "(i j : ℕ) (p : i < 8) (q : j < 8) →";
    let family = "(A : Type 0) (Q : ℕ → Type 0) (G : (i : ℕ) → Q i → A) (i : ℕ) (p q : Q i) →";
    let rows = format!(
        "grind le_prop ⊢ (i : ℕ) (p q : i < 8) → at i p ≡ at i q
grind le_prop ⊢ (i : ℕ) (p q : i < 8) → p ≡ q
first_of (grind le_prop, omega) ⊢ (i : ℕ) (p q : i < 8) → at i p ≡ at i q
grind le_prop ⊢ (i a : ℕ) (p q : i < 8) → a ≤ at i p → at i q ≤ 3 → a ≤ 3
grind le_prop ⊢ (i : ℕ) (p q : i < 8) → by_cases i p ≡ by_cases i q
grind le_prop ⊢ (i a b : ℕ) (p q : i < 8) (r t : i < 9) → a ≤ b → b ≤ a → two i p a r ≡ two i q b t
grind le_prop ⊢ {two} i ≡ j → of 8 (i, p) ≡ of 8 (j, q)
grind le_prop ⊢ {two} i ≡ j → ◌≡◌ {{A = Option (Sub 8)}} (some (sub i p)) (some (sub j q))
grind le_prop ⊢ {two} (n : ℕ) → i ≡ j → At (i, p) n → At (j, q) n
grind le_prop ⊢ (p q : (i : ℕ) → i < 8) (g : (ℕ → ℕ) → ℕ) → g (λ i. at i (p i)) ≡ g (λ i. at i (q i))
grind le_prop ⊢ (a b : Upto 8) → a.0 ≡ b.0 → a ≡ b
grind le_prop ⊢ (a b : Below) → a.n ≡ b.n → a.bound ≡ b.bound → a ≡ b
grind le_prop ⊢ (a : Upto 8) (q : 3 < 8) → a.0 ≡ 3 → of 8 a ≡ of 8 (3, q)
grind ⊢ (f : ℕ → ℕ) (a b : ℕ) (o : Option (a ≡ b)) (v : V a) → o ≡ some (lemma a b v) → f a ≡ f b
grind ⊢ (f : (i : ℕ) → (i ≡ 3 → ⊥) → ℕ) (i : ℕ) (p q : i ≡ 3 → ⊥) → f i p ≡ f i q
grind ⊢ {family} ((n : ℕ) → IsProp (Q n)) → G i p ≡ G i q
λ A Q G i p q h. grind_qf ⊢ {family} ((n : ℕ) → IsProp (Q n)) → G i p ≡ G i q"
    );
    for (row, said) in called("proofs", PROOFS, &rows) {
        assert_eq!(said.0, "admitted", "{row}: {}", said.2);
    }
    let rows = format!(
        "grind ⊢ (i : ℕ) (p q : i < 8) → at i p ≡ at i q
grind le_prop ⊢ {two} at i p ≡ at j q
grind le_prop ⊢ {family} G i p ≡ G i q
grind le_prop ⊢ (a b : Upto 8) → a.0 ≤ b.0 → a ≡ b"
    );
    let (apart, fails) = ("grind-not-looked-into", "grind-goal-fails");
    let codes = [apart, apart, fails, fails];
    for ((row, said), code) in called("no-proofs", PROOFS, &rows).into_iter().zip(codes) {
        assert_eq!(said.1, code, "{row}: {}", said.2);
        let told = said.2.contains("differ in what may be proofs");
        assert_eq!(
            told,
            row.contains("p q :") && code == apart,
            "{row}: {}",
            said.2
        );
    }
}

#[test]
fn listed_lemmas_are_taken_at_their_instances() {
    proves(
        "lemmas",
        "lists",
        &[
            "(l : List ℕ) (i a : ℕ) → i < len l → i < len (put l i a)",
            "(l : List ℕ) (i a : ℕ) → i < len l → get (put l i a) i ≡ a",
            "(l : List ℕ) (i a b : ℕ) → i + 1 < len l → get (put (put l i a) (i + 1) b) i ≡ a",
            "(l : List ℕ) (i j a : ℕ) → i < len l → get l j ≤ 7 → a ≤ 7 → get (put l i a) j ≤ 7",
            // (lemmas with a level of their own, at another level and at two)
            "(l : List (Type 0)) → len (put l 0 ℕ) ≡ len l",
            "(A : Type 1) (a : A) (l : List A) (m : List ℕ) → 1 < size (a ∷ l) + size (0 ∷ m)",
        ],
    );
}

#[test]
fn a_listed_lemmas_instance_argument_is_looked_up() {
    let said = report(
        "instances",
        "record Sized (A : Type 0) : Type 0 where
  of : A → ℕ

axiom Lawful : (A : Type 0) → Sized A → Type 0
axiom f : {A : Type 0} → A → A
axiom w : {A : Type 0} → A → ℕ
axiom weight : List ℕ → ℕ

instance abbrev of_lists : Sized (List ℕ)
of_lists = record { of = weight }

instance numbers : Sized ℕ
numbers = record { of = λ n. n }

instance axiom of_lists_lawful : Lawful (List ℕ) of_lists
instance axiom numbers_lawful : Lawful ℕ numbers

axiom w_of : {A : Type 0} ⦃s : Sized A⦄ (x : A) → w x ≤ s.of x
axiom of_f : {A : Type 0} ⦃s : Sized A⦄ ⦃l : Lawful A s⦄ (x : A) → s.of (f x) ≤ s.of x

a_premise : (a : ℕ) → numbers.of (f a) ≤ numbers.of a + 1
a_premise a = grind (arith, of_f)

not_shown : (l : List ℕ) → w l ≤ weight l + 1
not_shown l = grind (arith, w_of)

unfolded : (l : List ℕ) → weight (f l) ≤ weight l + 1
unfolded l = search (arith, of_f)

axiom of_le : {A : Type 0} ⦃s : Sized A⦄ ⦃l : Lawful A s⦄ (x : A) → s.of x ≤ 3
axiom of_two : {A : Type 0} ⦃s : Sized A⦄ {B : Type 0} ⦃t : Sized B⦄ (x : A) (y : B) → s.of x ≤ t.of y

no_key : (l : List ℕ) → weight l ≤ 4
no_key l = grind (arith, of_le)

no_key_typed : (l : List ℕ) → weight l ≤ 4
no_key_typed l = grind (arith, of_le {A = List ℕ})

no_key_of_two : (l : List ℕ) (a : ℕ) → weight l ≤ numbers.of a + 1
no_key_of_two l a = grind (arith, of_two)

shown : (s : Sized ℕ) → Lawful ℕ s → (a : ℕ) → s.of (f (f a)) ≤ s.of a
shown s l a = grind (arith, of_f)

under_a_binder : (A : Type 0) (s : Sized A) → Lawful A s → (x : A) → s.of (f x) ≤ s.of x + 1
under_a_binder = grind (arith, of_f)

axiom Shut : Type 0
axiom extent : Shut → ℕ → ℕ
axiom made : ℕ → Shut
instance axiom shut : Shut

axiom last : (x : ℕ) ⦃s : Shut⦄ → w x ≤ 3
axiom last_of : (x : ℕ) ⦃s : Shut⦄ → w x ≤ extent s x
axiom keyed : (x : ℕ) ⦃s : Shut⦄ (y : ℕ) → w y ≤ x + extent s 0
axiom equated : (x : ℕ) ⦃s : Shut⦄ → s ≡ made x → w x ≤ 3

applied : (a : ℕ) → w a ≤ 4
applied a = grind (arith, last a)

applied_named : (a : ℕ) → extent shut a ≤ 2 → w a ≤ 3
applied_named a h = grind_qf (arith, last_of a)

applied_shown : (s : Shut) (a : ℕ) → w a ≤ extent s a + 1
applied_shown s a = grind (arith, last_of a)

applied_keyed : (a b : ℕ) → ((s : Shut) → extent s 0 ≤ 2) → w b ≤ a + 2
applied_keyed a b h = grind (arith, keyed a)

applied_equated : (a : ℕ) → w a ≤ 4
applied_equated a = grind (arith, equated a)

applied_search : (a : ℕ) → (w a ≤ 4) ⊎ (a ≡ 1)
applied_search a = search (arith, last a)

applied_alone : (a : ℕ) → ((s : Shut) → extent s a ≤ 2) → w a ≤ 3
applied_alone a h = grind (arith, last_of a)

applied_bound : (a : ℕ) → (s : Shut) → w a ≤ extent s a + 1
applied_bound a = grind_qf (arith, last_of a)

applied_grind_qf : (a : ℕ) → w a ≤ 4
applied_grind_qf a = grind_qf (arith, last a)

abbrev branches : ℕ → ℕ → ℕ
branches zero x = x
branches (suc n) x = branches n (x + x + 1) + branches n (x * 3 + 1)

axiom long : ⦃s : Sized ℕ⦄ (x : ℕ) → w x ≡ branches x 1

broken_off : w {A = ℕ} 26 ≤ 3
broken_off = grind (arith, long) steps 2000

none : (b : Bool) → w b ≤ 3
none b = grind (arith, w_of)
",
    );
    for name in [
        "a_premise",
        "not_shown",
        "unfolded",
        "no_key",
        "no_key_typed",
        "no_key_of_two",
        "shown",
        "under_a_binder",
        "applied",
        "applied_named",
        "applied_shown",
        "applied_keyed",
        "applied_equated",
        "applied_search",
        "applied_alone",
        "applied_bound",
        "applied_grind_qf",
    ] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["none"].0, "rejected");
    let told = &said["broken_off"].2;
    assert!(told.contains("its own limit of 2000 steps"), "{told}");
}

/// `steps n` is the ceiling of each tactic's call, below the default and above it.
#[test]
fn each_tactic_takes_steps() {
    let mut text =
        "abbrev spin : ℕ → ℕ → ℕ\nspin zero a = a\nspin (suc n) a = spin n a\n\n".to_string();
    let calls = [
        "rw e refl",
        "rw e",
        "rw⁻¹ (← e)",
        "simp e",
        "simp e refl",
        "cc",
        "cc e",
        "omega",
        "omega e",
        "search e",
    ];
    for (k, call) in calls.iter().enumerate() {
        for (name, steps) in [("few", 20), ("many", 30_000_000)] {
            text += &format!(
                "{name}{k} : (a b : ℕ) → a ≡ b → spin 300 a + 1 ≡ b + 1\n{name}{k} a b e = {call} steps {steps}\n\n"
            );
        }
    }
    let said = report("each-steps", &text);
    for (k, call) in calls.iter().enumerate() {
        assert!(
            said[&format!("few{k}")].2.contains("more than 20 steps"),
            "{call}: {}",
            said[&format!("few{k}")].2
        );
        assert_eq!(
            said[&format!("many{k}")].0,
            "admitted",
            "{call}: {}",
            said[&format!("many{k}")].2
        );
    }
}

/// Steps past the default buy larger counts, in a second course.
#[test]
fn more_steps_buy_larger_counts() {
    let arrows = "ℕ → ".repeat(70);
    let goal = |name: &str, steps: &str| {
        format!("{name} : (b : Bool) → {arrows}not (not b) ≡ b\n{name} = grind{steps}\n\n")
    };
    let text = [goal("plain", ""), goal("bought", " steps 8000000")].concat();
    let said = report("more-steps", &text);
    assert!(
        said["plain"].2.contains("limit of depth"),
        "{}",
        said["plain"].2
    );
    assert_eq!(said["bought"].0, "admitted", "{}", said["bought"].2);
}

/// A lower ceiling refuses the call; it does not let another equation take the place of one whose try it cuts.
#[test]
fn fewer_steps_choose_nothing() {
    let text = "abbrev fib : ℕ → Bool → Bool\nfib zero b = b\nfib (suc zero) b = b\nfib (suc (suc n)) b = fib n (fib (suc n) b)\n\n\
        abbrev go : ℕ → ℕ → ℕ\ngo zero a = a\ngo (suc r) a = go r (suc a)\n\n\
        fewer : (S : ℕ → Type 0) (P : ℕ → ℕ → Type 0) (c : Bool) (g : ℕ → ℕ → Bool → ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (m k x : ℕ) \
        → ((r a : ℕ) → S r → go r a ≡ g r a (fib 22 c)) → f k ≡ j → S m → P (go (suc m) zero) (f k x) → P (go (suc m) zero) (j x)\n\
        fewer S P c g f j m k x l e w h = simp (l, e) at h steps 50000\n";
    let said = report("fewer-steps", text);
    assert!(
        said["fewer"].2.contains("more than 50000 steps"),
        "{}",
        said["fewer"].2
    );
}

/// The second course has room for the later searches, though the first search of the first course took all steps.
#[test]
fn more_steps_leave_room_for_the_later_searches() {
    let names = Vec::from_iter((0..14).map(|k| format!("b{k}")));
    let chain = |all: Vec<&String>| {
        let (last, before) = all.split_last().expect("names");
        (before.iter().rev()).fold(last.to_string(), |rest, b| format!("xor {b} ({rest})"))
    };
    let (there, back) = (
        chain(names.iter().collect()),
        chain(names.iter().rev().collect()),
    );
    let text = format!(
        "abbrev xor : Bool → Bool → Bool\nxor true b = not b\nxor false b = b\n\n\
         kept : (F G : (ℕ → ℕ) → ℕ) (f g : ℕ → ℕ) (H : Bool → ℕ → ℕ) → F (λ x. f (x + 1)) ≤ 3 → 5 ≤ F (λ x. f (1 + x)) \
         → ({} : Bool) → H ({there}) (G (λ x. g (x + 1))) ≡ H ({back}) (G (λ x. g (1 + x)))\n\
         kept F G f g H p q = grind_qf arith steps 12000000\n",
        names.join(" ")
    );
    let said = report("lose-none", &text);
    assert_eq!(said["kept"].0, "admitted", "{}", said["kept"].2);
}

/// More steps lose nothing, alone or in a row. (The goal is a sum, so that no last course is made.)
#[test]
fn more_steps_lose_no_key_over_code() {
    let goal = |name: &str, steps: &str| {
        format!(
            "{name} : (a : ℕ) (b : Bool) (hi : (ℕ → ℕ) → ℕ → ℕ) (g : Bool → ℕ → ℕ) → ((u k : ℕ) → hi (λ x. x + u) k ≤ g b u) \
             → g true (a + 1) ≤ 3 → g false (a + 1) ≤ 3 → (hi (λ x. x + (a + 1)) 0 ≤ 3) ⊎ ⊥\n\
             {name} a b hi g h p q = grind arith{steps}\n\n"
        )
    };
    let tried = goal("tried", " steps 5000000, cc)").replace("= grind", "= first_of (grind");
    let text = [goal("plain", ""), goal("bought", " steps 5000000"), tried].concat();
    let said = report("later-searches", &text);
    assert_eq!(
        [&said["plain"].0, &said["bought"].0, &said["tried"].0],
        ["admitted"; 3]
    );
}

/// The first course has the steps that the call asks for each search.
#[test]
fn steps_pay_for_a_power() {
    let text =
        "power : (x : ℕ) → x ≡ 150000 → 3 ^ x % 2 ≡ 1\npower = grind_qf arith steps 10000000\n";
    let said = report("a-power", text);
    assert_eq!(said["power"].0, "admitted", "{}", said["power"].2);
}

/// A refused call follows a power's step and an equation into products, and joins sums of the same terms.
#[test]
fn products_and_sums_are_read_further_in_the_second_attempt() {
    proves(
        "further",
        "arith",
        &[
            "(k x : ℕ) → 10 ^ suc k * (x / 2) ≡ 10 * (10 ^ k * (x / 2))",
            "(a k : ℕ) → a ^ suc k ≡ a ^ k * a",
            "(j k : ℕ) → 2 ^ suc j * 3 ^ suc k ≡ 6 * (2 ^ j * 3 ^ k)",
            "(a b x : ℕ) → a ≡ 2 * b → a * (x / 2) ≡ 2 * (b * (x / 2))",
            "(a m n : ℕ) → a ^ (m + n) ≡ a ^ m * a ^ n → a ^ suc (m + n) ≡ a ^ m * a ^ suc n",
            "(k : ℕ) → 2 ^ (k + 1) + 2 ^ (3 + k) ≡ 10 * 2 ^ k",
            "(a b : ℕ) → (a + b) ^ 2 ≡ a ^ 2 + 2 * (a * b) + b ^ 2",
            "(k : ℕ) → 0 ^ (k + 1000000000000) ≤ 1 → k ≤ k + 1",
            "(p q x m a k : ℕ) → (p + q) ^ 2 ≤ 5 → x ≤ m → x * a ^ suc k ≤ m * (a * a ^ k)",
            "(p q r x m a k : ℕ) → ((p + q + r) ^ 3) ^ 3 ≤ 5 → x ≤ m → x * a ^ suc k ≤ m * (a * a ^ k)",
        ],
    );
    let said = report(
        "sums",
        "round : (h k c : ℕ) → ((h + 1) % c + k) % c ≡ (h + (k + 1)) % c
round h k c = grind (arith, native.Nat.mod-add-mod) steps 100000

no : (k q : ℕ) → 2 ^ suc k * q ≡ 2 ^ k * q
no k q = grind arith
",
    );
    assert_eq!(said["round"].0, "admitted", "{}", said["round"].2);
    assert_eq!(said["no"].0, "rejected");
}

/// The attempt on exponents ends soon after its share.
#[test]
fn the_attempt_on_exponents_ends_soon_after_its_share() {
    let text = "abbrev above : ℕ → ℕ → ℕ
above zero m = m
above (suc n) m = suc (above n m)

long : (n : ℕ) → sealed n ≤ sealed (above 100000 n)
unfolding sealed
long n = omega arith

power : (a k : ℕ) → a ≤ 2 ^ k → sealed a ≤ k
power a k h = grind (arith, long) steps 160000

plain : (a k : ℕ) → a ≤ 2 * k → sealed a ≤ k
plain a k h = grind (arith, long) steps 160000

axiom P : ℕ → Type 0

abbrev read_power : (a k : ℕ) → a < 2 ^ k → (f : ℕ → ℕ) → ((m : ℕ) → f m ≤ f (suc m)) → f 0 ≡ 1 → (b : ℕ) → (n : ℕ) × (sealed b ≤ f n) × P n
read_power = grind arith steps 1600000

abbrev read_plain : (a k : ℕ) → a < 2 * k → (f : ℕ → ℕ) → ((m : ℕ) → f m ≤ f (suc m)) → f 0 ≡ 1 → (b : ℕ) → (n : ℕ) × (sealed b ≤ f n) × P n
read_plain = grind arith steps 1600000

abbrev slow : ℕ → ℕ → ℕ
slow zero m = m
slow (suc n) m = slow n m

spent_power : (a b k : ℕ) → a < 2 ^ k → slow 4000000 a ≤ b → slow 4000001 b ≤ a + 7 → sealed b ≤ a
spent_power a b k h p q = omega arith

spent_plain : (a b k : ℕ) → a < 2 * k → slow 4000000 a ≤ b → slow 4000001 b ≤ a + 7 → sealed b ≤ a
spent_plain a b k h p q = omega arith
";
    let out = run("power-share", &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let steps = |name: &str| {
        let all = doc["declarations"].as_array().expect("declarations");
        let it = all.iter().find(|d| d["name"] == name).expect(name);
        assert_eq!(it["status"], "rejected");
        (it["steps"]["spent"]["tactic_calls"][0]["steps"].as_u64()).expect("the call's own steps")
    };
    let (power, plain) = (steps("power"), steps("plain"));
    assert!(
        plain > 200_000 && power < plain + 100_000,
        "{power}, {plain}"
    );
    for pair in ["read", "spent"] {
        let [power, plain] = ["power", "plain"].map(|it| steps(&format!("{pair}_{it}")));
        assert!(power < plain + 600_000, "{pair}: {power}, {plain}");
    }
}

/// The first goal needs the means of the further attempt, which would lose the second.
#[test]
fn the_attempt_on_exponents_has_the_further_means_only_if_they_were_asked_for() {
    let said = report(
        "both-attempts",
        "asked : (k : ℕ) (f : ℕ → ℕ) → ((n : ℕ) → f n ≤ f (suc n)) → f 0 ≡ 1 → (c : Color) → (code c < 3) × (0 < 2 ^ k)
asked k f h e c = grind arith

not_asked : (k : ℕ) (f : ℕ → ℕ) → ((n : ℕ) → n < 256 → f (n + 8) ≡ f n + 1) → f 0 ≡ 0 → (a b c d e g : Bool) → (f 256 + pick a 1 0 + pick b 1 0 + pick c 1 0 + pick d 1 0 + pick e 1 0 + pick g 1 0 ≤ 38) × (0 < 2 ^ k)
not_asked k f h z a b c d e g = grind arith
",
    );
    for name in ["asked", "not_asked"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// `grind_qf` reads powers in the attempt on exponents, wherever it stands, and on a share.
#[test]
fn grind_qf_reads_powers_in_the_attempt_on_exponents() {
    let goals = [
        "(x k : ℕ) → x % 2 ^ k < 2 ^ k",
        "(a b : ℕ) → (a + b) ^ 2 ≡ a ^ 2 + 2 * (a * b) + b ^ 2",
        "(a k : ℕ) → a ^ suc k ≡ a ^ k * a",
        "(k x y : ℕ) → x ≡ 2 ^ k → 2 ^ (k + 1) * y ≡ 2 * (y * x)",
    ];
    let mut text: String = (goals.iter().enumerate())
        .map(|(i, goal)| format!("g{i} : {goal}\ng{i} = first_of (grind_qf arith, assumption)\n\n"))
        .collect();
    text += "probed : (k : ℕ) → 0 < 2 ^ k
probed k = {! grind arith !}

fails : (k : ℕ) → 1 < 2 ^ k
fails k = grind_qf arith

abbrev go : List ℕ → ℕ → ℕ
go [] a = a
go (x ∷ xs) a = go xs (a + x)

abbrev slow : ℕ → ℕ → ℕ
slow zero m = m
slow (suc n) m = slow n m

axiom Q : List ℕ → ℕ → ℕ
axiom l : (r : List ℕ) (a : ℕ) → Q r a ≡ 1 → go r a ≡ 7

long : (x k y : ℕ) (xs : List ℕ) → y < 2 ^ k → Q xs (0 + x) ≡ slow 100000 1 → go (x ∷ xs) 0 ≡ 7
long x k y xs h q = rw (l xs _ (grind_qf arith)) refl

crowded : (x a : ℕ) (xs : List ℕ) (t : Bool) → (((a + 1) ^ 3 + 1) ^ 3 + 1) ^ 3 ≤ x → Q xs (0 + x) ≡ pick t 1 1 → go (x ∷ xs) 0 ≡ 7
crowded x a xs t h q = rw (l xs _ (grind_qf arith)) refl

in_a_list : (x k : ℕ) (xs : List ℕ) → (0 < 2 ^ k → Q xs (0 + x) ≡ 1) → go (x ∷ xs) 0 ≡ 7
in_a_list x k xs q = rw (l xs _ {! grind arith !}) refl

as_offered : (x k : ℕ) (xs : List ℕ) → (0 < 2 ^ k → Q xs (0 + x) ≡ 1) → go (x ∷ xs) 0 ≡ 7
as_offered x k xs q = rw (l xs _ grind_qf) refl

stray : (w k y b z : ℕ) → w < 2 ^ k → y ≡ 2 * b → y * z ≡ 2 * (b * z)
stray w k y b z h e = grind_qf arith

no_stray : (y b z : ℕ) → y ≡ 2 * b → y * z ≡ 2 * (b * z)
no_stray y b z e = grind_qf arith

towers : (x : ℕ) → sealed x ≤ ((((x + 1) ^ 3 + 1) ^ 3 + 1) ^ 3 + 1) ^ 3
towers x = grind_qf arith steps 160000
";
    let out = run("grind_qf-powers", &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let of = |name: &str| {
        let all = doc["declarations"].as_array().expect("declarations");
        all.iter().find(|d| d["name"] == name).expect(name)
    };
    for (i, goal) in goals.iter().enumerate() {
        assert_eq!(of(&format!("g{i}"))["status"], "admitted", "{goal}");
    }
    for name in ["long", "crowded", "as_offered"] {
        assert_eq!(of(name)["status"], "admitted", "{name}");
    }
    assert_eq!(of("stray")["status"], of("no_stray")["status"]);
    for name in ["probed", "in_a_list"] {
        let offered = of(name)["notes"].to_string();
        assert!(offered.contains("`grind_qf` in place"), "{offered}");
    }
    for (name, most) in [("fails", 5_000), ("towers", 80_000)] {
        assert_eq!(of(name)["status"], "rejected");
        let steps = of(name)["steps"]["elaboration"].as_u64().expect("steps");
        assert!(steps < most, "{name}: {steps}");
    }
}

/// A large record type among the binders is not opened without end.
#[test]
fn a_large_record_is_left_shut() {
    proves("large", "arith", &["ex 40 → 1 ≤ 2"]);
}

#[test]
fn a_record_above_type_0_waits_unless_it_is_only_lifted_there() {
    let said = report(
        "lifted",
        "record Up {ℓ} (A : Type 0) : Type (ℓ + 1) where
  down : A

record P (a b : ℕ) : Type 0 where
  at : (i : ℕ) → i < a → i < b

axiom step : (a b c : ℕ) → P a b → P b c → P a c

record Call (a : ℕ) : Type 1 where
  new : ℕ
  fits : Up {0} (new < 9)
  ensures : P a new
  end : Unit {1}

record Model : Type 1 where
  carrier : Type 0
  never : ℕ → carrier → ⊥

record Calls (a : ℕ) : Type 1 where
  one : Call a
  two : Call one.new

through : (a : ℕ) (c : Calls a) → P a c.two.new
through a c = grind step

at_last : (a : ℕ) (m : Calls a × Model) → m.1.carrier → a ≤ 2
at_last a m x = grind

record Wide : Type 1 where
  carrier : Type 0
  much : ex 40

waits : (a : ℕ) (u : Wide) (h : (a < 3) ⊎ (a < 2)) → a ≤ 2
waits a u h = grind

record Laws : Type 1 where
  one : ℕ
  much : ex 40

laws_wait : (a : ℕ) (u : Laws) (h : (a < 3) ⊎ (a < 2)) → a ≤ 2
laws_wait a u h = grind

record Lifted (f : ℕ → ℕ) : Type 1 where
  step : (n : ℕ) → f (suc n) ≡ f n + n
  total : (n m : ℕ) → (f n ≤ f m) ⊎ (f m ≤ f n)
  end : Unit {1}

waits_later : (f g : ℕ → ℕ) (l : Lifted f) (mono : (u v : ℕ) → u ≤ v → g u ≤ g v) (a b d : ℕ) → f a ≤ b → b ≤ f d → g (f a) ≤ g (f d)
waits_later f g l mono a b d p q = grind
",
    );
    for name in ["through", "at_last", "waits", "laws_wait", "waits_later"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn the_course_for_functions_of_no_type_has_its_later_searches_and_counts() {
    let sum = |of: &str| Vec::from_iter((0..45).map(|k| format!("{of}x{k}"))).join(" + ");
    let text = format!(
        "abbrev Each : (ℕ → Type 0) → List ℕ → Type 0
Each p [] = Unit {{0}}
Each p (a ∷ l) = p a × Each p l

t : (a : ℕ) (m : List ℕ) → Each (λ x. x + a ≤ 9) m → Each (λ x. a + x ≤ 9) m ⊎ (a ≤ 3)
t a m h = grind_qf arith

abbrev Rises : (ℕ → ℕ → Bool) → List ℕ → Type 0
Rises _ [] = ℕ
Rises lt (a ∷ []) = ℕ
Rises lt (a ∷ b ∷ rest) = (lt a b ≡ true) × Rises lt (b ∷ rest)

abbrev Bit : ℕ → Type 0
Bit x = (x ≡ 0) ⊎ (x ≡ 1)

counts : (a b c d e : ℕ) (l : List ℕ) → Bit a → Bit b → Bit c → Bit d → Bit e → Rises (λ x y. not (leb y x)) l
  → Rises (λ x y. leb (x + 1) y) l × (a ≤ 1) × (b ≤ 1) × (c ≤ 1) × (d ≤ 1) × (e ≤ 1)
counts = grind arith

same : ℕ → ℕ
same n = n

same-is : (n : ℕ) → same n ≡ n
unfolding same
same-is n = refl

listed : ({} : ℕ) (l : List ℕ) → Rises (λ x y. not (leb y x)) l → ({} ≡ {}) × Rises (λ x y. leb (x + 1) y) l
listed = grind (arith, same-is)
",
        sum("").replace(" +", ""),
        sum("same "),
        sum(""),
    );
    let said = report("later-in-a-course", &text);
    for name in ["t", "counts", "listed"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn it_proves_under_levels_and_dimensions() {
    let said = report(
        "under",
        "levels {ℓ} : (X : Type ℓ) (f : X → ℕ) (a b : X) → a ≡ b → f a ≤ f b
levels = grind arith

dimension : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) (i : 𝕀) → f (p i) < 3 → f (p i) ≤ 2
dimension f a b p i = grind arith

not-at-a-dimension : (a : ℕ) (i : 𝕀) → a ≤ 2
not-at-a-dimension a i = grind arith

not-past-a-face : (a : ℕ) (h : ([ 0 = 1 ] → [ ]) → a < a) → a < a
not-past-a-face a h = grind_qf arith

no-value-past-a-face : (a : ℕ) (v : [ 0 = 1 ] → ℕ) → a < a
no-value-past-a-face a v = grind arith

abbrev OnALine : (ℕ → Type 0) → ((i : 𝕀) → ℕ) → ([ 0 = 1 ] → ℕ) → ℕ → Type 0
OnALine P h u n = P n

matched : (P : ℕ → Type 0) (a : ℕ) (p : (n : ℕ) → n ≡ n) (l : (n : ℕ) → n ≤ n → OnALine P (λ i. p n i) ([ ]) n)
  → OnALine P (λ i. p a i) ([ ]) a
matched P a p l = grind (arith, l)

sized : (k : 𝕀) (X A C D G B0 B1 B2 : Type 0) (R S : X → Type 0) (w : (x : X) → R x → S x) (h3 : A → B0 → D)
  (h2 : (B0 → B1 → B2 → D) → C) (h1 : (([ k = 0 ] → X → X → X → X → X → X) → A → C) → G) → G
sized k X A C D G B0 B1 B2 R S w h3 h2 h1 = grind_qf arith
",
    );
    for name in ["levels", "dimension", "sized", "matched"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    // (no value is chosen for a dimension, so this no is not checked)
    assert_eq!(said["not-at-a-dimension"].1, "grind-not-looked-into");
    // (what stands past the proof of a false face is not evaluated)
    assert_eq!(said["not-past-a-face"].1, "grind-qf-beyond-the-fragment");
    assert_eq!(said["no-value-past-a-face"].1, "grind-not-looked-into");
}

#[test]
fn codes_that_differ_in_their_levels_are_kept_apart() {
    let text = "abbrev Holds : Bool → Type 0
Holds true = Unit {0}
Holds false = ⊥

abbrev Large : Bool → Type 1
Large true = Type 0
Large false = Type 0

abbrev Larger : Bool → Type 2
Larger true = Unit {2}
Larger false = Unit {2}

t : (way : Bool) → Large way → (g : ℕ → Bool) (x : ℕ) → g x ≡ true → ((k : ℕ) → Holds (g k) → k < 7) → x < 7
t = grind arith

u : (way : Bool) → Larger way → (g : ℕ → Bool) (x : ℕ) → g x ≡ true → ((k : ℕ) → Holds (g k) → k < 7) → x < 7
u = grind arith

abbrev Any {ℓ} : Bool → Type ℓ
Any true = Unit {ℓ}
Any false = Unit {ℓ}

v : (way : Bool) (g : ℕ → Bool) (x : ℕ) → g x ≡ true → ((k : ℕ) → Any {0} (g k) → k < 7) → Any {1} way → x < 7
v = grind arith
";
    let said = report("levels-apart", text);
    for name in ["t", "u", "v"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_false_goal_is_refuted_at_values_that_the_kernel_has_checked() {
    let goals = [
        (
            "(a : ℕ) → a ≤ 4 → a ≤ 3",
            "fails, where it asks for `a ≤ 3`, at `a` = `4`",
        ),
        ("(c : Color) → code c < 2", "`c` = `blue`"),
        ("(c : Below) → c.n ≤ 3", "`c.n` = `4`"),
        (
            "(f : ℕ → ℕ) (a b : ℕ) → f a ≡ f b → a ≡ b",
            "a b`, at `a` = ",
        ),
        (
            "(x y : ℕ) → evenb x ≡ evenb y",
            "asks for `evenb x ≡ evenb y`",
        ),
        ("(l : List ℕ) → len l ≤ 2", "`l` = `0 ∷ 0 ∷ 0 ∷ []`"),
        // (the search's values take the call or the product for an unknown, so others are tried)
        ("(l : List ℕ) → put l 0 (get l 1) ≡ l", "`l` = `1 ∷ []`"),
        ("(a b : ℕ) → a < 256 → b < 256 → a * b ≤ a + b", "`b` = `3`"),
        ("(a b : ℕ) → a < 10 → b ≤ 999 → a * b ≤ 8990", "`b` = `999`"),
        // (the list is read off the equation in a later field)
        (
            "(a : ℕ) (h : (a ≤ 9) × ((v : List ℕ × Bool) × (7 ∷ [] ≡ put v.0 5 0))) → a ≤ 3",
            "`a` = `4`",
        ),
        // (its hypothesis holds where its own premise does not)
        ("(a : ℕ) → (((a ≤ 3 → ⊥) → ⊥) → a ≤ 3) → a ≤ 3", "`a` = `4`"),
    ];
    let said = each("false", "arith", &goals.map(|g| g.0));
    for ((goal, (_, code, words)), (_, at)) in said.iter().zip(goals) {
        assert_eq!(code, "grind-goal-fails", "{goal}: {words}");
        assert!(
            words.contains("`grind`: the goal does not follow. The hypotheses hold, and "),
            "{words}"
        );
        assert!(words.contains(at), "{goal}: {words}");
    }
}

/// The proof comes of a search that follows `grind`'s turn, and larger factors would make the check of values run on.
#[test]
fn other_values_take_nothing_from_a_later_search() {
    let text = "data W : Type 0 where
  nil : W
  p : ℕ → W → W

data Good : (W → W) → Type 0 where
  base : Good (λ w. w)
  step : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))

lift : (f : W → W) → Good f → ∥ Good f ∥₁
lift f g = ∣ g ∣₁

t : (x y a b : ℕ) → a < 18446744073709551616 → b < 18446744073709551616 → 1 ≤ 2 ^ (a * b) → ∥ Good (λ w. p x (p y w)) ∥₁
t x y a b h k u = search (arith, base, step, lift)

abbrev iter : (ℕ → ℕ) → ℕ → ℕ
iter f zero = f 1
iter f (suc n) = f (iter f n)

abbrev ackl : List ℕ → ℕ → ℕ
ackl [] = suc
ackl (_ ∷ l) = iter (ackl l)

u : (x y a b : ℕ) (l : List ℕ) → a < 6 → b < 6 → len l ≡ a → 1 ≤ ackl l 0 + a * b → ∥ Good (λ w. p x (p y w)) ∥₁
u x y a b l h k e q = first_of (grind arith, grind arith, grind arith, search (arith, base, step, lift))

v : (x y a b : ℕ) → a < 6 → b < 6 → 1 ≤ a * b + 1 → ∥ Good (λ w. p x (p y w)) ∥₁
v x y a b h k q = search (arith, base, step, lift) steps 4700
";
    let said = report("other-values", text);
    for name in ["t", "u", "v"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_refusal_gives_the_goals_own_terms_first_and_counts_long_ones() {
    let far: String = (0..14).map(|i| format!("f {i} ≤ 3 → ")).collect();
    let long = vec!["sealed a"; 30].join(" + ");
    let vars: Vec<String> = (0..14).map(|i| format!("x{i}")).collect();
    let (names, sum) = (vars.join(" "), vars.join(" + "));
    let text = format!(
        "t : (f : ℕ → ℕ) (a b : ℕ) → {far}f ({long}) ≤ 3 → sealed b ≤ 3\nt f a b = grind arith\n
u : (f : ℕ → ℕ) ({names} : ℕ) → 5 ≤ x13 → f ({sum}) + x0 ≡ {sum}\nu f = grind arith\n"
    );
    let said = report("short", &text);
    let words = &said["t"].2;
    assert!(words.contains("more terms") && words.len() < 700, "{words}");
    let words = &said["u"].2;
    assert!(
        words.contains(" at `f (") && words.contains("`x13` = `"),
        "{words}"
    );
}

/// A shut definition in the goal or in a hypothesis is tried on an `unfolding` line; in a signature, where no line serves, it is named.
#[test]
fn a_shut_definition_gets_a_trial_run() {
    let said = report(
        "shut-trial",
        "goal : (n : ℕ) → sealed n ≡ n\ngoal n = grind\n
listed : (n : ℕ) → sealed n ≡ n\nlisted n = grind sealed\n
fact : (n : ℕ) → sealed n < 3 → n < 3\nfact n h = grind_qf\n
abbrev at : (n : ℕ) → n < sealed 2 → ℕ\nat n _ = n\n
by-grind : at 1 grind ≡ 1\nby-grind = refl\n
by-omega : at 1 omega ≡ 1\nby-omega = refl\n",
    );
    for name in ["goal", "listed", "fact"] {
        assert!(said[name].2.contains("`unfolding sealed`"), "{said:?}");
    }
    for name in ["by-grind", "by-omega"] {
        assert!(said[name].2.contains("`unfold … in`"), "{said:?}");
    }
}

/// No lemma is in sight: what is cut is the comparison of thirteen functions.
#[test]
fn a_refusal_names_the_count_that_cut_the_search() {
    let facts: String = (0..12)
        .map(|i| format!("F (λ x. x + {i}) ≤ 3 → "))
        .collect();
    let text = format!("t : (F : (ℕ → ℕ) → ℕ) → {facts}F (λ x. x + 20) ≤ 3\nt = grind arith\n");
    let words = &report("count-named", &text)["t"].2;
    assert!(words.contains("limit of comparisons"), "{words}");
}

/// Thirty lists wait to be split on, and a goal has seventy binders. No limit is met by two literals of 150 elements, by a hypothesis
/// with 300 arguments, or by twelve subtractions under a low `steps`.
#[test]
fn a_refusal_names_the_limit_that_cut_its_reading() {
    let list = |last: &str| format!("({}{last} ∷ [])", "0 ∷ ".repeat(150));
    let text = format!(
        "pairs : (x y : ℕ) → ◌≡◌ {{A = List ℕ}} {} {}
pairs = grind arith

abbrev drop1 : List ℕ → List ℕ
drop1 [] = []
drop1 (_ ∷ l) = l

unrolled : (f : ℕ → List ℕ) → {}⊥
unrolled = grind arith

arguments : (f : ℕ → ℕ) → ({}f 0 ≤ 1) → f 0 ≤ 1
arguments = grind arith

deep : (b : Bool) → {}not (not b) ≡ b
deep = grind arith steps 1000000

cases : ({} : ℕ) → {}0 ≤ {}0
cases = grind arith steps 400000
",
        list("x"),
        list("y"),
        (0..30)
            .map(|i| format!("1 ≤ len (drop1 (f {i})) → "))
            .collect::<String>(),
        (0..300)
            .map(|i| format!("(x{i} : ℕ) → "))
            .collect::<String>(),
        "ℕ → ".repeat(70),
        (0..12).map(|i| format!("x{i} y{i} ")).collect::<String>(),
        (0..12).map(|i| format!("x{i} + ")).collect::<String>(),
        (0..12)
            .map(|i| format!("(x{i} - y{i}) + y{i} + "))
            .collect::<String>(),
    );
    let said = report("named-limits", &text);
    for (name, words) in [
        ("pairs", "does not follow"),
        ("unrolled", "limit of splits in one case"),
        ("deep", "limit of depth for a case split"),
    ] {
        assert!(said[name].2.contains(words), "{name}: {}", said[name].2);
    }
    assert!(!said["deep"].2.contains("lowered"), "{}", said["deep"].2);
    for name in ["arguments", "cases"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// No case is full of instances: one lemma fits 400 pairs, and another brings its own next term.
#[test]
fn a_refusal_tells_why_lemmas_were_left_out() {
    let facts: String = (0..20).map(|i| format!("f {i} ≤ g {i} → ")).collect();
    let text = format!(
        "axiom f : ℕ → ℕ
axiom g : ℕ → ℕ
axiom A : Type 0
axiom s : A → A
axiom w : A → ℕ

pairs : (h : ℕ → ℕ) → ((x y : ℕ) → f x ≤ g y + 100) → {facts}h 0 ≤ 3
pairs = grind arith

chain : (a : A) → ((x : A) → w x ≤ w (s x)) → w a ≤ 3
chain = grind arith

short : (a : A) → ((x : A) → w x ≤ w (s x)) → w a ≤ 3
short = grind arith steps 400000
"
    );
    let said = report("left-out", &text);
    for (name, words) in [("pairs", "limit of ways"), ("chain", "limit of distance")] {
        assert!(said[name].2.contains(words), "{name}: {}", said[name].2);
    }
    // (fewer steps do not lower that limit)
    assert_eq!(said["short"].2, said["chain"].2);
}

/// Goals that hold, or that nothing refutes. Whether `grind` proves them or not, it does not say that they fail, and it ends in words of its own.
#[test]
fn no_goal_that_holds_is_said_to_fail() {
    let goals = [
        "ℕ ⊎ ⊥",
        "Wr",
        "Bool ⊎ Bool",
        "(x : Wr) → Wr",
        "(a : ℕ) → ((1 ≤ 1) × Wr → a ≤ 3) → a ≤ 3",
        "(a : ℕ) → ((Wr → Wr) → a ≤ 3) → a ≤ 3",
        "(x : Em ℕ) → ⊥",
        "(a : ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ x. 1) (λ x. 2) → a ≤ 3",
        "(a b : Unit {0}) → ◌≡◌ {A = Option (Unit {0})} (some a) (some b)",
        "(x y z : Unit {0} ⊎ Unit {0}) → (x ≡ y) ⊎ ((y ≡ z) ⊎ (x ≡ z))",
        "(x y : ℕ) → 1 ≤ expN y",
        "(x : ℕ) → evenb (x + x) ≡ true",
        "(b : ℕ) → b ≤ b * b",
        "(a : ℕ) → sealed a ≤ a",
        "(l : List ℕ) (a : ℕ) → len (put l 0 a) ≡ len l",
        "(X : Type 0) (x y : X) → ((x ≡ y → ⊥) → ⊥) → x ≡ y",
    ];
    for (goal, (status, code, words)) in each("holds", "arith", &goals) {
        assert!(
            status == "admitted" || (code.starts_with("grind-") && code != "grind-goal-fails"),
            "{goal}: {words}"
        );
    }
    // (a hypothesis that the text cannot name is not read, and holds all the same)
    let said = report(
        "unnamed",
        "unnamed : (a : ℕ) → a ≤ 3 → a < 4\nunnamed a _ = grind arith\n",
    );
    assert_eq!(said["unnamed"].1, "grind-not-looked-into");
}

#[test]
fn what_it_says_where_it_does_not_prove() {
    let said = report(
        "words",
        "keep : (a b : ℕ) → a < b → ℕ
keep a b h = 0

not-looked-into : (y : ℕ) → 1 ≤ expN y
not-looked-into = grind arith

marked : (a b : ℕ) → a ≡ b → b ≤ a
marked a b e = grind (arith, ← e)

few-steps : (c d : Color) → code c ≡ code d → c ≡ d
few-steps = grind arith steps 10

recursion : ℕ → ℕ
recursion zero = 0
recursion (suc n) = keep (recursion n) 1 (grind arith)

no-values : (X : Type 0) → X
no-values = grind arith

data Ev : ℕ → Type 0 where
  start : Ev 0
  next : (n : ℕ) → Ev n → Ev (suc (suc n))

none-to-check : Ev 4
none-to-check = grind arith

value : (o : Option ℕ) (a : ℕ) → o ≡ some a → (u : ℕ) × (o ≡ some u) × (u ≤ 3)
value = grind arith

value-written : (n : ℕ) → (m : ℕ) × (n < m) × (m < n + 40)
value-written n = (n + 1, grind arith, grind arith)

over-the-interval : (a : ℕ) → (i : 𝕀) → a ≤ a
over-the-interval = grind arith

any : {n : ℕ} → n ≤ n → ℕ
any p = 0

not-determined : ℕ
not-determined = any (grind arith)

data Box (n : ℕ) : Type 0 where
  box : Box n

ill-typed : (t : (f : ℕ → ℕ) → ex (f 0)) (g : ℕ → ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ x. 0) (λ x. x) → g (t (λ x. 0)) ≡ g (t (λ x. x))
ill-typed = grind arith
",
    );
    for (name, code, words) in [
        (
            "not-looked-into",
            "grind-not-looked-into",
            "`grind` found no proof. It did not look into `expN y`, so these may not break the goal",
        ),
        ("marked", "grind-mark-on-an-entry", "take the mark off"),
        (
            "over-the-interval",
            "grind-outside-the-fragment",
            "it met a function of a dimension or of a face",
        ),
        (
            "not-determined",
            "grind-goal-is-not-determined",
            "`grind`: ",
        ),
        (
            "ill-typed",
            "grind-not-looked-into",
            "so these may not break the goal",
        ),
        (
            "no-values",
            "grind-goal-fails",
            "change the statement, or bring in a hypothesis that makes it hold",
        ),
        (
            "none-to-check",
            "grind-not-looked-into",
            "`grind` found no proof of `Ev 4`; list a lemma or a constructor that proves it",
        ),
        (
            "value",
            "grind-outside-the-fragment",
            "found no value for it at which it proves the later fields; write each value",
        ),
        (
            "few-steps",
            "grind-count-met",
            "`grind` stopped at its own limit of 10 steps (`steps n` at the end of a call of `grind` sets it, up to 12800000)",
        ),
        (
            "recursion",
            "grind-goal-fails",
            "does not follow as it is posed here, where nothing but the type is known of `recursion n`",
        ),
    ] {
        assert_eq!(said[name].1, code, "{name}: {}", said[name].2);
        assert!(said[name].2.contains(words), "{name}: {}", said[name].2);
    }
    assert_eq!(said["value-written"].0, "admitted");
}

/// What does not unfold is named in a row and at a count, also behind an abbreviation and in a field.
#[test]
fn what_does_not_unfold_is_named_where_it_was_read() {
    let said = report(
        "named",
        "twice : ℕ → ℕ
twice n = n + n

thrice : ℕ → ℕ
thrice n = n + n + n

record Given : Type 0 where
  x : ℕ
  y : ℕ
  told : y ≡ thrice x

abbrev Goal : Given → Type 0
Goal c = c.y + c.x + c.x ≡ twice c.x + 3 * c.x

row : (c : Given) → Goal c
row c = first_of (grind_qf arith, grind arith)

count : (c : Given) → ((k : ℕ) → twice k ≤ twice (k + 1)) → Goal c
count c h = grind arith

atoms : (c : Given) → c.y ≡ 3 * c.x
atoms c = omega

ceiling : (c : Given) → Goal c
ceiling c = omega steps 5

total : (a b : ℕ) → (a ≤ b) ⊎ (b ≤ a)
total a b = grind arith

a-lemma : (a b : ℕ) → ((n : ℕ) → n ≤ a → n ≤ b) → a + b ≤ b
a-lemma a b h = omega (total (twice a) b)
",
    );
    let argument = "an `unfolding` line may name them: `twice`";
    let told = &said["a-lemma"].2;
    assert!(told.trim_end().ends_with(argument), "{told}");
    let first = "an `unfolding` line may name them: `twice`";
    assert!(said["ceiling"].2.contains(first), "{}", said["ceiling"].2);
    let atom = "an `unfolding` line may name them: `thrice`";
    assert!(said["atoms"].2.contains(atom), "{}", said["atoms"].2);
    for name in ["row", "count"] {
        let told = &said[name].2;
        let line = told.split("an `unfolding` line may name them: ").nth(1);
        let both = |it: &str| it.contains("`twice`") && it.contains("`thrice`");
        assert!(line.is_some_and(both), "{name}: {told}");
    }
}

/// A `let` or a `where` bars no guess of `search` at a proposition that shows.
#[test]
fn a_named_proposition_bars_no_guess() {
    let said = report(
        "named-guess",
        "record Mono (f : ℕ → ℕ) : Type 0 where
  mono : (a b : ℕ) → a ≤ b → f a ≤ f b

comp : (g f : ℕ → ℕ) → Mono g → Mono f → Mono (λ x. g (f x))
comp g f p q = record { mono = λ a b h. p.mono (f a) (f b) (q.mono a b h) }

in-a-let : (f g : ℕ → ℕ) → Mono g → Mono f → Mono (λ x. g (f x))
in-a-let f g p q = let r : Mono (λ x. g (f x)) = search comp in r

in-where : (f g : ℕ → ℕ) → Mono g → Mono f → Mono (λ x. g (f x))
in-where f g p q = r
  where
    r : Mono (λ x. g (f x))
    r = search comp
",
    );
    for name in ["in-a-let", "in-where"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// `first_of (x, y)` is `x` wherever `x` passes, at its default, at few steps and at more: a call's last tries go by its own text.
#[test]
fn a_call_in_a_row_does_what_it_does_alone() {
    let mut text = String::from(
        "record Mono (f : ℕ → ℕ) : Type 0 where
  mono : (a b : ℕ) → a ≤ b → f a ≤ f b

comp : (g f : ℕ → ℕ) → Mono g → Mono f → Mono (λ x. g (f x))
comp g f p q = record { mono = λ a b h. p.mono (f a) (f b) (q.mono a b h) }

abbrev add : ℕ → ℕ → ℕ
add a zero = a
add a (suc b) = suc (add a b)

axiom add-is : (a b : ℕ) → add a b ≡ b + a

",
    );
    // (the goal, its variables, the call, one that finds nothing there, and whether the call needs its last tries)
    let all = [
        (
            "(c : Bool) (g : Bool → Bool) → c ≡ true → either c (λ x. elim x [ true ↦ false | false ↦ true ]) g true ≡ false",
            "c g e",
            ["grind", "omega"],
            false,
        ),
        (
            "(Q : ℕ → ℕ → Type 0) (k : ℕ) → ((m : ℕ) → m < k → (x : ℕ) × Q m x) → ((m : ℕ) → k ≤ m → (x : ℕ) × Q m x) → (n : ℕ) → (x : ℕ) × Q n x",
            "Q k low high",
            ["grind", "assumption"],
            true,
        ),
        (
            "(f g : ℕ → ℕ) → Mono g → Mono f → Mono (λ x. g (f x))",
            "f g p q",
            ["search comp", "assumption"],
            true,
        ),
        (
            "(f : ℕ → ℕ) (x : ℕ) (l : List ℕ) → each f (x ∷ l) ≡ f x ∷ each f l",
            "f x l",
            ["simp add-is", "omega"],
            true,
        ),
        (
            "(a b : ℕ) → add (add a b) 0 ≡ b + a",
            "a b",
            ["omega add-is", "assumption"],
            true,
        ),
        (
            "(a b : ℕ) → add (add a b) 0 ≡ b + a",
            "a b",
            ["omega (add-is, add)", "assumption"],
            true,
        ),
        (
            "(f g : ℕ → ℕ) (y : ℕ) → f ≡ g → (w : f y ≡ y) → w ≡ (λ i. w i)",
            "f g y c w",
            ["simp c", "omega"],
            true,
        ),
        (
            "(a b : ℕ) → a ≤ b → a < b + 1",
            "a b h",
            ["grind", "assumption"],
            false,
        ),
    ];
    for (k, (goal, xs, [x, y], _)) in all.iter().enumerate() {
        for (how, x) in [
            ("usual", x.to_string()),
            ("few", format!("{x} steps 100000")),
            ("more", format!("{x} steps 20000000")),
        ] {
            let alone = format!("alone-{how}-{k}");
            text += &format!("{alone} : {goal}\n{alone} {xs} = {x}\n\n");
            for (at, row) in [
                ("first", format!("{x}, {y}")),
                ("between", format!("{y}, {x}, {y}")),
                ("inside", format!("first_of ({x}, {y}), {y}")),
                ("last", format!("{y}, {x}")),
            ] {
                let it = format!("{at}-{how}-{k}");
                text += &format!("{it} : {goal}\n{it} {xs} = first_of ({row})\n\n");
                text += &format!("same-{it} : {it} ≡ {alone}\nunfolding {it} {alone}\n");
                text += &format!("same-{it} = refl\n\n");
            }
        }
    }
    text += "vain : (f : ℕ → ℕ) (a : ℕ) → sealed a ≡ f a\nvain f a = grind steps 100000\n";
    let said = report("as-alone", &text);
    assert!(!said["vain"].2.contains("last tries"), "{}", said["vain"].2);
    for (k, it) in all.iter().enumerate() {
        for (how, passes) in [("usual", true), ("few", !it.3), ("more", true)] {
            for at in ["alone", "first", "between", "inside", "last"] {
                let (name, same) = (format!("{at}-{how}-{k}"), format!("same-{at}-{how}-{k}"));
                assert_eq!(
                    said[&name].0 == "admitted",
                    passes,
                    "{name}: {}",
                    said[&name].2
                );
                let told = said[&name].2.contains("left out its last tries");
                assert!(told == !passes || at != "alone" && !passes, "{name}");
                let same = said.get(&same).filter(|_| passes);
                assert!(same.is_none_or(|it| it.0 == "admitted"), "{name}: {same:?}");
            }
        }
    }
}

/// A row's refusal does not hide that a later call gave up; where values end the row, nothing is said of an earlier one.
#[test]
fn a_row_tells_which_call_gave_up() {
    let said = report(
        "gave-up",
        "later : (f : ℕ → ℕ) → ((n : ℕ) → f n ≤ f (n + 1)) → f 0 ≤ f 2
later = first_of (grind_qf arith, grind arith steps 10)

fails : (a b : ℕ) → a ≤ b
fails = first_of (grind arith steps 10, grind arith)

abbrev OneOf : ℕ → ℕ → Type 0
OneOf n zero = n ≡ 0
OneOf n (suc k) = OneOf n k ⊎ (n ≡ suc k)

deep : (n : ℕ) → OneOf n 62 → n ≤ 62
deep n h = first_of (omega, grind arith)
",
    );
    let line = "also tried: `grind` stopped at its own limit of depth for a case split";
    assert!(said["deep"].2.contains(line), "{}", said["deep"].2);
    let (_, code, told) = &said["later"];
    assert!(code.starts_with("grind-qf-"), "{code}");
    let line = "also tried: `grind` stopped at its own limit of 10 steps";
    assert!(told.contains(line), "{told}");
    let (_, code, told) = &said["fails"];
    assert_eq!(code, "grind-goal-fails");
    assert!(!told.contains("also tried"), "{told}");
}

/// At a field that is a value `grind` names `grind_qf`, which serves where a hypothesis is wanted at a variable of the goal's; but not if
/// it has made that call itself.
#[test]
fn at_a_value_it_names_the_call_on_facts_alone() {
    let text = |call: &str| {
        format!(
            "abbrev Filled : (ℕ → Option ℕ) → ℕ → (lo hi : ℕ) → Type 0
Filled f k lo hi = (n : ℕ) → lo ≤ n → n < hi → (x : ℕ) × (f n ≡ some x) × x < k

whole : (f : ℕ → Option ℕ) (k a b c : ℕ) → Filled f k a b → Filled f k b c → Filled f k a c
whole f k a b c p q = {call} arith

bound : (f : ℕ → Option ℕ) (k a b c : ℕ) → Filled f k a b → Filled f k b c → Filled f a a c
bound f k a b c p q n lo hi = {call} arith

tried : (f : ℕ → Option ℕ) (k a b c : ℕ) → Filled f k a b → Filled f k b c → Filled f k a c
tried f k a b c p q = first_of ({call} arith, assumption)

brief : (f : ℕ → Option ℕ) (k a b c : ℕ) → Filled f k a b → Filled f k b c → Filled f a a c
brief f k a b c p q = {call} arith steps 100000
"
        )
    };
    let said = report("a-value", &text("grind"));
    let names = ["bound", "brief"].map(|it| said[it].2.contains("try `grind_qf`"));
    assert_eq!(
        ([&*said["whole"].0, &*said["tried"].0], names),
        (["admitted"; 2], [false, true]),
        "{said:?}"
    );
    let facts = report("a-value-facts", &text("grind_qf"));
    assert_eq!(facts["whole"].0, "admitted");
    assert!(
        !facts["bound"].2.contains("try `grind_qf`"),
        "{:?}",
        facts["bound"]
    );
}

/// Texts on which it has panicked, or written a term that the kernel refused. Each is proved, or refused in `grind`'s own words.
#[test]
fn it_ends_in_a_proof_or_in_words_of_its_own() {
    let said = report(
        "odd",
        "abbrev F : ℕ → Type 0
F k = Bool

data E {ℓ} : Type ℓ where
  one : E
  two : E

abbrev choose {ℓ} : Bool → E {ℓ}
choose true = one
choose false = two

data V : ℕ → Type 0 where
  v1 : V 0
  v2 : V 0

some-bool : (n : ℕ) → 0 ≤ sealed n → (m : Bool) × (m ≡ m)
some-bool n h = (true, refl)

abbrev K : ℕ → Bool → Type 0
K n m = sealed n ≤ 4

-- a type that names a variable of another branch
t1 : (a b c : Option Bool) → ((k : ℕ) → ◌≡◌ {A = Option (F k)} a b → ◌≡◌ {A = Option (F k)} b a) × ((a ≡ c) → (c ≡ b) → a ≡ b)
t1 a b c = grind arith

t2 : (a b c : Option Bool) (g : Option Bool → ℕ) → ((k : ℕ) → ◌≡◌ {A = Option (F k)} a b → g a ≤ g b) × ((n : ℕ) → (a ≡ c) → (c ≡ b) → g a ≤ g b)
t2 a b c g = grind arith

-- one name at two levels
t3 : (b c : Bool) → b ≡ c → (choose {0} b ≡ choose {0} c) × (choose {1} b ≡ choose {1} c)
t3 b c h = grind arith

t4 : (f : Type 0 → ℕ) (g : Type 1 → ℕ) (A : Type 0) (B : Type 1) → A ≡ E {0} → B ≡ E {1} → (f A ≤ f (E {0})) × (g B ≤ g (E {1}))
t4 f g A B p q = grind arith

-- two constructors of an indexed family
t5 : (n : ℕ) → ◌≡◌ {A = V 0} v1 v2 → n ≤ n + 1
t5 n h = grind arith

t6 : (n : ℕ) → sealed n ≤ 3 → (m : Bool) × K n m
t6 n h = grind (arith, some-bool)

-- an equation that holds its own side
t7 : (a : ℕ) (xs ys : List ℕ) → xs ≡ a ∷ xs → ys ≡ a ∷ ys → xs ≡ ys
t7 a xs ys p q = grind arith
",
    );
    for name in ["t1", "t2", "t3", "t4", "t5", "t6", "t7"] {
        let (status, code, words) = &said[name];
        assert!(
            status == "admitted" || (code.starts_with("grind-") && code != "grind-goal-fails"),
            "{name}: {words}"
        );
    }
}

/// A lemma that ends in `x ≡ y` is asked where two terms are wanted equal, but not where these have another type than `x`.
#[test]
fn a_lemma_is_not_taken_at_terms_of_another_type() {
    let said = report(
        "other-type",
        "abbrev same : List ℕ → List ℕ → Bool
same [] [] = true
same [] (_ ∷ _) = false
same (_ ∷ _) _ = false

same-sound : (l m : List ℕ) → same l m ≡ true → l ≡ m
same-sound [] [] e = refl
same-sound [] (_ ∷ _) e = absurd (grind arith)
same-sound (_ ∷ _) m e = absurd (grind arith)

k1 : (n : Type 0 → ℕ) → n (ℕ × ℕ) ≤ 3 → n (ℕ × Bool) ≤ 3
k1 n h = grind (arith, same-sound)

k2 : (n : Type 0 → ℕ) → n ℕ ≤ 3 → n Bool ≤ 3
k2 n h = grind (arith, same-sound)

k3 : (n : Path (Type 0) ℕ ℕ → ℕ) (p : Path (Type 0) ℕ ℕ) → n (λ i. ℕ) ≤ 3 → n (λ i. p i) ≤ 3
k3 n p h = grind (arith, same-sound)

abbrev two : Bool → ℕ
two true = 0
two false = 1

k4 : (fe : (f g : ℕ → ℕ) → f 1 ≡ g 1 → f ≡ g) (n : (Bool → ℕ) → ℕ) → n (λ b. suc (two b)) ≤ 3 → n (λ b. suc (suc (two b))) ≤ 3
k4 fe n h = grind (arith, fe)

record One : Type 0 where
  c : ℕ

record Other : Type 0 where
  d : ℕ

k5 : (re : (r s : One) → r.c ≡ s.c → r ≡ s) (n : Other → ℕ) → n (record { d = 1 }) ≤ 3 → n (record { d = 2 }) ≤ 3
k5 re n h = grind (arith, re)

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A 0
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev hd : Vec ℕ 1 → ℕ
hd (vcons a _) = a

k6 : (re : (v w : Vec ℕ 1) → evenb (hd v) ≡ evenb (hd w) → v ≡ w) (n : Vec Bool 1 → ℕ) → n (vcons true vnil) ≤ 3 → n (vcons false vnil) ≤ 3
k6 re n h = grind (arith, re)

k8 : (te : (A B : Type 0) (x : A) (y : B) → A ≡ B) (n : (Type 0 → Type 0) → ℕ) → n List ≤ 3 → n Option ≤ 3
k8 te n h = grind (arith, te)

abbrev hh : (Bool ⊎ ℕ) → ℕ
hh (inl b) = two b
hh (inr m) = m

k9 : (re : (r s : (ℕ ⊎ ℕ) × (Bool ⊎ ℕ)) → hh r.1 ≡ hh s.1 → r ≡ s) (n : ((ℕ ⊎ ℕ) × (ℕ ⊎ ℕ)) → ℕ) → n (inl 1, inl 1) ≤ 3 → n (inl 2, inl 2) ≤ 3
k9 re n e = grind (arith, re)

-- one function at two types joins their classes
k7 : (u : ℕ → ℕ) (v : Bool → Bool) → u ≡ (λ x. x) → v ≡ (λ x. x) → v ≡ (λ b. not b) → u 1 ≡ 2
k7 u v a b c = grind arith
",
    );
    for name in ["k1", "k2", "k3", "k4", "k5", "k6", "k7", "k9"] {
        let (_, code, words) = &said[name];
        assert!(code.starts_with("grind-"), "{name}: {words}");
    }
    // (not at `List` and `Option` themselves, but at what they give for a new variable)
    assert_eq!(said["k8"].0, "admitted", "{}", said["k8"].2);
}

/// An equation between types, or one constructor at two types, may bring terms of two types together. Nothing is computed at the wrong one.
#[test]
fn terms_of_two_types_are_not_taken_for_each_other() {
    let said = report(
        "two-types",
        "record One : Type 0 where
  c : ℕ

abbrev less : ℕ → ℕ
less zero = 0
less (suc n) = n

abbrev hd : List ℕ → ℕ
hd [] = 0
hd (a ∷ _) = less a

data I (A : Type 0) : ℕ → Type 0 where
  i0 : I A 0
  i1 : A → I A 0

abbrev iz : I ℕ 0 → ℕ
iz i0 = 0
iz (i1 a) = less a

shut : Option ℕ → ℕ
shut none = 0
shut (some x) = less x

shut-some : (x : ℕ) → shut (some x) ≡ less x
unfolding shut
shut-some x = refl

q1 : (e : ℕ ≡ Bool) (h : (X : Type 0) → X) → h (List Bool) ≡ true ∷ [] → hd (h (List ℕ)) ≤ 3
q1 e h k = grind arith

q2 : (r : One) (h : (X : Type 0) → X) (e : One ≡ Pt) → r ≡ h One → h Pt ≡ record { x = 1; y = 2 } → 1 ≤ 0
q2 r h e a b = grind arith

q3 : (x : I ℕ 0) (y : I Bool 0) → x ≡ i0 → y ≡ i0 → y ≡ i1 true → iz x ≤ 3
q3 x y a b c = grind arith

q4 : (c : Color) (h : (X : Type 0) → X) (e : Color ≡ List ℕ) → c ≡ h Color → h (List ℕ) ≡ 1 ∷ [] → 1 ≤ 0
q4 c h e a b = grind arith

q5 : (x : ℕ) (y : ℕ → ℕ) (v : I ℕ (y 1)) (h : (X : Type 0) → X) (e : ℕ ≡ (ℕ → ℕ)) → x ≡ h ℕ → y ≡ h (ℕ → ℕ) → 1 ≤ 0
q5 x y v h e a b = grind arith

q6 : (e : ℕ ≡ (ℕ → ℕ)) (h : (X : Type 0) → X) → h (ℕ → ℕ) ≡ (λ x. x) → h ℕ + 1 ≤ 5 → h (Option (ℕ → ℕ)) ≡ some (λ x. x) → shut (h (Option ℕ)) ≤ 3
q6 e h a b c = grind (arith, shut-some)
",
    );
    for name in ["q1", "q2", "q4", "q5", "q6"] {
        let (_, code, words) = &said[name];
        assert!(code.starts_with("grind-"), "{name}: {words}");
    }
    // (its hypotheses on `y` clash)
    assert_eq!(said["q3"].0, "admitted", "{}", said["q3"].2);
}

#[test]
fn grind_qf_decides_from_facts_alone_past_the_counts_of_grind() {
    let said = report(
        "grind_qf",
        "abbrev hd : List ℕ → ℕ
hd [] = 0
hd (x ∷ _) = x

abbrev tl : List ℕ → List ℕ
tl [] = []
tl (_ ∷ l) = l

abbrev pairs : List ℕ → Bool
pairs [] = true
pairs (x ∷ []) = true
pairs (x ∷ y ∷ l) = pairs (y ∷ l)

abbrev Many : (ℕ → ℕ) → ℕ → Type 0
Many f zero = Unit {0}
Many f (suc k) = ((f k ≤ 1) ⊎ (3 ≤ f k)) × Many f k

abbrev nest : ℕ → ℕ → List ℕ
nest zero x = x ∷ []
nest (suc n) x = n ∷ nest n x

a_little : (n : ℕ) → n ≤ n + 1
a_little n = omega arith

both : (f : ℕ → ℕ) (x y : ℕ) → x ≡ y → f y ≤ 3 → f x ≤ 4
both f x y e h = grind_qf arith

deep : (g : List ℕ → ℕ) (x y : ℕ) → x ≤ y → y ≤ x → g (nest 30 x) ≡ g (nest 30 y)
deep g x y p q = grind_qf arith

sums : (f : ℕ → ℕ) → Many f 80 → f 0 ≡ 2 → ⊥
sums f m = grind_qf arith

cases : (l : List ℕ) → 1 ≤ hd (tl (tl l)) → 3 ≤ len l
cases l h = grind_qf arith

peeled : (k : ℕ) → evenb (k + 20) ≡ evenb k
peeled k = grind_qf arith

by_instances : (f : ℕ → ℕ) (c i : ℕ) → ((n : ℕ) → n < c → f n ≤ 3) → i + 1 < c → f i + f (i + 1) ≤ 6
by_instances f c i h p = grind_qf (arith, h i, h (i + 1))

-- instances of `x ≡ y → P y → P x`, `(P → Q) → P → Q` and the first goal above, at types and terms that bind
i1 : (f : ℕ → ℕ) (x y : ℕ) → x ≡ y → ((n : ℕ) → f n ≤ y) → (n : ℕ) → f n ≤ x
i1 f x y e h = grind_qf arith

i2 : (x y : ℕ) → x ≡ y → ((n : ℕ) × (n ≤ y)) → (n : ℕ) × (n ≤ x)
i2 x y e h = grind_qf arith

i3 : (f : ℕ → ℕ) (Q : Type 0) → (((n : ℕ) → f n ≤ 3) → Q) → ((n : ℕ) → f n ≤ 3) → Q
i3 f Q h p = grind_qf arith

i4 : (f : ℕ → ℕ) (P : Type 0) → (P → (n : ℕ) → f n ≤ 3) → P → (n : ℕ) → f n ≤ 3
i4 f P h p = grind_qf arith

i5 : (P Q R : ℕ → Type 0) (x y : ℕ) → x ≡ y → ((P x → Q x) → R x) → (P y → Q y) → R y
i5 P Q R x y e h p = grind_qf arith

i6 : (P : Type 0) → (P → Wr) → P → Wr
i6 P h p = grind_qf arith

i7 : (g : (ℕ → ℕ) → ℕ) (y : ℕ) → 0 ≡ y → g (λ a. g (λ b. g (λ c. pick (evenb y) (a + b + c) 1))) ≡ g (λ a. g (λ b. g (λ c. c + b + a)))
i7 g y e = grind_qf arith

i8 : (f : ℕ → ℕ) (x y : ℕ) (G : Type 0) → x ≤ y → y ≤ x → ((m : ℕ) → f m ≤ x) → (((m : ℕ) → f m ≤ y) → G) → G
i8 f x y G p q h g = grind_qf arith

i9 : (P Q R G : Type 0) → (P → Q → R) → ((Q → R) → G) → P → G
i9 P Q R G a b c = grind_qf arith

i10 : (y : ℕ) (G P : Type 0) → 0 ≡ y → (P → (m : ℕ) × (m ≤ 0)) → P → (((m : ℕ) × (m ≤ y)) → G) → G
i10 y G P e h p g = grind_qf arith

i11 : (x y : ℕ) → suc x ≤ y → y ≤ suc x → evenb (suc x) ≡ evenb y
i11 x y p q = grind_qf arith

i12 : (j : (ℕ → ℕ) → ℕ) (k : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ) → j (λ b. k (λ a. a + x) b + 0) ≡ j (λ b. k (λ a. x + a) b)
i12 j k x = grind_qf arith

abbrev dbl : ℕ → ℕ
dbl zero = 0
dbl (suc n) = suc (suc (dbl n))

abbrev First : Type 0 → (B : Type 0) → B → Type 0
First A B b = A

away : (P Q : Type 0) → ((p : P) → First Q P p) → P → Q
away P Q h p = grind_qf arith

eta : (f : Below → ℕ) (a : Below) → f a ≤ 3 → f (record { n = a.n; bound = a.bound; holds = a.holds }) ≤ 3
eta f a h = grind_qf arith

cyclic : (x : ℕ) (b : Bool) (G : Type 0) → x ≡ suc (dbl x) → (b ≡ true → G) → (b ≡ false → G) → G
cyclic x b G e p q = grind_qf arith

twice : (k : ℕ) → dbl (dbl (k + 3)) ≡ dbl (dbl k) + 12
twice k = grind_qf arith

after : (f g : ℕ → ℕ) (G : Type 0) → (((n : ℕ) → g n ≤ 2) → (n : ℕ) → f n ≤ 1) → (((n : ℕ) → f n ≤ 2) → G) → ((n : ℕ) → g n ≤ 1) → G
after f g G p q r = grind_qf arith

idle : (f : ℕ → ℕ) (b : Bool) → ((a c : ℕ) → f a ≡ f c → a ≡ c) → (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ) → pick b x0 x1 ≤ x0 + x1 + x9
idle f b h = grind_qf arith

turned : (R : ℕ → ℕ → Type 0) → ((a b : ℕ) → R a b) → (y x : ℕ) → R x y
turned R h = grind_qf arith

ring : (l : List ℕ) → l ≡ 1 ∷ l → get l 40 ≡ 1
ring l e = grind_qf arith

record Above (h : ℕ → ℕ) : Type 0 where
  tower : Tower h 30
  ok : h 1 ≡ 0

shared : (h : ℕ → ℕ) → Above h → h 1 ≤ 0
shared h r = grind_qf arith

tower : (h : ℕ → ℕ) → Tower h 30 → (b : Bool) → pick b (h 0) 1 ≤ 1
tower h t b = grind_qf arith steps 100000

wide : (h : ℕ → ℕ) (G : Type 0) → Tower h 30 → G
wide h G t = grind_qf arith steps 100000

half : (f g : ℕ → ℕ) (G : Type 0) → ((n : ℕ) → f n ≤ 1) → ((f 0 ≤ 1 → (n : ℕ) → f n ≤ 2) → ((n : ℕ) → g n ≤ 2) → G) → G
half f g G p q = grind_qf arith

settled : (x y : ℕ) (G H : Type 0) → x ≤ y → ((x ≤ y → H → H) → G) → G
settled x y G H = grind_qf arith steps 20000

itself : (l : List ℕ) (x : ℕ) (G : Type 0) → ((l ≡ x ∷ l → l ≡ x ∷ l) → G) → G
itself l x G = grind_qf arith steps 20000

chase : (l m : List ℕ) → l ≡ 1 ∷ l → (m ≡ l) ⊎ (m ≡ l → ⊥)
chase l m = grind_qf arith

second : (b : Bool) (G H : Type 0) → (G → H) ⊎ (b ≡ true → b ≡ true)
second = grind_qf arith

trivial : (x y : ℕ) → (x ≤ y → Unit {0}) ⊎ ⊥
trivial = grind_qf arith

valued : (Q G : Type 0) → ℕ ⊎ Q → (ℕ → G) → (Q → G) → Pt → G × (Pt ⊎ Q)
valued Q G = grind_qf arith

inside : (A B C D G : Type 0) → (((A → B) → C) → G) → ((D → D → D → D) → C) → G
inside A B C D G = grind_qf arith

product : (a b c d e f g h i : ℕ) → (a + b + c + d + e + f + g + h + i) * (a + b + c + d + e + f + g + h + 1) ≡ (h + g + f + e + d + c + b + a + 1) * (i + h + g + f + e + d + c + b + a)
product a b c d e f g h i = grind_qf arith

sided : (f : ℕ ⊎ ℕ → ℕ) (s : ℕ ⊎ ℕ) (x : ℕ) → s ≡ inr x → 3 ≤ x → x ≤ 2
sided f s x e h = grind_qf arith

abbrev power : ℕ → ℕ → ℕ
power x zero = x
power x (suc n) = x * power x n

unopened : (a b c : ℕ) → c ≡ power (a + b) 20 → c ≤ power (a + b) 20
unopened a b c e = grind_qf arith steps 100000

proofs : (x y : ℕ) (p q : x ≤ y) → p ≡ q
proofs x y p q = grind_qf arith

types : ℕ ≡ Bool → ⊥
types e = grind_qf arith

too_far : (k : ℕ) → evenb (k + 1002) ≡ evenb k
too_far k = grind_qf arith

general : (f : ℕ → ℕ) → ((n : ℕ) → f n ≤ 3) → f 0 ≤ 3
general f h = grind_qf arith

unrolls : (l : List ℕ) → 1 ≤ hd l → pairs l ≡ true
unrolls l h = grind_qf arith

fails : (x y : ℕ) → x ≤ y → y ≤ x
fails x y h = grind_qf arith

lemma : (x : ℕ) → x ≤ x + 1
lemma x = grind_qf (arith, a_little)

short : (f : ℕ → ℕ) → Many f 80 → f 0 ≡ 2 → ⊥
short f m = grind_qf arith steps 500
",
    );
    for name in [
        "both",
        "deep",
        "sums",
        "cases",
        "peeled",
        "by_instances",
        "i1",
        "i2",
        "i3",
        "i4",
        "i5",
        "i6",
        "i7",
        "i8",
        "i9",
        "i10",
        "i11",
        "i12",
        "away",
        "eta",
        "cyclic",
        "twice",
        "after",
        "idle",
        "ring",
        "unopened",
        "too_far",
        "valued",
        "inside",
        "product",
        "second",
        "trivial",
        "itself",
        "settled",
        "shared",
        "tower",
    ] {
        let (status, _, words) = &said[name];
        assert_eq!(status, "admitted", "{name}: {words}");
    }
    for (name, code) in [
        ("general", "grind-qf-beyond-the-fragment"),
        ("proofs", "grind-qf-beyond-the-fragment"),
        ("types", "grind-qf-beyond-the-fragment"),
        ("unrolls", "grind-qf-not-from-the-facts"),
        ("turned", "grind-qf-beyond-the-fragment"),
        ("half", "grind-qf-beyond-the-fragment"),
        ("fails", "grind-goal-fails"),
        ("sided", "grind-goal-fails"),
        ("lemma", "grind-qf-lemma-in-the-list"),
        ("short", "grind-count-met"),
        ("wide", "grind-qf-not-from-the-facts"),
        ("chase", "grind-qf-not-from-the-facts"),
    ] {
        let (_, its, words) = &said[name];
        assert_eq!(its, code, "{name}: {words}");
        assert!(words.contains("`grind_qf`"), "{name}: {words}");
    }
}

#[test]
fn a_probe_of_grind_offers_the_call_of_grind_qf() {
    let text = "bound : (f : ℕ → ℕ) (c : ℕ) → ((n : ℕ) → n < c → f n ≤ 3) → (i : ℕ) → i + 1 < c → f i + f (i + 1) ≤ 6
bound f c h = {! grind arith !}

facts : (f : ℕ → ℕ) (x y : ℕ) → x ≡ y → f y ≤ 3 → f x ≤ 4
facts f x y e h = {! grind !}

value : (n : ℕ) → (m : ℕ) × (n < m)
value n = {! grind arith !}

hidden : (f : ℕ → ℕ) (grind_qf y : ℕ) → grind_qf ≡ y → f y ≤ 3 → f grind_qf ≤ 4
hidden f grind_qf y e h = {! grind arith !}

unbound : {n : ℕ} (f : ℕ → ℕ) → ((m : ℕ) → f m ≤ 3) → f n ≤ 3
unbound f h = {! grind arith !}

helper : (x : ℕ) → sealed x ≤ x + 1
helper x = {! grind go !}
  where
    go : (k : ℕ) → sealed k ≤ k
    go k = unfold sealed in omega arith

two : (x y : ℕ) → sealed x + size (y ∷ []) ≤ x + 1
two x y = {! grind (arith, one, other) !}
  where
    one : (k : ℕ) → sealed k ≤ k
    one k = unfold sealed in omega arith
    other : (k : ℕ) → size (k ∷ []) ≤ 1
    other k = unfold size in omega arith

before : (f : ℕ → ℕ) (k : ℕ) → ((j : ℕ) → 0 < j → (n : ℕ) → f n ≤ j) → 0 < k → (x : ℕ) → f x ≤ k
before f k h p x = {! grind arith !}

behind : (x : ℕ) → sealed x ≤ x + 1
behind x = {! grind (arith, go) !}
  where
    go : (j : ℕ) → 0 < j → (k : ℕ) → sealed k ≤ k + j
    go j p k = unfold sealed in omega arith

made : (f : ℕ → ℕ) → ((n : ℕ) → f n ≤ 3) → (x : ℕ) → ℕ
made f h x = let p : f (unfold sealed in sealed x) ≤ 3 = {! grind arith !} in 0

bound-by-let : (x : ℕ) → sealed x ≤ x + 1
bound-by-let x = let go : (j : ℕ) → 0 < j → (k : ℕ) → sealed k ≤ k + j = λ j p k. unfold sealed in omega arith in {! grind (arith, go) !}

implicit : (m : ℕ) {n : ℕ} → n ≤ n + m
implicit = {! grind arith !}

at-last : (g : ℕ → ℕ) (c : Bool) (a : ℕ) → ((n : ℕ) → g (elim c [ true ↦ n + 1 | false ↦ n + 2 ]) ≤ 3)
    → g (elim c [ true ↦ a + 5 + 1 | false ↦ a + 5 + 2 ]) ≤ 3
at-last g c a h = {! grind arith !}

covers : (f : Color → ℕ) → ((c : Color) → f c ≤ 3) → (c : Color) → f c ≤ 4
covers f h red = omega (arith, h red)
covers f h c = {! grind arith !}

abbrev past : List ℕ → ℕ → ℕ
past [] k = k
past (_ ∷ l) k = suc (past l k)

recurs : (xs : List ℕ) (k : ℕ) → past xs k ≡ len xs + k
recurs [] k = omega arith
recurs (x ∷ xs) k = {! grind (arith, recurs xs) !}

blank : (xs : List ℕ) (k : ℕ) → past xs k ≡ len xs + k
blank [] k = omega arith
blank (x ∷ xs) k = {! grind (arith, blank xs _) !}

abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero x = x
iter f (suc n) x = f (iter f n x)

abbrev ack : ℕ → ℕ → ℕ
ack zero = λ n. suc n
ack (suc m) = λ n. iter (ack m) (suc n) 1

grows : (n x : ℕ) → x ≤ iter suc n x
grows zero x = omega arith
grows (suc n) x = omega (arith, grows n x)

-- without the instance, which names `x`, `grind_qf` comes to compute `ack 7 7`
runs : {x : ℕ} (y : ℕ) → y ≤ 7 → 7 ≤ y → x ≤ iter suc (ack y y) x
runs y p q = {! grind (arith, grows) !}

record C (A : Type 0) : Type 0 where
  tag : ℕ

abbrev tag_of : (A : Type 0) ⦃c : C A⦄ → ℕ
tag_of A ⦃c⦄ = c.tag

mod _ (g : ℕ → ℕ) (small : (n : ℕ) → g n ≤ 3) where
  G : (A : Type 0) ⦃c : C A⦄ → ℕ
  G A = g (tag_of A)

  lemma : (A : Type 0) ⦃c : C A⦄ → G A ≤ 3
  unfolding G
  lemma A = small (tag_of A)

  unnamed : (A : Type 0) ⦃c : C A⦄ → G A ≤ 4
  unnamed A = {! grind (arith, lemma) !}

  named : (A : Type 0) ⦃c : C A⦄ → G A ≤ 4
  named A ⦃c⦄ = {! grind (arith, lemma) !}

plain : (f : ℕ → ℕ) → ((n : ℕ) → f n ≤ 3) → f 0 ≤ 3
plain f h = grind arith

long : (H : (ℕ → ℕ) → ℕ) (b : ℕ) → ((a : ℕ) → H (λ x. elim x [ zero ↦ a | suc m ↦ m ]) ≡ a) → H (λ x. elim x [ zero ↦ b | suc m ↦ m ]) ≡ b
long H b h = {! grind !}

coerced : (B : Type 0) (e : B ≡ (ℕ → ℕ)) (u : B) (a b : ℕ) → ((n : ℕ) → coe 0 1 (i. e i) u n ≡ n) → a ≡ b → coe 0 1 (i. e i) u a ≡ b
coerced B e u a b h p = {! grind !}
";
    let out = run("probed", &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let notes = |name: &str| {
        let all = doc["declarations"].as_array().expect("declarations");
        let its = all.iter().find(|d| d["name"] == name).expect("it is there");
        its["notes"].to_string()
    };
    for (name, says) in [
        (
            "bound",
            "`λ i. grind_qf (h i, h (i + 1))` in place of this call",
        ),
        ("facts", "`grind_qf` in place of this call"),
        ("long", "`grind_qf (h b)` in place of this call"),
        ("coerced", "`grind_qf (h a)` in place of this call"),
        (
            "value",
            "it does not prove the goal from what can be written here",
        ),
        ("at-last", "antt has not tried one, because"),
        ("hidden", "`Prim.grind_qf` in place of this call"),
        ("unbound", "not shown: 1"),
        ("unnamed", "not shown: 1"),
        ("named", "`grind_qf (lemma A ⦃c = c⦄)` in place"),
        ("helper", "`grind_qf (go, go x)` in place"),
        ("two", "`grind_qf (one, other, "),
        ("two", "other y"),
        ("before", "`grind_qf (let x' : 0 < "),
        ("behind", " = λ h. go 1 h x in "),
        ("made", "no call of `grind_qf` to offer"),
        ("bound-by-let", " = λ h. go 1 h x in "),
        ("implicit", "`grind_qf` in place"),
        ("covers", "each note on it holds for one case"),
        ("recurs", "recurs xs k)` in place of this call"),
        ("blank", ". blank xs "),
        ("runs", "it stops at a limit"),
    ] {
        assert!(notes(name).contains(says), "{name}: {}", notes(name));
    }
    assert!(!notes("plain").contains("grind_qf"), "{}", notes("plain"));
}

/// The run without what no text can write keeps the entries that the list writes, and has a share of steps.
#[test]
fn a_probe_does_not_search_long_without_what_the_proof_used() {
    let text = "abbrev half : ℕ → ℕ
half zero = 0
half (suc zero) = 0
half (suc (suc n)) = suc (half n)

abbrev idle : ℕ → ℕ → ℕ
idle k zero = k
idle k (suc n) = idle k n

idle-is : (k n : ℕ) → idle k n ≡ k
idle-is k zero = refl
idle-is k (suc n) = idle-is k n

listed : (n : ℕ) → half n ≡ n / 2
listed zero = grind
listed (suc zero) = grind
listed (suc (suc n)) = {! grind (listed n) !}

applied : (n : ℕ) (g : ℕ → ℕ) (m : ℕ) → g m ≡ 0 → half n ≡ n / 2
applied zero g m e = grind
applied (suc zero) g m e = grind
applied (suc (suc n)) g m e = {! grind (applied n g) !}

unnamed : {n : ℕ} → ((m : ℕ) → half m ≡ m / 2) → suc (half n) ≡ suc (suc n) / 2
unnamed h = {! grind !}

beside : (n : ℕ) {x : ℕ} (y : ℕ) → y ≤ 5 → 5 ≤ y → (half n ≡ n / 2) × (idle x y ≡ x)
beside zero y p q = grind idle-is
beside (suc zero) y p q = grind idle-is
beside (suc (suc n)) y p q = {! grind (idle-is, beside n {x = 0} y p q) !}

computed : {x : ℕ} (y : ℕ) → y ≤ 30000 → 30000 ≤ y → idle x y ≡ x
computed y p q = {! grind idle-is !}

dear : {x : ℕ} (y : ℕ) → y ≤ 1000000 → 1000000 ≤ y → idle x y ≡ x
dear y p q = {! grind idle-is !}
";
    let out = run("probed-short", &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    for (name, most, says) in [
        ("listed", 20_000, "`grind_qf (listed n)` in place"),
        ("applied", 200_000, "(applied n g, applied n g m)` in place"),
        ("unnamed", 200_000, "it does not prove the goal"),
        ("beside", 30_000, "`grind_qf (beside n "),
        ("computed", 200_000, "`grind_qf` in place"),
        ("dear", 200_000, "it stops at a limit"),
    ] {
        let all = doc["declarations"].as_array().expect("declarations");
        let its = all.iter().find(|d| d["name"] == name).expect("it is there");
        let (notes, steps) = (its["notes"].to_string(), &its["steps"]["elaboration"]);
        assert!(notes.contains(says), "{name}: {notes}");
        assert!(steps.as_u64().expect("steps") < most, "{name}: {steps}");
    }
}

#[test]
fn generic_goals_are_proved_from_what_is_at_hand() {
    let said = report(
        "generic",
        "record Ref (F : Type 0) : Type 0 where
  now : F

record Gh (S O : Type 0) : Type 1 where
  requires : S → Type 0
  ensures : S → O → Type 0

abbrev ready : {F A : Type 0} → Gh (Ref F × A) F → F → List A → Type 0
ready g f [] = Unit {0}
ready {F} g f (a ∷ xs) = (s : Ref F) → s.now ≡ f → g.requires (s, a) × ((o : F) → g.ensures (s, a) o → ready g o xs)

record Always {F A : Type 0} (g : Gh (Ref F × A) F) (f : F) : Type 0 where
  at : (xs : List A) → ready g f xs

asks : {F A : Type 0} (g : Gh (Ref F × A) F) (a : Ref F × A) → Always g a.0.now → g.requires a
asks g a h = (h.at (a.1 ∷ []) a.0 refl).0

-- laws that bring new terms without end
record World : Type 1 where
  P : Type 0
  up : P → P
  both : P → P → P
  ent : P → P → Type 0
  size : ℕ → ℕ
  some-size : (n : ℕ) → 1 ≤ size n
  next : (x y : P) → ent x y → ent (up x) (up y)
  twice : (x : P) → ent (up (up x)) (up x)
  more : (x : P) → ent x (up x)
  pair : (x y z : P) → ent x y → ent y z → ent (both x y) (both (up y) z)
  p : P
  q : P
  first : ent p (up q)
  second : ent (up q) (both p q)

record Called (D : List ℕ → Type 0) : Type 0 where
  result : ℕ
  ensures : (xs : List ℕ) × D xs × (result ≡ len xs)

abbrev Many : (ℕ → ℕ) → ℕ → Type 0
Many f zero = Unit {0}
Many f (suc k) = ((f k ≤ 1) ⊎ (3 ≤ f k)) × Many f k

scaled : (i n k : ℕ) → i < n → n * k < 100 → i * k < 100
scaled i n k p q = omega (arith, native.Nat.mul-le-mul_right k (native.Nat.le_of_lt p))

-- a lemma's type variables, inside a pair's type that is written elsewhere
g1 : (F : Type 0) (g : Gh (Ref F × (ℕ × Bool)) F) (f : F) → Always g f → g.requires (record { now = f }, (1, true))
g1 F g f h = grind (arith, asks)

-- beside a record above the goal's universe
g2 : (w : World) (D : List ℕ → Type 0) (c : Called D) (r : ℕ) → r ≡ c.result → (xs : List ℕ) × (r ≡ len xs) × D xs
g2 w D c r e = grind arith

-- by a law of that record, at a term that is not joined to the goal
g3 : (w : World) (b c : ℕ) → w.size b ≤ c → c ≤ 1 → c ≡ 1
g3 w b c h k = grind arith

-- a number that a premise bounds, and another premise's call shows
g4 : (i n k : ℕ) → i < n → n * k < 100 → i * k < 100
g4 i n k p q = grind (arith, scaled)

-- a value in sight, beside many sums
g5 : (D : List ℕ → Type 0) (c : Called D) (f : ℕ → ℕ) → Many f 70 → (xs : List ℕ) × (c.result ≡ len xs) × D xs
g5 D c f m = grind arith

-- a value that is one of a few constants
g6 : (Q : Bool → Type 0) → (Q true → ⊥) ⊎ Q true → Q false → (b : Bool) × Q (not b)
g6 Q h k = grind arith

abbrev When : Bool → Type 0 → Type 0
When true A = A
When false _ = ⊥

-- a value of a type that is a variable
g7 : (A : Type 0) (Q : A → Type 0) (n : ℕ) → (x : A) × Q x × (n ≤ 2) → (x : A) × (n ≤ 3) × Q x
g7 A Q n c = grind arith

-- a value at which the rest computes, once it is written as the constructor that it is known to be
g8 : (b : Bool) (Q : Bool → Type 0) (D : List ℕ → Type 0) (c : Called D) → b ≡ true → Q b → (x : Bool) × Q x × When x ((xs : List ℕ) × D xs × (c.result ≡ len xs))
g8 b Q D c e q = grind arith
",
    );
    for name in ["g1", "g2", "g3", "g4", "g5", "g6", "g7", "g8"] {
        let (status, _, words) = &said[name];
        assert_eq!(status, "admitted", "{name}: {words}");
    }
}

#[test]
fn a_pair_that_asks_for_a_value_is_a_premise_like_another() {
    proves(
        "pairs",
        "arith",
        &[
            "(P : ℕ → Type 0) (n : ℕ) → ((c : ℕ) × P c → n < 5) → (c : ℕ) × P c → n < 6",
            "(P : ℕ → Type 0) (n : ℕ) → ((c : ℕ) × P c → ⊥) → P 3 → n < 6",
            "(P : ℕ → Type 0) (n : ℕ) → P n → ((c : ℕ) × P c) ⊎ (n < 3)",
            "(P : ℕ → Type 0) (Q R : Type 0) → ((c : ℕ) × P c → Q) → (((c : ℕ) × P c → Q) → R) → R",
            "(Q R : Type 0) → (Below → Q) → ((Below → Q) → R) → R",
            // (two instances ask for the same pair)
            "(P : ℕ → Type 0) (f : ℕ → ℕ) → ((i : ℕ) → (c : ℕ) × P c → f i < 9 → f (i + 1) < 5) → (i : ℕ) → (c : ℕ) × P c → f i < 3 → f (i + 1) < 6",
        ],
    );
}

#[test]
fn functions_are_compared_at_a_variable() {
    proves(
        "functions",
        "arith",
        &[
            "(f g : ℕ → ℕ → ℕ → ℕ) → ((x y z : ℕ) → f x y z ≡ g x y z) → f ≡ g",
            "(T : ℕ → Type 0) (f g : (n : ℕ) → T n) → ((n : ℕ) → f n ≡ g n) → f ≡ g",
            "(K : (ℕ → ℕ → ℕ) → ℕ → ℕ) (m : ℕ → ℕ → ℕ) (a b c : ℕ) → a ≡ b → K (λ x y. m x y) a ≡ c → K m b ≡ c",
            "(K : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (a c : ℕ) → a ≡ f c → K (λ x. x + a) ≡ K (λ x. pick true (x + f c) a)",
            "(P : (ℕ → ℕ) → Type 0) (a : ℕ) → P (λ x. x + a) → P (λ x. a + x)",
            "(f : ℕ → ℕ) (l : List ℕ) → each (λ x. f x + 1) l ≡ each (λ x. 1 + f x) l",
            "(f g : ℕ → ℕ) → ((x : ℕ) → f x ≡ g x) → some f ≡ some g",
        ],
    );
    let untrue = [
        "(f g : ℕ → ℕ) (K : (ℕ → ℕ) → ℕ) → f 0 ≡ g 0 → K f ≡ K g",
        "(K : (ℕ → ℕ) → ℕ) → K (λ x. x) ≡ K (λ x. x + 1)",
    ];
    for (goal, (_, code, words)) in each("functions-apart", "arith", &untrue) {
        assert_eq!(code, "grind-not-looked-into", "{goal}: {words}");
    }
}

#[test]
fn what_a_calls_result_holds_is_taken_beside_an_equation() {
    let text = "record Holder : Type 0 where
  it : Below

out : ℕ → Holder
out k = record { it = record { n = 0; bound = 1; holds = omega arith } }

same : (k : ℕ) → out k ≡ out k
same k = refl

t : (k : ℕ) → (out k).it.n < (out k).it.bound
t k = grind (arith, same)
";
    let said = report("result-beside", text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_value_is_read_off_what_an_equation_joins() {
    proves(
        "read-off",
        "arith",
        &[
            "(w : Option (List ℕ)) (b a : List ℕ) → w ≡ some a → (e : List ℕ) × (w ≡ some e)",
            "(l : List ℕ) × (len l ≡ 0)",
            "(w v b : List ℕ) (k j : ℕ) → w ≡ v → v ≡ k ∷ b → (e : List ℕ) × (n : ℕ) × (w ≡ n ∷ e)",
        ],
    );
}

/// The arguments of an `abbrev` for a record type, and earlier fields around a nested record, tell a value; text under its binder does not.
#[test]
fn what_a_record_type_holds_tells_a_value() {
    let said = report(
        "type-holds",
        "abbrev Dvd : ℕ → ℕ → Type 0
Dvd a b = (k : ℕ) × (b ≡ a * k)

abbrev Im : (ℕ → ℕ) → ℕ → Type 0
Im f y = (x : ℕ) × (f x ≡ y)

product : (a b : ℕ) → Dvd a (a * b)
product = grind arith

is_b : (a b : ℕ) → (product a b).0 ≡ b
unfolding product
is_b a b = refl

call : (f : ℕ → ℕ) (a : ℕ) → (a ≤ a) × Im f (f a)
call = grind arith

premise : (f : ℕ → ℕ) (a : ℕ) (S : Type 0) → (Im f (f a) → S) → S
premise = grind arith

nested : (f : ℕ → ℕ) (a : ℕ) → (y : ℕ) × ((y ≡ f a) × ((x : ℕ) × (f x ≡ y)))
nested = grind arith

chain : (a b c : ℕ) → Dvd a b → Dvd b c → (Dvd a c → a ≡ c) → a ≡ c
chain = grind arith

abbrev Pre : List ℕ → List ℕ → Type 0
Pre l m = (k : List ℕ) × (m ≡ l ++ k)

prefix : (a : ℕ) (l m : List ℕ) → Pre (a ∷ l) (a ∷ (l ++ m))
prefix = grind arith

prefix_alone : (a : ℕ) (l m : List ℕ) → Pre (a ∷ l) (a ∷ (l ++ m))
prefix_alone = grind_qf arith

record Times (a b : ℕ) : Type 0 where
  k : ℕ
  is : b ≡ a * k

turned : (a b : ℕ) → Times a (b * a)
turned = grind arith

record Found : Type 0 where
  it : Option (ℕ × ℕ) × ℕ
  s : ℕ
  y : ℕ
  is : it ≡ (some (s, y), 0)

abbrev forced : (c : Found) → (x : ℕ) × (c.it.0 ≡ some (c.s, x))
forced c = search arith

flat : (f : ℕ → ℕ) (a : ℕ) → (x : ℕ) × (f x ≡ f a)
flat = grind arith

facts_alone : (f : ℕ → ℕ) (a : ℕ) → Im f (f a)
facts_alone = grind_qf arith
",
    );
    let proved = ["product", "is_b", "call", "premise", "nested", "chain"];
    for name in proved
        .into_iter()
        .chain(["prefix", "prefix_alone", "turned", "forced"])
    {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    for name in ["flat", "facts_alone"] {
        assert_eq!(said[name].1, "grind-outside-the-fragment", "{name}");
    }
}

#[test]
fn late_numbers_are_tried_in_the_order_met() {
    let pins = [
        ("(k : ℕ) × (k < 3) × (0 < k)", ".0", 1),
        ("(k : ℕ) × (k ≤ 5) × (3 ≤ k)", ".0", 5),
        ("(k : ℕ) × (j : ℕ) × (k ≤ 5) × (j ≤ k)", ".0", 5),
        ("(1 ≤ 3) × (k : ℕ) × (j : ℕ) × (k ≤ 5) × (j ≤ k)", ".1", 0),
    ];
    let each = |(i, (goal, field, is))| {
        format!(
            "abbrev t{i} : {goal}\nt{i} = grind arith\n\npin{i} : t{i}{field} ≡ {is}\npin{i} = refl\n\n"
        )
    };
    let text: String = pins.into_iter().enumerate().map(each).collect();
    let said = report("order-met", &text);
    for i in 0..pins.len() {
        let it = &said[&format!("pin{i}")];
        assert_eq!(it.0, "admitted", "{i}: {}", it.2);
    }
}

#[test]
fn long_values_are_compared_to_their_ends() {
    let list = |x: &str, n: usize| format!("{}[]", format!("{x} ∷ ").repeat(n));
    let (a, b) = (list("a", 25), list("b", 25));
    let goals = [
        format!("(a b : ℕ) (l : List ℕ) → a ≤ b → b ≤ a → l ≡ {a} → l ≡ {b}"),
        format!("(a b : ℕ) (f : List ℕ → ℕ) → a ≤ b → b ≤ a → f ({a}) ≤ 3 → f ({b}) ≤ 3"),
        format!("(a b : ℕ) (P : List ℕ → Type 0) → a ≡ b → P ({a}) → P ({b})"),
        // (the end of the list is also the value of `flags`, at another type)
        format!(
            "(a : ℕ) (l m : List ℕ) (b : List Bool) (f : List ℕ → ℕ) → l ≡ {0} → b ≡ flags → m ≡ l → f ({0}) ≤ 3 → f m ≤ 3 + len b",
            list("a", 11)
        ),
    ];
    let mut goals: Vec<&str> = goals.iter().map(|g| &**g).collect();
    let two_types = format!(
        "(a : List ℕ) (l k : List (List ℕ)) (o : List (List Bool)) → l ≡ {0}[] ∷ [] → o ≡ flags ∷ [] → l ≡ {0}[] ∷ k → k ≡ []",
        "a ∷ ".repeat(11)
    );
    goals.push(&two_types);
    let far = "(e : ℕ) (x : Bool ⊎ Far) (y : ℕ ⊎ Far) (f : ℕ ⊎ Far → ℕ) → x ≡ far e → y ≡ inr (some (some (some (some (some e))))) → f y ≡ f (inr (some (some (some (some (some e))))))";
    let closed = far.replace("far e", "far 0").replace("some e", "some 0");
    let by_a_law = "(x : Bool ⊎ Far) (f : ℕ ⊎ Far → ℕ) → x ≡ far 0 → ((a : ℕ ⊎ Far) → f a ≡ 0) → f (inr (some (some (some (some (some 0)))))) ≡ 0";
    goals.extend([far, &closed, by_a_law]);
    proves("long", "arith", &goals);
}

#[test]
fn many_terms_get_their_instances_and_a_key_waits_for_its_equation() {
    let laws = (1..=4).map(|k| format!("((i : ℕ) → f i ≤ i + {k}00) → "));
    let sum: Vec<String> = (0..90).map(|i| format!("f {i}")).collect();
    let goal = format!(
        "(f : ℕ → ℕ) → ((i : ℕ) → f i ≤ 1) → {}{} ≤ 90",
        laws.collect::<String>(),
        sum.join(" + ")
    );
    let law = "(g : ℕ → ℕ → ℕ) (a b : ℕ) → ((i x d : ℕ) → x ≡ g i x → x ≡ g i d)";
    let by_numbers = format!("{law} → b ≤ g a b → g a b ≤ b → g a 0 ≡ b");
    let after_a_split = format!("{law} → (t : Bool) → g a b ≡ pick t b b → g a 0 ≡ b");
    proves("many", "arith", &[&goal, &by_numbers, &after_a_split]);
}

#[test]
fn a_comparison_of_functions_that_was_passed_over_is_made_in_the_last_steps() {
    let chain = |i: usize| {
        let tests = (0..10).rev().map(|j| format!("(p {} x)", (j + i) % 10));
        tests.reduce(|rest, test| format!("(xor {test} {rest})"))
    };
    let dear = (0..3).map(|i| format!("G (λ x. {}) ≡ {i} → ", chain(i).expect("ten tests")));
    let text = format!(
        "abbrev xor : Bool → Bool → Bool
xor true b = not b
xor false b = b

late : (F : (ℕ → ℕ) → ℕ) (G : (ℕ → Bool) → ℕ) (p : ℕ → ℕ → Bool) (a : ℕ) → {}F (λ x. x + a) ≡ 0 → F (λ x. a + x) ≡ 1 → ⊥
late = grind arith
",
        dear.collect::<String>()
    );
    let said = report("late-comparison", &text);
    assert_eq!(said["late"].0, "admitted", "{}", said["late"].2);
}

/// The way from `p.1` to `c.val` passes two records, so only the lemma among the hypotheses carries the fact over.
#[test]
fn a_fact_is_carried_between_two_dependent_records() {
    let said = report(
        "carried",
        "abbrev Table : Type 1
Table = ℕ → (S : Type 0) × (S → ℕ → Type 0)

abbrev Held : Table → Type 0
Held E = (k : ℕ) × (E k).0

record Bx (E : Table) : Type 0 where
  vt : ℕ
  val : (E vt).0

t : (E : Table) → ((i : ℕ) (x : (E i).0) (j : ℕ) (y : (E j).0) (a : ℕ) → ◌≡◌ {A = Held E} (i, x) (j, y) → (E j).1 y a → (E i).1 x a) → (b c : Bx E) (p : Held E) → b ≡ c → ◌≡◌ {A = Held E} (p.0, p.1) (b.vt, b.val) → (E c.vt).1 c.val 9 → (E p.0).1 p.1 9
t = grind arith

u : (E : Table) → ((i : ℕ) (x : (E i).0) (j : ℕ) (y : (E j).0) (a : ℕ) → ◌≡◌ {A = Held E} (i, x) (j, y) → (E j).1 y a → (E i).1 x a) → (b c : Bx E) (p : Held E) → b ≡ c → ◌≡◌ {A = Held E} (p.0, p.1) (b.vt, b.val) → (E c.vt).1 c.val 9 → (E p.0).1 p.1 9
u E h b c p = grind_qf (arith, h p.0 p.1 c.vt c.val 9)

v : (E : Table) (b c : Bx E) (p : Held E) → ◌≡◌ {A = Held E} (c.vt, c.val) (p.0, p.1) → c ≡ b → ◌≡◌ {A = Held E} (b.vt, b.val) (p.0, p.1)
v = grind_qf arith
",
    );
    for name in ["t", "u", "v"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn fields_move_with_their_record() {
    let over = "(T : ℕ → Type 0) (f : (k : ℕ) → T k → ℕ) (i j m : ℕ) (v : T i) (w : T j) (u : T m)";
    let (pair, same) = ("(k : ℕ) × T k", "◌≡◌ {A = (k : ℕ) × T k}");
    let goals = [
        format!("{over} (p : {pair}) → p.0 ≡ j → p ≡ (j, w) → f p.0 p.1 ≡ f j w"),
        format!("{over} (p : {pair}) → p ≡ (i, v) → p ≡ (j, w) → f p.0 p.1 ≡ f j w"),
        format!("{over} → {same} (i, v) (j, w) → i ≡ j"),
        format!("{over} → i ≡ j → {same} (i, v) (j, w) → f i v ≡ f j w"),
        format!("{over} → {same} (i, v) (j, w) → {same} (j, w) (m, u) → f i v ≡ f m u"),
        format!(
            "{over} (r : (g : ℕ → ℕ) × ((x : ℕ) → T (g x))) (h : (x : ℕ) → T (sealed x)) → r.0 i ≡ sealed i → r ≡ (λ x. sealed x, h) → f (r.0 i) (r.1 i) ≡ f (sealed i) (h i)"
        ),
    ];
    let text = |(i, goal): (usize, &String)| {
        format!("g{i} : {goal}\ng{i} = grind arith\n\nh{i} : {goal}\nh{i} = grind_qf arith\n\n")
    };
    let said = report(
        "fields-move",
        &goals.iter().enumerate().map(text).collect::<String>(),
    );
    for name in (0..goals.len()).flat_map(|i| [format!("g{i}"), format!("h{i}")]) {
        assert_eq!(said[&name].0, "admitted", "{name}: {}", said[&name].2);
    }
}

/// Thirty lower terms wait in each of sixteen cases, and the goal needs none of them.
#[test]
fn a_search_that_ran_out_of_splits_is_made_again_with_the_needed_ones_first() {
    let idle: Vec<String> = (0..30).map(|i| format!("(g (not (f {i})) ≤ 9)")).collect();
    let text = format!(
        "abbrev xor : Bool → Bool → Bool
xor true b = not b
xor false b = b

first : (f : ℕ → Bool) (g : Bool → ℕ) (a b c d : Bool) → {} → xor a (xor b (xor c (xor d (not (not (f (g true))))))) ≡ xor d (xor c (xor b (xor a (f (g true)))))
first = grind arith STEPS
",
        idle.join(" × ")
    );
    for steps in ["", "steps 8000"] {
        let said = report("needed-first", &text.replace("STEPS", steps));
        assert_eq!(said["first"].0, "admitted", "{}", said["first"].2);
    }
}

#[test]
fn a_key_that_holds_suc_stays_within_the_matches() {
    let rounds: String = (0..100)
        .map(|i| format!("((a : ℕ) → r a ≤ {i}) → "))
        .collect();
    let terms = (0..100).map(|i| format!("g (x {i}) (suc (x {})) ≤ 5 → ", i + 1000));
    let keys = (0..30).map(|i| format!("((a : ℕ) → g {i} (suc a) ≤ a) → "));
    let text = format!(
        "many : (g : ℕ → ℕ → ℕ) (f r x : ℕ → ℕ) → ((a : ℕ) → f a ≤ 3) → {rounds}{}{}f 0 ≤ 4
many = grind arith steps 400000

two : ℕ → ℕ → ℕ
two a b = 0

two-zero : (a b : ℕ) → two b (suc (sealed a)) ≡ 0
unfolding two
two-zero a b = refl

below : (y k : ℕ) → ((b : ℕ) → sealed b ≡ 4) → sealed y ≤ 9 → two k 5 ≡ 0
below = grind (arith, two-zero)

two-two : (a b : ℕ) → two b (suc (suc a)) ≡ 0
unfolding two
two-two a b = refl

abbrev sel : Bool → ℕ
sel true = 4
sel false = 7

a-case : (q : ℕ → ℕ) (t : Bool) → ((x : ℕ) → q x ≡ sel t) → q 1 ≤ 9 → 8 ≤ two 0 5 → ⊥
a-case = grind (arith, two-two)
",
        terms.collect::<String>(),
        keys.collect::<String>()
    );
    let said = report("suc-keys", &text);
    for name in ["many", "below", "a-case"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn fewer_steps_bring_the_other_counts_down() {
    let binders: String = (0..8).map(|i| format!("(b{i} : Bool) ")).collect();
    let odd = |rest: String, i| format!("either b{i} (not ({rest})) ({rest})");
    let (up, down) = (
        (0..8).fold("true".into(), odd),
        (0..8).rfold("true".into(), odd),
    );
    let goal = format!("{binders}→ {up} ≡ {down}");
    proves("share", "arith steps 3000000", &[&goal]);
    let (_, (_, _, words)) = &each("share-less", "arith steps 500000", &[&goal])[0];
    assert!(
        words.contains("limit of case splits (lowered by this call's"),
        "{words}"
    );
}

/// A hundred and two hundred functions of forty cases each, under the least limit of terms, 3,000.
#[test]
fn the_cases_of_a_function_are_not_counted_as_terms() {
    let mut text = String::from("data Wide : Type 0 where\n");
    (0..40).for_each(|j| text += &format!("  w{j} : ℕ → Wide\n"));
    for i in 0..200 {
        text += &format!("\nabbrev by{i} : Wide → ℕ\n");
        (0..40).for_each(|j| text += &format!("by{i} (w{j} n) = n + {}\n", 100 * i + j));
    }
    for (name, many) in [("wide", 100), ("wider", 200)] {
        let facts: String = (0..many).map(|i| format!("by{i} w ≤ k → ")).collect();
        text += &format!("\n{name} : (w : Wide) (k : ℕ) → {facts}by7 w + by70 w ≤ 2 * k\n");
        text += &format!("{name} = grind arith steps 400000\n");
    }
    let said = report("wide-cases", &text);
    for name in ["wide", "wider"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// Each goal turns on the eleventh element of a literal.
#[test]
fn a_number_or_a_stuck_term_far_down_in_a_literal_is_read() {
    let (zeros, trues) = ("0 ∷ ".repeat(10), "true ∷ ".repeat(10));
    let goals = [
        format!("(x : ℕ) (l : List ℕ) → l ≡ {zeros}(x + x) ∷ [] → get l 10 ≤ 2 * x"),
        format!(
            "(x y k : ℕ) → k ≤ 3 → ◌≡◌ {{A = List ℕ}} ({zeros}(x + y) ∷ []) ({zeros}k ∷ []) → x ≤ 3"
        ),
        format!("(x : ℕ) → ◌≡◌ {{A = List ℕ}} ({zeros}(x + 1) ∷ []) ({zeros}x ∷ []) → ⊥"),
        format!("(x y : ℕ) → ◌≡◌ {{A = List ℕ}} ({zeros}(x + y) ∷ []) ({zeros}(y + x) ∷ [])"),
        format!("(f : List ℕ → ℕ) (x y : ℕ) → f ({zeros}(x + y) ∷ []) ≡ f ({zeros}(y + x) ∷ [])"),
        format!(
            "(b : Bool) (x : ℕ) → (◌≡◌ {{A = List ℕ}} ({zeros}pick b x (x + 0) ∷ []) ({zeros}(0 + x) ∷ []) → ⊥) → ⊥"
        ),
        format!("(x y : ℕ) (l : List ℕ) → l ≡ {zeros}(x + y) ∷ [] → x + y + 1 ≡ y + x + 1"),
        format!(
            "(x y : ℕ) → (x ≡ y) ⊎ (◌≡◌ {{A = List ℕ}} ({zeros}(x + 0) ∷ []) ({zeros}y ∷ []) → ⊥)"
        ),
        format!(
            "(b : Bool) → ◌≡◌ {{A = List Bool}} ({trues}either b false true ∷ []) ({trues}b ∷ []) → ⊥"
        ),
        format!(
            "(g : ℕ → List ℕ) (x a : ℕ) → g x ≡ a ∷ [] → ◌≡◌ {{A = List ℕ}} ({zeros}g x) ({zeros}(a + 0) ∷ [])"
        ),
    ];
    let text = |(i, goal): (usize, &String)| {
        format!("g{i} : {goal}\ng{i} = grind arith\n\nh{i} : {goal}\nh{i} = grind_qf arith\n\n")
    };
    let long = format!(
        "abbrev spin : ℕ → ℕ → ℕ\nspin zero x = x\nspin (suc n) x = spin n x\n
long : (x y k : ℕ) → k ≤ 3 → ◌≡◌ {{A = List ℕ}} ({zeros}spin 400000 (x + y) ∷ []) ({zeros}k ∷ []) → x ≤ 3
long = grind_qf arith\n"
    );
    let said = report(
        "eleventh",
        &(goals.iter().enumerate().map(text).collect::<String>() + &long),
    );
    for name in (0..goals.len()).flat_map(|i| [format!("g{i}"), format!("h{i}")]) {
        assert_eq!(said[&name].0, "admitted", "{name}: {}", said[&name].2);
    }
    // (a value that takes too long stays unread, and the refusal names it)
    assert_eq!(said["long"].1, "grind-qf-beyond-the-fragment");
    assert!(said["long"].2.contains("spin 400000"), "{}", said["long"].2);
}

/// If each of the ten calls is split on before their arguments are compared, the cases double with each call.
#[test]
fn grind_qf_joins_numbers_before_it_splits_for_the_goal() {
    let list = |each: &dyn Fn(usize) -> String| (0..10).map(each).collect::<String>();
    let text = format!(
        "t : (p : ℕ → Bool) (a : ℕ) → ◌≡◌ {{A = List Bool}} ({}[]) ({}[])\nt = grind_qf arith steps 100000\n",
        list(&|i| format!("either (p (a + {i})) false true ∷ ")),
        list(&|i| format!("either (p ({i} + a)) false true ∷ ")),
    );
    let said = report("joined-first", &text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

/// Where other text may compute with the value, the last search waits for the second attempt, which comes before the next entry of `first_of`.
#[test]
fn the_last_search_is_made_under_a_name_too() {
    let text = "data Even : ℕ → Type 0 where
  start : Even 0
  next : {n : ℕ} → Even n → Even (suc (suc n))

bound : Even 4
bound = let p : Even 4 = grind (arith, start, next) in p

abbrev unfolded : Even 4
unfolded = grind (arith, start, next)

below : Even 4
below = w
  where
    w : Even 4
    w = grind (arith, start, next)

other : Even 2 ⊎ Even 4
other = inr (next (next start))

abbrev listed : Even 2 ⊎ Even 4
listed = first_of (grind (arith, start, next), search other)

kept : listed ≡ inl (next start)
kept = refl
";
    let said = report("under-a-name", text);
    for name in ["bound", "unfolded", "below", "listed", "kept"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn the_part_that_is_left_is_told_computed() {
    let name = "g".repeat(120);
    let text = format!(
        "{HEAD}abbrev fst_of : Pt → ℕ × ℕ
fst_of p = (p.x, p.y)

alone : (p : Pt) (g : ℕ → ℕ) → (k : ℕ) → (fst_of p).0 ≤ g k
alone p g = grind_qf arith

tried : (p : Pt) (g : ℕ → ℕ) → (k : ℕ) → (fst_of p).0 ≤ g k
tried p g = first_of (grind arith, cc)

asked : (p : Pt) (g : ℕ → ℕ) → (k : ℕ) → (fst_of p).0 ≤ g k
asked p g = search arith

long : ({name} : ℕ → ℕ) (k : ℕ) → (fst_of (record {{ x = k; y = {sum}0 }})).0 ≤ {name} k
long {name} k = grind_qf arith
",
        sum = format!("{name} 1 + ").repeat(40)
    );
    let out = run("part-left", &[("Lib.antt", &text)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let left = |name: &str| {
        let all = doc["declarations"].as_array().expect("declarations");
        let it = all.iter().find(|d| d["name"] == name).expect("a report");
        let mut related = it["errors"][0]["related"].as_array().into_iter().flatten();
        related.find(|it| it["kind"] == "part-left").cloned()
    };
    let alone = left("alone").expect("the part is told");
    assert_eq!(alone["computed"], "p.x ≤ g k");
    assert_eq!(alone["binders"][0]["name"], "k");
    assert_eq!((left("tried"), left("asked")), (None, None));
    // (a print that is cut is still shown computed in the message)
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(said.contains(&format!("asks for `k ≤ {name} k`")), "{said}");
}

/// To compare the 24 functions takes 100,000 steps. `needed` rests on a pair that is far from the goal.
#[test]
fn grind_qf_compares_the_calls_far_from_the_goal_last() {
    let far: String = (1..25)
        .map(|k| format!("Q (λ x. g (x + {k})) → "))
        .collect();
    let text = format!(
        "near : (Q : (ℕ → ℕ) → Type 0) (g : ℕ → ℕ) (P : ℕ → Type 0) → {far}((x : ℕ) → x ≤ 5 → P x) → (y : ℕ) → y ≤ 4 → P y
near = grind_qf arith steps 20000

listed : (Q : (ℕ → ℕ) → Type 0) (g : ℕ → ℕ) (P : ℕ → Type 0) → {far}((x : ℕ) → x ≤ 5 → P x) → (y : ℕ) → y ≤ 4 → P y
listed = first_of (grind_qf arith steps 20000, omega arith)

step : (Q : (ℕ → ℕ) → Type 0) (g : ℕ → ℕ) (P : ℕ → Type 0) (n : ℕ) → ({far}((x : ℕ) → x ≤ 5 → P x) → (y : ℕ) → y ≤ 4 → P y) × (n ≡ n + 0)
step Q g P zero = (grind_qf arith steps 20000, refl)
step Q g P (suc n) = let r = step Q g P n in grind_qf (arith, r.1) steps 20000

needed : (F : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ) (a b : ℕ) → F (λ x. g (x + 1)) ≤ 3 → 5 ≤ F (λ x. g (1 + x)) → a ≤ b
needed = grind_qf arith

untrue : (Q : (ℕ → ℕ) → Type 0) (g : ℕ → ℕ) (P : ℕ → Type 0) → {far}(y : ℕ) → P y
untrue = grind_qf arith steps 20000
"
    );
    let said = report("far-from-the-goal", &text);
    for name in ["near", "listed", "step", "needed"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["untrue"].1, "grind-goal-fails");
    assert!(steps_of("elaboration", "far-steps", &text)["near"] < 20_000);
}

#[test]
fn grind_qf_splits_once_on_a_sum_that_is_stated_several_times() {
    let (row, ranges) = ([2, 3, 7, 10, 20, 30, 40, 50, 60, 70, 80], [10, 60, 80]);
    let of = |lo: &u32, range: &str, point: &str| {
        let text = if ranges.contains(lo) { range } else { point };
        (text.replace("LO", &lo.to_string())).replace("HI", &(lo + 3).to_string())
    };
    let yes = |lo| of(lo, "(LO ≤ m) × (m < HI)", "(m ≡ LO)");
    let above = |lo| of(lo, "(LO ≤ m) × (HI ≤ m)", "(m ≡ LO → ⊥)");
    let no = |lo| of(lo, "(((LO ≤ m) × (HI ≤ m)) ⊎ (m < LO))", "(m ≡ LO → ⊥)");
    let test = |lo| of(lo, "(leb LO m && not (leb HI m))", "(same m LO)");
    let each = String::from_iter(
        row.iter()
            .map(|lo| format!("({}) ⊎ {} → ", yes(lo), no(lo))),
    );
    let part = |j: usize| {
        let failed = row[..j].iter().map(|lo| above(lo) + " × ");
        format!("({}{})", String::from_iter(failed), yes(&row[j]))
    };
    let parts = Vec::from_iter((0..row.len()).map(part)).join(" ⊎ ");
    let tests = (row.iter().map(test)).reduce(|all, it| format!("(either {all} true {it})"));
    let (each, tests) = (each.repeat(4), tests.expect("the row has tests"));
    // (a bound for each sum follows only in the order in which they are stated the second time)
    let link = |j: u32| format!("(x{j} ≤ 5) ⊎ (x{j} ≡ x{}) → ", j - 1);
    let links = String::from_iter((1..17).rev().chain(1..17).map(link));
    let vars = Vec::from_iter((0..17).map(|j| format!("x{j}")));
    let (names, sum) = (vars.join(" "), vars[1..].join(" + "));
    // (the second case is closed by `ok`, and the next sum needs the first case's bound)
    let dead = |j: u32| {
        let (y, x) = (format!("x{}", 2 * j - 1), format!("x{}", 2 * j));
        format!("{y} < 99 → ({y} ≤ 9) ⊎ ((9 < {y}) × (ok ≡ false)) → ({x} ≤ 9) ⊎ ({x} ≡ {y}) → ")
    };
    let dead = String::from_iter((1..9).map(dead));
    let said = report(
        "grind_qf-twins",
        &format!(
            "abbrev isEq : Ordering → Bool
isEq Ordering.eq = true
isEq _ = false

abbrev same : ℕ → ℕ → Bool
same a b = isEq (compare a b)

long : (m : ℕ) → {each}{parts} → {tests} ≡ true
long = grind_qf steps 130000

chain : ({names} : ℕ) → x0 ≤ 5 → {links}{sum} ≤ 80
chain = grind_qf steps 100000

dead : (ok : Bool) ({names} : ℕ) → ok ≡ true → {dead}x2 + x4 + x6 + x8 + x10 + x12 + x14 + x16 ≤ 72
dead = grind_qf steps 30000

values : (A B : Type 0) (x y z w : A ⊎ B) → isLeft x ≡ isLeft y → isLeft y ≡ not (isLeft z) → isLeft x ≡ not (isLeft z)
values = grind_qf

apart : (A B : Type 0) (x y z w : A ⊎ B) → isLeft x ≡ isLeft y
apart = grind_qf
"
        ),
    );
    for name in ["long", "chain", "dead", "values"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["apart"].0, "rejected");
}

#[test]
fn one_more_search_takes_an_instance_that_a_cut_off_try_refused() {
    let long = vec!["Q t"; 4_000].join(" × ");
    let said = report(
        "cut-off",
        &format!(
            "abbrev Two : Type 0 → Type 1
Two F = record {{ post : F → Type 0; pre : F → Type 0 }}

record Given {{F : Type 0}} (g : Two F) (f : F) : Type 0 where
  at : (a : ℕ) → g.pre f

axiom Reaches : {{F : Type 0}} → Two F → F → F → Type 0

record Always {{F : Type 0}} (g : Two F) (f : F) : Type 0 where
  at : (s : F) → Reaches g f s → g.pre s

axiom always : {{F : Type 0}} (g : Two F) (f : F) → (ℕ → g.pre f) → Always g f

mod _ {{F : Type 0}} (G : Two F) (Q : F → Type 0) where
  abbrev g : Two F
  g = record {{ post = λ f. (t : F) × {long}; pre = λ f. Given G f }}

  long : (f : F) → Given G f → Always g f
  long f h = grind always
"
        ),
    );
    assert_eq!(said["long"].0, "admitted", "{}", said["long"].2);
}

#[test]
fn one_more_search_reads_cases_that_were_met_too_deep() {
    let list = "p, deep, padded_is, nil_after, step_step, step_more";
    let said = report(
        "higher-up",
        &format!(
            "axiom nil_after : {{A : Type 0}} (l : List A) → l ++ [] ≡ l
axiom padded : List ℕ → List ℕ
axiom padded_is : (l : List ℕ) → padded l ≡ l ++ []
axiom step : ℕ → List ℕ → List ℕ
axiom step_step : (n m : ℕ) (l : List ℕ) → step n (step m l) ≡ step (n + m) l
axiom step_more : (n : ℕ) (l : List ℕ) → step n l ≡ step 1 (step n l)

abbrev twice : (ℕ → ℕ) → ℕ → ℕ
twice f = λ n. f (f n)

abbrev reading : (List ℕ → ℕ → ℕ) → List ℕ → ℕ → ℕ
reading at l = λ n. at l n

axiom P : List ℕ → Type 0
axiom Q : (ℕ → ℕ) → Type 0
axiom at : List ℕ → ℕ → ℕ
axiom k : List ℕ
axiom xs : List ℕ
axiom p : P (step 0 k)
axiom deep : Q (twice (twice (reading at ((k ++ k) ++ (k ++ k)))))

alone : padded xs ≡ xs
alone = grind ({list})

followed : padded xs ≡ xs
followed = first_of (grind ({list}), assumption)

-- that search writes a proof that is not well typed, and a later run proves the goal
abbrev map : (ℕ → ℕ) → List ℕ → List ℕ
map f [] = []
map f (x ∷ l) = f x ∷ map f l

axiom t : (f : ℕ → ℕ) → ex (f 0)
axiom g : ℕ → ℕ
axiom e : padded xs ≡ xs → ◌≡◌ {{A = ℕ → ℕ}} (λ x. 0) (λ x. x)
axiom grows : (c : ℕ) (l : List ℕ) → most l ≤ most (map (λ a. a + c) l)
axiom w : most k ≤ most (map (λ a. a + 2) k) → g (t (λ x. 0)) ≡ g (t (λ x. x))
late : g (t (λ x. 0)) ≡ g (t (λ x. x))
late = grind ({list}, e, grows, w)
"
        ),
    );
    for name in ["alone", "followed", "late"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn many_lifted_records_of_functions_cost_grind_qf_little_each() {
    let field = |j: u32| format!("  p{j} : Up ((k : ℕ) → k < s + {j} → (k < t) ⊎ (t ≡ s))\n");
    let call = |j: u32| format!("(c{} : Call c{j}.t) ", j + 1);
    let (fields, calls) = (
        String::from_iter((0..12).map(field)),
        String::from_iter((0..40).map(call)),
    );
    let names = String::from_iter((0..41).map(|j| format!("c{j} ")));
    let said = report(
        "lifted-calls",
        &format!(
            "record Up (A : Type 0) : Type 1 where
  down : A

record Post (s t : ℕ) : Type 1 where
{fields}
record Call (s : ℕ) : Type 1 where
  t : ℕ
  post : Post s t

splits : (d s : ℕ) (x y : Bool) (c0 : Call s) {calls}→ d ≡ pick x 1 2 + pick y 3 4 → (d ≡ 4) ⊎ ((d ≡ 5) ⊎ (d ≡ 6))
splits d s x y {names}e = grind_qf steps 400000

bound_first : (a d s : ℕ) (h : Up ((suc a ≤ d) ⊎ (2 ≤ d))) (c0 : Call s) {calls}→ 1 ≤ d
bound_first a d s h {names}= grind_qf steps 400000

abbrev same : ℕ → ℕ
same k = k

-- the types of h and i stand in no term, but are equal to types that do
bridge : (H : ℕ → Type 0 → Type 0) (Q : Type 0 → Type 0) (P : ℕ → Type 0) (a b c : ℕ) (h : H a ((k : ℕ) → P (same k))) (i : H a ((k : ℕ) → P k))
    → a ≡ b → a ≡ c → Q (H b ((k : ℕ) → P (same k))) → Q (H c ((k : ℕ) → P k))
bridge H Q P a b c h i = grind_qf
"
        ),
    );
    for name in ["splits", "bound_first", "bridge"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn grind_qf_finds_a_value_under_a_constructor() {
    let said = report(
        "grind_qf-witness",
        "split : (c : Option ℕ) → (c ≡ none) ⊎ ((n : ℕ) × (c ≡ some n))
split = grind_qf arith

denied : (c : Option ℕ) → (((n : ℕ) × (c ≡ some n)) → ⊥) → c ≡ some 3 → ⊥
denied = grind_qf arith

deeper : (c : Option (Option ℕ)) → c ≡ some (some 4) → (n : ℕ) × (c ≡ some (some n)) × (n ≤ 5)
deeper = grind_qf arith
",
    );
    for name in ["split", "denied", "deeper"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_goal_of_many_arrows_takes_little_memory() {
    let mut text = format!("{HEAD}data Wide : Type 0 where\n");
    (0..60).for_each(|j| text += &format!("  w{j} : ℕ → Wide\n"));
    text += "\nabbrev by : ℕ → Wide → ℕ\n";
    (0..60).for_each(|j| text += &format!("by z (w{j} n) = n + z + {j}\n"));
    let facts: String = (0..400).map(|i| format!("by (g {i}) w ≤ k → ")).collect();
    text +=
        &format!("\nt : (g : ℕ → ℕ) (w : Wide) (k : ℕ) → {facts}by (g 0) w ≤ k\nt = grind arith\n");
    let words = ["check", "--process-memory", "640MiB"];
    let out = run_with(&words, "arrows", &[("Lib.antt", &text)]);
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{said}");
}

#[test]
fn a_search_full_of_cases_is_made_again_with_all_its_steps() {
    let mut text = String::from("data Wide : Type 0 where\n");
    (0..40).for_each(|j| text += &format!("  w{j} : ℕ → Wide\n"));
    text += "\nabbrev by : ℕ → Wide → ℕ\n";
    (0..40).for_each(|j| text += &format!("by z (w{j} n) = n + z + {j}\n"));
    text += "\nabbrev idle : ℕ → ℕ\nidle zero = 1\nidle (suc n) = idle n\n";
    text += "\nrecord Old (f g s : ℕ → ℕ) (w : Wide) : Type 0 where\n  on : (n : ℕ) → g n ≤ by (g (s n)) w\n";
    (0..70).for_each(|j| text += &format!("  e{j} : g {j} ≤ 9\n"));
    text += "
record New (f g s : ℕ → ℕ) (w : Wide) : Type 0 where
  before : Old f g s w
  open before use *
  one : (n : ℕ) → f n ≡ f (s (s n)) + idle (n + 20000)
  two : (n : ℕ) → 3 ≤ f (s n)

newest : (f g s : ℕ → ℕ) (w : Wide) (c : New f g s w) → 4 ≤ f 0
newest = grind arith steps 400000
";
    let said = report("again-after-cases", &text);
    assert_eq!(said["newest"].0, "admitted", "{}", said["newest"].2);
}

/// The first premise fails when it is first asked, and follows once its fact has come.
#[test]
fn a_premise_that_failed_follows_once_its_fact_comes() {
    let goal = "(h : ℕ → Bool) (a b c d e : ℕ) → (c ≤ d → a ≤ b) → (e ≡ 3 → c ≤ d) → e ≡ 3 → h (a - b) ≡ h 0";
    let text = format!("t : {goal}\nt = grind arith\n\nu : {goal}\nu = grind_qf arith\n");
    let said = report("kept-values-stale", &text);
    for name in ["t", "u"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn many_premises_over_few_facts_are_cheap() {
    let said = report(
        "cheap-asks",
        "t : (g e : ℕ → ℕ) → (((y : ℕ) × (y ≡ 3) × (((x : ℕ) → 1 ≤ g x → g (suc x) ≤ x) → g 3 ≤ 2 ⊎ g 2 ≤ 0)) → e 9 ≡ 5) → e 9 ≡ 5
t = grind arith
",
    );
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_premise_tried_in_vain_leaves_terms_for_the_goal() {
    let row = |i: usize| format!("({j} + p {j} ≤ n + q {i} + q {j} + p {i})", j = i + 1);
    let asked = |i: usize| format!("(r {i} + t {i} ≤ n + 9) × (q {i} < n → r {i} ≡ t {i})");
    let facts: Vec<String> = ((0..80).map(row)).chain((0..4).map(asked)).collect();
    let list = |n: usize, with: &str, each: &dyn Fn(usize) -> String| {
        (0..n).map(each).collect::<Vec<_>>().join(with)
    };
    let text = format!(
        "abbrev v : (ℕ → ℕ) → Option ℕ → ℕ
v h none = 1
v h (some x) = {} + 1

t : ({} w : ℕ → Option ℕ) (p q h g s r t : ℕ → ℕ) (a n : ℕ) → (1 ≤ n) × {} → ((x : ℕ) → ((y : ℕ) → {} < 10 → ⊥) → g x ≡ 0) → 1 ≤ v h (w (s (s (s (s (s a)))))) + g a
t = grind arith steps 2250000
",
        list(14, " + ", &|i| format!("h (x + {i})")),
        list(10, " ", &|i| format!("f{i}")),
        facts.join(" × "),
        list(10, " + ", &|i| format!("v h (f{i} (x + y))")),
    );
    let said = report("spared", &text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_dear_premise_does_not_make_later_ones_dear() {
    let sum = "1009 * x0 + 1013 * x1 + 1019 * x2 + 1021 * x3 + 1031 * x4 + 1033 * x5";
    let each = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    let goal = |name: &str, more: String, dear: usize, steps: u32| {
        let dear = each(dear, &|i| {
            format!("({sum} + {} ≤ {} → g {i} ≡ 1) → ", i + 1, 999_983 + i)
        });
        format!(
            "{name} : (g p q : ℕ → ℕ) (x0 x1 x2 x3 x4 x5 : ℕ) → {sum} ≤ 999983 → (x0 ≤ x0 + 0 → g 999999 ≡ 1) → {more}{dear}g 999999 ≡ 1
{name} = grind arith steps {steps}\n\n"
        )
    };
    let cheap = each(12, &|i| {
        format!(
            "(x0 + x1 + x2 + x3 + x4 + x5 ≤ {} → g {} ≡ 1) → ",
            i % 5,
            i + 9
        )
    });
    let rows = each(10, &|k| {
        let rows = each(10, &|i| {
            format!(" × (p {j} ≤ q {j} + 100000)", j = 10 * k + i)
        });
        format!("(x1 ≤ x1 + {k} → (g {} ≡ 1){rows}) → ", 777 + k)
    });
    let fixed = each(10, &|k| {
        format!("(x1 ≤ x1 + {} → g {} ≡ 1) → ", k + 1, 777 + k)
    }) + "(x1 ≤ x1 + 0 → (g 776 ≡ 1) × (x0 ≡ 891) × (x1 ≡ 6) × (x2 ≡ 4) × (x3 ≡ 1)) → ";
    let text = goal("cheap", cheap, 1, 30_000)
        + &goal("rows", rows, 1, 100_000)
        + &goal("fixed", fixed, 4, 20_000);
    let said = report("dear-claim", &text);
    for name in ["cheap", "rows", "fixed"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// One value stands at `List P`, where its element is a call of type `P`, and at `List Q`.
#[test]
fn a_value_is_put_in_at_the_type_where_it_is_used() {
    let said = report(
        "put-in-at-its-type",
        "data Z : Type 0 where
  pos neg : ℕ → Z

record P : Type 0 where
  b : Z

record Q : Type 0 where
  b : Z

abbrev view : P → Q
view x = record { b = x.b }

abbrev views : List P → List Q
views [] = []
views (x ∷ l) = view x ∷ views l

join : (a b c : List Q) → (a ++ b) ++ c ≡ a ++ (b ++ c)
join [] b c = refl
join (x ∷ a) b c = ap (x ∷◌) (join a b c)

unfoldable args : (ℕ → ℕ) → ℕ × P
args k = (0, record { b = pos (k (k (k (k (k 0))))) })

lemma : (k : ℕ → ℕ) (f : List Q → ℕ) (new old : List P) (l : List Q) → new ≡ old ++ (args k).1 ∷ [] → ((xs ys : List P) → views (xs ++ ys) ≡ views xs ++ views ys) → ((r : List Q) → f (views old ++ r) ≡ 0) → f (views new ++ l) ≡ 0
unfolding args
lemma k f new old l h m e = grind (arith, join)

field : (k : ℕ → ℕ) (new old : List P) → new ≡ old ++ (args k).1 ∷ [] → views (old ++ (args k).1 ∷ []) ≡ views old ++ views ((args k).1 ∷ []) → (r : List Q) × (views new ≡ views old ++ r)
unfolding args
field k new old h m = grind arith
",
    );
    for name in ["lemma", "field"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// In the key, the sum and the list under it name one type variable.
#[test]
fn a_key_fits_two_writings_of_one_type() {
    let said = report(
        "two-writings",
        "abbrev Pair : Type 0 → Type 0 → Type 0
Pair A B = A × B

abbrev sum_by : (X : Type 0) → (X → ℕ) → List X → ℕ
sum_by X f [] = 0
sum_by X f (x ∷ l) = f x + sum_by X f l

abbrev front : (X : Type 0) → ℕ → List X → List X
front X zero _ = []
front X (suc _) [] = []
front X (suc n) (x ∷ l) = x ∷ front X n l

abbrev at_or : (X : Type 0) → List X → ℕ → X → X
at_or X [] _ d = d
at_or X (x ∷ _) zero _ = x
at_or X (_ ∷ l) (suc i) d = at_or X l i d

sum_more : (X : Type 0) (f : X → ℕ) (l : List X) (i : ℕ) (d : X) → i < len l → sum_by X f (front X (suc i) l) ≡ sum_by X f (front X i l) + f (at_or X l i d)
sum_more X f [] i d h = let e : i < 0 = h in omega (arith, e)
sum_more X f (x ∷ l) zero d h = let e : f x + 0 ≡ 0 + f x = omega arith in e
sum_more X f (x ∷ l) (suc i) d h =
  let below : suc i < suc (len l) = h in
  let e : sum_by X f (front X (suc i) l) ≡ sum_by X f (front X i l) + f (at_or X l i d) = sum_more X f l i d (omega (arith, below)) in
  let up : f x + sum_by X f (front X (suc i) l) ≡ f x + sum_by X f (front X i l) + f (at_or X l i d) = omega (arith, e) in
  up

abbrev total : List (ℕ × ℕ) → ℕ
total l = sum_by (ℕ × ℕ) (λ p. p.1) l

one_way : (l : List (ℕ × ℕ)) (i : ℕ) (d x : ℕ × ℕ) → x ≡ at_or (ℕ × ℕ) l i d → i < len l → total (front (ℕ × ℕ) (suc i) l) ≡ total (front (ℕ × ℕ) i l) + x.1
one_way = grind (arith, sum_more) steps 20000

two_ways : (l : List (Pair ℕ ℕ)) (i : ℕ) (d x : Pair ℕ ℕ) → x ≡ at_or (Pair ℕ ℕ) l i d → i < len l → total (front (Pair ℕ ℕ) (suc i) l) ≡ total (front (Pair ℕ ℕ) i l) + x.1
two_ways = grind (arith, sum_more) steps 20000

other_part : (l : List (Pair ℕ ℕ)) (i : ℕ) (d x : Pair ℕ ℕ) → x ≡ at_or (Pair ℕ ℕ) l i d → i < len l → total (front (Pair ℕ ℕ) (suc i) l) ≡ total (front (Pair ℕ ℕ) i l) + x.0
other_part = grind (arith, sum_more) steps 20000
",
    );
    for name in ["one_way", "two_ways"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["other_part"].0, "rejected");
}

/// Two writings of one tuple type are joined before any split, and a type that computes long is left alone.
#[test]
fn two_writings_of_a_tuple_type_are_joined_at_once() {
    let fields: String = (0..30)
        .map(|j| format!("  a{j} : Num\n  g{j} : shape a{j} ≤ 5\n"))
        .collect();
    let lists = Vec::from_iter((0..15).map(|j| format!("l{j}"))).join(" ");
    let counts =
        Vec::from_iter((0..15).map(|j| format!("count (With (nat_at {j})) l{j}"))).join(" + ");
    let text = format!(
        "record Ty : Type 1 where
  Denot : Type 0

abbrev nat : Ty
nat = record {{ Denot = ℕ }}

abbrev bool : Ty
bool = record {{ Denot = Bool }}

abbrev Two : Ty → Ty → Type 0
Two T U = T.Denot × U.Denot

abbrev pair : Ty → Ty → Ty
pair T U = record {{ Denot = Two T U }}

abbrev Late : ℕ → Type 0
Late zero = ℕ
Late (suc n) = Late n

abbrev idle : ℕ → ℕ
idle zero = 1
idle (suc n) = idle n

axiom Sized : ℕ → Type 0

axiom count : (A : Type 0) → List A → ℕ

axiom drop : (A : Type 0) → ℕ → List A → List A

axiom few : (T U : Ty) (l : List (Two T U)) → count (Two T U) l ≤ 50

data Num : Type 0 where
  whole : Bool → Bool → Num
  other : Num

abbrev shape : Num → ℕ
shape (whole true _) = 0
shape (whole false _) = 1
shape other = 2

record Splits : Type 0 where
{fields}
abbrev Same : (A B : Type 0) → List A → List B → Type 0
Same A B l m =
    Splits → (i j : ℕ) → i ≡ j + 0 → count A (drop A j l) ≤ 3 → count B (drop B i m) ≤ 3

by_grind : (l : List (ℕ × Bool)) → Same (Two nat bool) (ℕ × Bool) l l
by_grind l = grind arith

by_search : (l : List (ℕ × Bool)) → Same (Two nat bool) (ℕ × Bool) l l
by_search l = search arith

inside_a_pair : (l : List ((ℕ × Bool) × ℕ)) → Same (Two (pair nat bool) nat) ((ℕ × Bool) × ℕ) l l
inside_a_pair l = grind arith

at_a_variable : (T : Ty) (l : List (T.Denot × ℕ)) → Same (Two T nat) (T.Denot × ℕ) l l
at_a_variable T l = grind arith

both_still_fit : (l : List (ℕ × Bool)) → count (ℕ × Bool) l ≤ 60 → count (Two nat bool) l ≤ 50
both_still_fit l h = grind (arith, few) steps 1000

the_other_tells : (l m : List (ℕ × Bool)) → count (Two nat bool) m ≤ 60 → count (ℕ × Bool) l ≤ 50
the_other_tells l m h = search (arith, few)

a_long_type : (l : List (Late 3000000 × ℕ)) (m : List (ℕ × ℕ)) → count _ m ≤ 3 → count _ l ≤ count _ l + 1
a_long_type l m h = grind arith steps 1000

a_long_index :
    (l : List ((Sized (idle 3000000) × ℕ) × ℕ)) (m : List ((Sized 1 × ℕ) × ℕ))
    → count _ m ≤ 3 → count _ l ≤ count _ l + 1
a_long_index l m h = grind arith steps 1000

abbrev Slow : Type 0
Slow = (Sized (idle 20000) × ℕ) × ℕ

abbrev Quick : Type 0
Quick = (Sized 1 × ℕ) × ℕ

slow_but_equal :
    (l : List Quick) (i j : ℕ)
    → i ≡ j + 0 → count Slow (drop Slow j l) ≤ 3 → count Quick (drop Quick i l) ≤ 3
slow_but_equal l i j e h = grind arith

abbrev Ignores : ℕ → Type 0 → Type 0
Ignores n A = A

axiom width : Type 0 → ℕ

abbrev Part : Type 0
Part = (y : ℕ) → width (Ignores y ℕ × Bool) ≤ 4 → width (ℕ × Bool) ≤ 9 → width (Ignores y ℕ × Bool) ≤ 5

in_two_parts : Part × Part
in_two_parts = grind arith

record Marked : Type 1 where
  Denot : Type 0
  mark : ℕ

abbrev nat_at : ℕ → Marked
nat_at k = record {{ Denot = ℕ; mark = k }}

abbrev With : Marked → Type 0
With T = T.Denot × Bool

axiom few_with : (T : Marked) (l : List (With T)) → count (With T) l ≤ 50

axiom weight : Marked → ℕ

axiom light : (T : Marked) (l : List (With T)) → count (With T) l ≤ weight T

another_fits_at_the_end :
    (l : List (ℕ × Bool))
    → weight (nat_at 1) ≤ 2 → width (With (nat_at 1)) ≤ 9 → width (With (nat_at 2)) ≤ 9
    → count (ℕ × Bool) l ≤ 2
another_fits_at_the_end l h k m = search (arith, light)

one_writing_fits : width (ℕ × Bool) ≤ 9 → ({lists} : List (ℕ × Bool)) → {counts} ≤ 750
one_writing_fits = grind (arith, few_with)

another_type : (l : List (ℕ × Bool)) (m : List (Bool × ℕ)) → Same (ℕ × Bool) (Bool × ℕ) l m
another_type l m = grind arith
"
    );
    let all = report("tuple-types", &text);
    assert!(all.contains_key("another_type"));
    for (name, said) in all {
        let passes = ["admitted", "axiom"].contains(&&*said.0);
        assert_eq!(passes, name != "another_type", "{name}: {}", said.2);
    }
}

/// The first five statements name a value twice, first far down in code. The next five hold code that doubles at each level. The last reads it inside a pair.
#[test]
fn code_far_down_is_read() {
    let said = report(
        "far-down",
        "first : List ℕ → ℕ
first l = get l 0

first_le : (k : ℕ) (l : List ℕ) → All (λ a. a < k) l → first l ≤ k
unfolding first
first_le k [] h = omega arith
first_le k (a ∷ l) h = let e : a < k = h.0 in omega (arith, e)

weight : (A : Type 0) → List A → ℕ
weight A l = 0

weight_pair : (A B : Type 0) (l : List (A × B)) → weight (A × B) l ≤ 0
unfolding weight
weight_pair A B l = omega arith

weight_fun : (A B : Type 0) (l : List (A → B)) → weight (A → B) l ≤ 0
unfolding weight
weight_fun A B l = omega arith

abbrev Under : (ℕ → Type 0) → List ℕ → Type 0
Under R m = let S : ℕ → Type 0 = λ b. R (b + 1) in let T : ℕ → Type 0 = λ c. S (c + 2) in All T m

abbrev Fun : (ℕ → Type 0) → List ℕ → List ℕ → Type 0
Fun R m l = Under R m × All R l

abbrev Ty : (X : Type 0) → List ℕ → List X → ℕ → Type 0
Ty X m l k = (let S : ℕ → Type 0 = λ b. List X in let T : ℕ → Type 0 = λ c. S (c + 2) in All T m) × (weight X l ≡ k)

abbrev step : (ℕ → ℕ) → ℕ → ℕ
step f = λ x. f (x + 1)

abbrev steps : (ℕ → ℕ) → ℕ → ℕ
steps f = step (step (step (step f)))

abbrev Moves : ((ℕ → ℕ) → ℕ) → ((ℕ → ℕ) → ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Type 0
Moves F K V W = (F (λ a. K V (a + 1)) ≡ 3) → V ≡ W → F (λ a. K W (a + 1)) ≤ 5

function : (k j : ℕ) (m l : List ℕ) → Fun (λ a. a < k) m l → k ≤ j → first l ≤ j
function = grind (arith, first_le)

pair : (A B : Type 0) (m : List ℕ) (k : ℕ) (l : List (A × B)) → Ty (A × B) m l k → k ≤ 0
pair = grind (arith, weight_pair)

arrow : (A B : Type 0) (m : List ℕ) (k : ℕ) (l : List (A → B)) → Ty (A → B) m l k → k ≤ 0
arrow = grind (arith, weight_fun)

joined : (F : (ℕ → ℕ) → ℕ) (K : (ℕ → ℕ) → ℕ → ℕ) (g h : ℕ → ℕ) → Moves F K (step (step (step g))) (step (step (step h)))
joined = grind arith

inside : (F : (ℕ → ℕ) → ℕ) (g h : ℕ → ℕ) (u v : ℕ) → (F (step (steps g)) ≡ u) → (steps g ≡ steps h) → (F (step (steps h)) ≡ v) → u ≡ v
inside = grind arith

abbrev tree : ℕ → ℕ → ℕ → ℕ
tree zero c = λ x. x + c
tree (suc n) c = let a : ℕ → ℕ = tree n (c + 1) in let b : ℕ → ℕ = tree n (c + 2) in λ x. a (b x)

wide : (P : (ℕ → ℕ) → Type 0) (k : ℕ) (l : List ℕ) → P (tree 40 k) → All (λ a. a < k) l → first l ≤ k
wide = grind (arith, first_le)

of_type : Type 0 → ℕ → ℕ
of_type T x = x

abbrev paths : ℕ → ℕ → ℕ → ℕ
paths zero c = λ x. x + c
paths (suc n) c = let a : ℕ → ℕ = paths n (c + 1) in let b : ℕ → ℕ = paths n (c + 2) in let T : Type 0 = a ≡ b in step (step (step (λ x. of_type T x)))

ends : (P : (ℕ → ℕ) → Type 0) (k : ℕ) (l : List ℕ) → P (paths 12 k) → All (λ a. a < k) l → first l ≤ k
ends = grind (arith, first_le)

positive : (P : (ℕ → ℕ) → Type 0) (k n : ℕ) → P (tree 40 k) → (n ≡ 0 → ⊥) → evenb n ≡ not (evenb (n - 1))
positive = grind arith

abbrev at_or : List Color → ℕ → Color → Color
at_or [] _ d = d
at_or (x ∷ _) zero _ = x
at_or (_ ∷ l) (suc i) d = at_or l i d

abbrev Among : List Color → Option Color → Type 0
Among l none = Unit {0}
Among l (some x) = ((k : ℕ) × (k < len l) × (at_or l k x ≡ x)) × (code x ≤ 2)

listed : (P : (ℕ → ℕ) → Type 0) (low k : ℕ) (y : Color) (r : Option Color) → P (tree 40 k) → at_or (red ∷ green ∷ []) low y ≡ red → r ≡ some y → y ≡ green → Among (red ∷ green ∷ []) r
listed = grind arith

beside : (P : (ℕ → ℕ) → Type 0) (k : ℕ) → P (tree 40 k) → (n : ℕ) × (k ≤ n)
beside = grind arith

within : (A B : Type 0) (m : List ℕ) (k : ℕ) (l : List (A × B)) → (n : ℕ) × (Ty (A × B) m l k → k ≤ n)
within = grind (arith, weight_pair)
",
    );
    for name in [
        "function", "pair", "arrow", "joined", "inside", "wide", "ends", "positive", "listed",
        "beside", "within",
    ] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_bound_that_only_the_goal_tells_is_taken_from_it() {
    proves(
        "orders",
        "arith",
        &[
            "(f : ℕ → ℕ) (r : ℕ) → ((k n : ℕ) → n < expN k → f n ≤ k) → r < 256 → f r ≤ 8",
            "(f : ℕ → ℕ) (r : ℕ) → ((k n : ℕ) → n < expN k → f n ≤ k) → r < 256 → f r < 9",
            "(f : ℕ → ℕ) (r c : ℕ) → ((k n : ℕ) → n < expN k → f n ≤ k) → r < 256 → c ≡ 9 → f r + 1 ≤ c",
            "(f : ℕ → ℕ) (r : ℕ) → ((k n : ℕ) → expN k ≤ n → k ≤ f n) → 16 ≤ r → 4 ≤ f r",
        ],
    );
}

#[test]
fn a_power_that_is_too_dear_is_not_computed() {
    let said = report(
        "powers",
        "ones : ℕ → ℕ
ones n = zero

ones-le : (k n : ℕ) → n < 2 ^ k → ones n ≤ k
unfolding ones
ones-le k n h = grind arith

tens-le : (k n : ℕ) → n < 10 ^ k → ones n ≤ k
unfolding ones
tens-le k n h = grind arith

tower-le : (k n : ℕ) → n < 2 ^ (2 ^ k) → ones n ≤ k
unfolding ones
tower-le k n h = grind arith

goes-on : (x : ℕ) → x < 2 ^ 64 → ones x < 2 ^ 64
goes-on x h = first_of (grind (arith, ones-le), grind (arith, ones-le 64 x))

tower : (x : ℕ) → x < 2 ^ 64 → ones x ≤ 64
tower x h = first_of (grind (arith, tower-le), grind (arith, tower-le 6 x))

beside : (k n : ℕ) → k ≡ 4294967295 → 2 ^ k ≤ n → n ≤ 5 → n ≤ 6
beside = grind arith

beside-a-shift : (k n : ℕ) → k ≡ 4294967295 → shift_left 1 k ≤ n → n ≤ 5 → n ≤ 6
beside-a-shift = grind arith

shifted-at : (f : ℕ → ℕ) → ((k : ℕ) → f k ≤ shift_left 1 k) → f 4294967296 ≤ f 2 → f 4294967296 ≤ 4
shifted-at = grind arith

still-small : (x : ℕ) → x < 2 ^ 64 → ones x < 2 ^ 16
still-small x h = grind (arith, ones-le)

still-cut : (f : ℕ → ℕ) → ((k : ℕ) → f k ≤ 2 ^ (k % 64)) → f 4294967296 ≤ 1
still-cut = grind arith

still-zero : (f : ℕ → ℕ → ℕ) → ((b k : ℕ) → f b k ≤ 2 ^ (b ^ k)) → f 0 1099511627776 ≤ 1
still-zero = grind arith

still-dropped : (f : ℕ → Bool → ℕ) → ((k : ℕ) (b : Bool) → f k b ≤ pick b (2 ^ k) 1) → f 4294967296 false ≤ 1
still-dropped = grind arith

still-shifted : (k : ℕ) → k ≡ 2000000 → 2 ^ k ≡ 2 ^ 2000000
still-shifted = grind arith

still-checked : (k : ℕ) → k ≡ 4294967296 → 1 ^ k ≡ 2
still-checked = grind arith

tens : (x : ℕ) → x < 99 → ones x ≤ 200000
tens x h = grind (arith, tens-le)

fixed : (k n : ℕ) → k < 2 ^ 32 → 2 ^ k ≤ n → k + 1 < 2 ^ 32
fixed = grind arith

below : (f : ℕ → ℕ) → ((j : ℕ) → f (suc j) ≡ 2 ^ j) → (k : ℕ) → k < 2 ^ 32 → f k ≤ 2 ^ k → k + 1 < 2 ^ 32
below = grind arith

at-a-bound : (f : ℕ → ℕ) → ((a m : ℕ) → a ≤ m → f a ≤ 3 ^ m) → (a : ℕ) → a < 2 ^ 32 → f a ≤ 7
at-a-bound = grind arith

at-the-values : (k n x : ℕ) → k < 2 ^ 32 → x / 2 ^ k ≤ n → k + 2 < 2 ^ 32
at-the-values k n x p q = first_of (grind arith, omega (← p))
",
    );
    for name in [
        "goes-on",
        "tower",
        "beside",
        "beside-a-shift",
        "shifted-at",
        "still-small",
        "still-cut",
        "still-zero",
        "still-dropped",
        "still-shifted",
    ] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    for (name, words) in [
        ("still-checked", "the goal does not follow"),
        ("tens", "found no proof"),
        ("fixed", "found no proof"),
        ("below", "found no proof"),
        ("at-a-bound", "found no proof"),
        ("at-the-values", "has no use for the mark"),
    ] {
        assert!(said[name].2.contains(words), "{name}: {}", said[name].2);
    }
}

#[test]
fn a_lemma_of_many_variables_is_taken() {
    proves(
        "many-variables",
        "arith",
        &[
            "(f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) → ((a b c d e g h i j : ℕ) → f a b c d e g h i j ≤ a + j) → (x : ℕ) → f 1 2 3 4 5 6 7 x 9 ≤ 10",
        ],
    );
}

#[test]
fn a_long_list_beside_the_goal_leaves_it_its_splits() {
    let cells = (0..30).map(|j| format!("{j} ∷ ")).collect::<String>();
    let said = report(
        "splits-left",
        &format!(
            "abbrev starts : List ℕ → List ℕ → Bool
starts [] _ = true
starts (_ ∷ _) [] = false
starts (_ ∷ l) (_ ∷ r) = starts l r

index : (p : List ℕ) (q : Pt) → starts ({cells}[]) p ≡ true → q.x < 3 → 0 < get (4 ∷ 5 ∷ 6 ∷ []) q.x
index = grind arith
"
        ),
    );
    assert_eq!(said["index"].0, "admitted", "{}", said["index"].2);
}

#[test]
fn a_computed_type_is_written_at_its_own_level() {
    let said = report(
        "own-level",
        "record Small {ℓ} (n : ℕ) : Type ℓ where
  lo : Unit {ℓ}
  hi : n ≤ 5

mod _ (k : ℕ → ℕ) where
  abbrev C {ℓ} : ℕ → Type ℓ
  C n = Small {ℓ} (k n)

  abbrev D {ℓ} : Option ℕ → Type ℓ
  D none = Unit {ℓ}
  D (some y) = C {ℓ} 5

  above : (g : ℕ → Type 0 → ℕ) (o : Option ℕ) → ((n : ℕ) → g n (C {0} 5) ≡ n) → (o ≡ none → ⊥) → D {1} o → k 5 ≤ 6
  above = grind arith
",
    );
    assert_eq!(said["above"].0, "admitted", "{}", said["above"].2);
}

#[test]
fn an_older_term_has_its_turn_to_be_split() {
    let cells = (0..23).map(|j| format!("{j} ∷ ")).collect::<String>();
    let said = report(
        "turns",
        &format!(
            "data Branch (A : Type 0) : Type 0 where
  have : A → Branch A
  gone : Branch A

mod _ (X : Type 0) (left right : X → Branch X) (g : X → X) (f : X → ℕ) where
  abbrev weight : Branch X → ℕ
  weight (have y) = f y
  weight gone = 0

  abbrev tally : Branch X → ℕ
  tally (have y) = f y + 0
  tally gone = 0 + 0

  unrolls : ((x : X) → f x ≡ weight (left x) + weight (right x)) → (c : X) (j m k : ℕ) → weight (left c) ≡ j → weight (left (g (g c))) ≡ m → tally (right (g (g c))) ≡ k → f (g (g c)) ≡ m + k
  unrolls = grind arith

abbrev starts : List ℕ → List ℕ → Bool
starts [] _ = true
starts (_ ∷ _) [] = false
starts (_ ∷ l) (_ ∷ r) = starts l r

abbrev first : List ℕ → (ℕ → ℕ) → ℕ
first [] t = 1
first (y ∷ _) t = t y

walks : (far : ℕ → ℕ → List ℕ) (l : List ℕ) (k : ℕ) (t0 t1 t2 t3 : ℕ → ℕ) (kid : ℕ → List ℕ) → ((v : ℕ) → t0 v ≡ first (kid v) t1) → ((v : ℕ) → t1 v ≡ first (kid v) t2) → ((v : ℕ) → t2 v ≡ first (kid v) t3) → ((v : ℕ) → t3 v ≡ 1) → starts ({cells}[]) (far k k) ≡ true → first l t0 ≡ 1
walks = grind arith
"
        ),
    );
    for name in ["unrolls", "walks"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn what_one_instance_brings_fits_a_key_though_it_is_empty() {
    proves(
        "empty-and-brought",
        "arith",
        &[
            "(f g : List ℕ → List ℕ) (k : List ℕ → ℕ) (x : List ℕ) → ((a : List ℕ) → f a ≡ g a) → ((a : List ℕ) → g a ≡ k a ∷ []) → f x ≡ [] → ⊥",
            "(rev : List ℕ → List ℕ) (app : List ℕ → List ℕ → List ℕ) (x y : List ℕ) → ((a b : List ℕ) → rev (app a b) ≡ app (rev b) (rev a)) → ((a b : List ℕ) → app a b ≡ [] → a ≡ []) → rev (app x y) ≡ [] → rev y ≡ []",
        ],
    );
}

#[test]
fn a_key_is_computed_at_a_variable_of_its_own_type() {
    let said = report(
        "own-type",
        "abbrev less : ℕ → ℕ
less zero = zero
less (suc n) = n

abbrev U : ℕ → Type 0
U zero = Path (ℕ → ℕ) (λ x. x) (λ x. x)
U (suc n) = Path ℕ 1 1

mod _ (f : Type 0 → ℕ) (Q : ℕ → ℕ → Type 0) (R : Bool → ℕ → Type 0) where
  a_path : ((m k : ℕ) → f ((s : U (suc m)) → Q (less (s 0)) k) ≤ 3) → f (U 0 → Q 0 7) ≡ 3
  a_path lem = grind (arith, lem)

  a_square : ((n : ℕ) → f ((s : (i j : 𝕀) → Bool [ i = 0 ↦ true ]) → R (not (s 0 0)) n) ≡ 3) → f ((s : (i j : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. x ]) → R false 7) ≡ 3
  a_square lem = grind (arith, lem)
",
    );
    for name in ["a_path", "a_square"] {
        assert!(
            said[name].1.starts_with("grind-"),
            "{name}: {}",
            said[name].2
        );
    }
}

#[test]
fn a_function_in_a_lemmas_call_is_matched_at_a_variable() {
    proves(
        "called",
        "(arith, all-below)",
        &["(l : List ℕ) → most l < 32 → All (λ a. suc a ≤ 31 + 1) l"],
    );
}

#[test]
fn an_invariant_is_carried_along_calls_by_its_name() {
    proves(
        "invariant",
        "arith steps 100000",
        &[
            "(U : ℕ → ℕ → Type 0) (a b c d e : ℕ) → (Inv U a → Inv U b × (b ≤ a)) → (Inv U b → Inv U c × (c ≤ b)) → (Inv U c → Inv U d × (d ≤ c)) → (Inv U d → Inv U e × (e ≤ d)) → Inv U a → Inv U e",
            "(U : ℕ → ℕ → Type 0) (a b c d e : ℕ) → (Both U a → Both U b × (b ≤ a)) → (Both U b → Both U c × (c ≤ b)) → (Both U c → Both U d × (d ≤ c)) → (Both U d → Both U e × (e ≤ d)) → Both U a → Both U e",
            "(U : ℕ → ℕ → Type 0) (a b c : ℕ) → ((Both U a → Both U b) ⊎ (b ≡ a)) → (Both U b → Both U c) → Both U a → Both U c",
            // (a lemma's key may stand in a field)
            "(U : ℕ → ℕ → Type 0) (f : ℕ → ℕ) → ((x : ℕ) → Both U (f x)) → f 3 ≤ 9",
            "(P : ℕ → Type 0) (h : ℕ → ℕ) → Grows h → (((x : ℕ) × P x) → ⊥) → (n : ℕ) → P n → h n ≡ 77",
            "(g h : ℕ → ℕ) → Grows h → ((b : ℕ) → ((x : ℕ) × (x ≡ h (b + 1))) → g b ≡ 0) → (b : ℕ) → g b ≡ 0",
        ],
    );
}

#[test]
fn a_search_by_name_that_fails_leaves_the_first_attempt_its_steps() {
    let cases: String = (0..9)
        .map(|i| format!("((a{i} ≡ 0) ⊎ (a{i} ≡ 1)) → "))
        .collect();
    let dear = format!(
        "(a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) → {cases}(k : ℕ) → a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 ≤ 8 + k"
    );
    let text = format!(
        "t : (h g : ℕ → ℕ) → Tower h 15 → (A B : Type 0) → A ⊎ B → ((x : ℕ) → A → ({dear}) → Least g x) → (x : ℕ) → g x ≡ 0 → Least g x\nt h g w = grind arith\n"
    );
    assert_eq!(report("own-share", &text)["t"].0, "admitted");
}

#[test]
fn a_value_that_stands_at_two_types_joins_no_terms_of_them() {
    proves(
        "one-value",
        "arith",
        &[
            "(b : Bool) (x : ℕ) (y : Bool) (f : Option ℕ → Option Bool → ℕ) → b ≡ false → f (either b (some x) none) (either b (some y) none) ≡ f none none",
            "(X Y : Type 0) (b : Bool) (x : X) (y : Y) (f : Option X → Option Y → ℕ) → b ≡ true → f (either b none (some x)) (either b none (some y)) ≡ f none none",
            "(p : Option ℕ × ℕ) (q : Option Bool × ℕ) → p ≡ (none, 1) → q ≡ (none, 1) → p.1 ≡ q.1",
            "(a c : ℕ) (u : ℕ ⊎ Bool) (v : ℕ ⊎ ℕ) → u ≡ inl a → u ≡ inl c → v ≡ inl a → v ≡ inl c",
            "(b : Bool) (x : ℕ) (e : Bool) (f : ℕ) (u : ℕ ⊎ Bool) (v : ℕ ⊎ ℕ) → u ≡ either b (inl x) (inr e) → v ≡ either b (inl x) (inr f) → isLeft u ≡ isLeft v",
            "(A B : Type 0) (b : B) (x : Option A) (y : Option B) → A ≡ B → x ≡ none → y ≡ none → y ≡ some b → ⊥",
            "(l : List ℕ) (x : Option ℕ) (y z : ℕ) (g : Option ℕ → ℕ → ℕ) → x ≡ some z → y ≡ z → each (λ a. g (some y) a) l ≡ each (λ a. g x a) l",
            "(a : ℕ) (x y : Option (a ≡ a)) → x ≡ some (λ i. a) → y ≡ some refl → x ≡ y",
            "(b c d : ℕ) (w : Option (ℕ × Option ℕ)) (x : Option (ℕ × Option Bool)) → x ≡ some (c, none) → w ≡ some (b, none) → some (b, none) ≡ x → ◌≡◌ {A = Option (ℕ × Option ℕ)} (some (c, none)) (some (d, none)) → b ≡ d",
            "(f : Option ℕ → ℕ) (g : Option Bool → ℕ) (P : ℕ → Type 0) → f ≡ (λ _. 0) → g ≡ (λ _. 0) → P (f none) → P (g none)",
            "(b : Bool) (p : Option ℕ × ℕ) (q : Option Bool × ℕ) (c : ℕ) → p ≡ (none, c) → q ≡ (none, c) → pick b p.1 0 ≡ pick b q.1 0",
            "(a c : ℕ) (s t : ℕ ⊎ ℕ) (w : ℕ ⊎ Bool) (f : ℕ ⊎ ℕ → ℕ) → s ≡ inl a → t ≡ inl c → f s ≡ a → w ≡ inl a → w ≡ inl c → f s ≡ f t",
            "(a c : ℕ) (w : ℕ ⊎ Bool) (f : ℕ ⊎ ℕ → ℕ) → w ≡ inl a → w ≡ inl c → f (inl a) ≡ f (inl c)",
        ],
    );
}

#[test]
fn a_value_at_two_types_moves_at_each_by_its_own_way() {
    proves(
        "each-type",
        "arith",
        &[
            "(a b : ℕ) (s : ℕ ⊎ Bool) (f : ℕ ⊎ Bool → ℕ ⊎ ℕ → ℕ) → s ≡ inl a → s ≡ inl b → f (inl a) (inl a) ≡ f (inl b) (inl b)",
            "(a b : ℕ) (s : ℕ ⊎ ℕ) (f : ℕ ⊎ Bool → ℕ ⊎ ℕ → ℕ) → s ≡ inl a → s ≡ inl b → f (inl a) (inl a) ≡ f (inl b) (inl b)",
            "(a b : ℕ) (s : ℕ ⊎ Bool) → s ≡ inl a → s ≡ inl b → Path ((ℕ ⊎ Bool) × (ℕ ⊎ ℕ)) (inl a, inl a) (inl b, inl b)",
            "(A B : Type 0) (a b : ℕ) (s : ℕ × List A) (f : ℕ × List A → ℕ × List B → ℕ) → s ≡ (a, []) → s ≡ (b, []) → f (a, []) (a, []) ≡ f (b, []) (b, [])",
        ],
    );
}

#[test]
fn a_test_says_what_the_order_is() {
    proves(
        "compare",
        "arith",
        &[
            "(a b : ℕ) → leb a b ≡ true → a ≤ b",
            "(a b : ℕ) → a ≤ b → leb a b ≡ true",
            "(a b : ℕ) → leb a b ≡ false → b < a",
            "(a b c : ℕ) → leb a b ≡ true → leb b c ≡ true → leb a c ≡ true",
            "(n : ℕ) → leb (suc n) 0 ≡ true → ⊥",
            "(a b : ℕ) → pick (leb a b) a b ≤ b",
        ],
    );
}

#[test]
fn search_proves_a_goal_with_a_value_at_two_types_within_few_fits() {
    let text = "t : (b : Bool) (x : ℕ) (y : Bool) (f : Option ℕ → Option Bool → ℕ) (m0 m1 m2 m3 m4 m5 m6 m7 m8 : ℕ) → b ≡ false → m0 ≤ m1 → m1 ≤ m2 → m2 ≤ m3 → m3 ≤ m4 → m4 ≤ m5 → m5 ≤ m6 → m6 ≤ m7 → m7 ≤ m8 → m8 ≤ f none none → m0 ≤ f (either b (some x) none) (either b (some y) none) + 1
t b x y f m0 m1 m2 m3 m4 m5 m6 m7 m8 h h0 h1 h2 h3 h4 h5 h6 h7 h8 = search arith fits 1
";
    let said = report("two-types-fits", text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_chain_of_calls_is_checked_call_by_call() {
    let each = |f: &dyn Fn(u32) -> String| (1..=16).map(f).collect::<String>();
    let nested = (1..=16).fold("s0".to_string(), |s, j| format!("(step {s} k{j})"));
    let goal = format!(
        "(s0{} : Pt) ({}: ℕ) → {}s16 ≡ {nested}",
        each(&|j| format!(" s{j}")),
        each(&|j| format!("k{j} ")),
        each(&|j| format!("s{j} ≡ step s{} k{j} → ", j - 1))
    );
    for step in [
        "record { x = pick (leb s.x s.y) (s.x + k) s.x; y = s.y + 1 }",
        "either (leb s.x s.y) (record { x = s.x + k; y = s.y }) (record { x = s.x; y = s.y + 1 })",
    ] {
        let text = format!(
            "abbrev step : Pt → ℕ → Pt\nstep s k = {step}\n\nt : {goal}\nt = grind arith steps 100000\n\nu : {goal}\nu = search arith steps 200000\n"
        );
        let said = report("chain", &text);
        assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
        assert_eq!(said["u"].0, "admitted", "{}", said["u"].2);
    }
    let text = "abbrev wide : {A : Type 0} → (A → A → A) → A → A
wide h a = let b = h a a in let c = h b b in let d = h c c in let e = h d d in let f = h e e in let g = h f f in let i = h g g in let j = h i i in let k = h j j in let l = h k k in h l l

abbrev twice : {A : Type 0} → (A → A → A) → ℕ → A → A
twice h zero a = wide h a
twice h (suc n) a = either (evenb n) (twice h n a) (twice h n a)

t : (h : ℕ → ℕ → ℕ) (x y : ℕ) → x ≡ y → twice h 40 x ≡ twice h 40 y
t = grind arith

u : (A : Type 0) (h : A → A → A) (x y : A) → x ≡ y → twice h 300 x ≡ twice h 300 y
u = grind arith
";
    let said = report("chain-twice", text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
    assert_eq!(said["u"].0, "admitted", "{}", said["u"].2);
}

#[test]
fn a_computation_brings_no_fact_into_a_proof() {
    let text = "abbrev keep : Bool → List ℕ → List ℕ
keep true t = t
keep false t = []

t : (x a b c d y : Bool) (u : List ℕ) → x ≡ a → a ≡ b → b ≡ c → c ≡ d → d ≡ y → keep y u ≡ u → (keep x (keep y u) ≡ keep y u → x ≡ true) → x ≡ true
t = grind arith

abbrev both : (ℕ → ℕ → ℕ) → ℕ → ℕ
both h t = h t t

abbrev tower : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
tower h zero x = x
tower h (suc k) x = both h (tower h k x)

u : (x a b c d y : Bool) (u r : List ℕ) (h : ℕ → ℕ → ℕ) (p q : ℕ) → (tower h 40 p ≡ tower h 40 q → x ≡ true) → (keep y u ≡ r) ⊎ (keep y u ≡ r) → x ≡ a → a ≡ b → b ≡ c → c ≡ d → d ≡ y → keep y u ≡ u → p ≡ q → keep x (keep y u) ≡ r
u = grind arith

v : (x a y : Bool) (u r : List ℕ) (h : ℕ → ℕ → ℕ) (b : ℕ → Bool) (p q : ℕ) → (x ≡ b (tower h 20 p)) ⊎ (x ≡ b (tower h 20 p)) → (keep y u ≡ r) ⊎ (keep y u ≡ r) → (p ≡ q → x ≡ a) → a ≡ y → keep y u ≡ u → p ≡ q → b (tower h 20 q) ≡ true → keep x (keep y u) ≡ r
v = grind arith
";
    let said = report("not-on-itself", text);
    for name in ["t", "u", "v"] {
        assert_eq!(said[name].0, "admitted", "{}", said[name].2);
    }
}

#[test]
fn a_name_for_a_fields_type_is_not_written_with_its_long_arguments() {
    let long = "v.p ∷ ".repeat(40);
    let steps = |tag: &str, of_items: &str| {
        let links: String = (1..=20)
            .map(|j| {
                let before = j - 1;
                format!(
                    "record C{j} : Type 0 where\n  before : C{before}\n  v : V\n  ok : Bool\n  is : ok ≡ true\n  so : (at ({long}[]) v).items ≡ either ok (0 ∷ before.v.items) before.v.items\n\n"
                )
            })
            .collect();
        let text = format!(
            "abbrev Items : ℕ → ℕ → ℕ → Type 0
Items _ _ _ = List ℕ

record V : Type 0 where
  p : ℕ
  q : ℕ
  r : ℕ
  items : {of_items}

abbrev at : List ℕ → V → V
at _ v = v

record C0 : Type 0 where
  v : V

{links}t : (c : C20) → len c.v.items ≡ len c{}.v.items + 20
t c = grind arith
",
            ".before".repeat(20)
        );
        kernel_steps(tag, &text)["t"]
    };
    let (named, plain) = (steps("named", "Items p q r"), steps("plain", "List ℕ"));
    assert!(
        named < 2 * plain,
        "kernel steps: {named} under the name, {plain} with the type written out"
    );
}

#[test]
fn a_short_name_for_a_long_type_is_written_as_the_name() {
    let each = |f: &dyn Fn(u32) -> String| (1..=40).map(f).collect::<String>();
    let text = format!(
        "abbrev Deep : Type 0
Deep = {}ℕ{}

t : (x0 {}: Deep) → {}x0 ≡ x40
t = grind arith
",
        "List (".repeat(300),
        ")".repeat(300),
        each(&|j| format!("x{j} ")),
        each(&|j| format!("x{} ≡ x{j} → ", j - 1))
    );
    let steps = kernel_steps("deep", &text)["t"];
    assert!(steps < 20_000, "kernel steps: {steps}");
}

/// A goal, or the part that is left, is a record that only another module can build.
#[test]
fn a_private_field_is_told() {
    let shut = "from Prim.Native.Nat use ℕ, ◌≤◌\n\npub record Good (a : ℕ) : Type 0 where\n  pub low : a ≤ 4\n  small : a ≤ 3\n";
    let calls = [
        "search arith",
        "grind arith",
        "grind_qf arith",
        "assumption",
    ];
    let text: String = (calls.iter().enumerate())
        .map(|(n, call)| {
            format!("whole{n} : (a : ℕ) → a ≤ 3 → Good a\nwhole{n} a h = {call}\n\npart{n} : (a : ℕ) → a ≤ 3 → (a ≤ 3) × Good a\npart{n} a h = {call}\n\n")
        })
        .collect();
    let text = format!("mod Shut\nfrom scratch.Shut use Good\n{HEAD}{text}");
    let out = run("shut", &[("Lib.antt", &text), ("Shut.antt", shut)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let all = doc["declarations"].as_array().expect("declarations").iter();
    let told = "The field `small` of the record `Good` is private to another module";
    let once = |d: &&serde_json::Value| {
        let said = d["errors"][0]["message"].as_str().unwrap_or_default();
        said.matches(told).count() == 1
    };
    let said = all.filter(once);
    assert_eq!(said.count(), 2 * calls.len());
}

/// A hypothesis of a record that only another module can open fits a lemma's premise whole.
#[test]
fn a_record_with_a_private_field_is_a_key() {
    let shut = "from Prim.Native.Nat use ℕ, ◌≤◌\n\npub record Good (a : ℕ) : Type 0 where\n  small : a ≤ 3\n";
    let text = "record In (a : ℕ) : Type 0 where
  out : Good a

bare : (s : ℕ → ℕ) → ((x : ℕ) → Good (s x) → x < 3) → (x : ℕ) → Good (s x) → x < 4
bare = grind

inside : (s : ℕ → ℕ) → ((x : ℕ) → In (s x) → x < 3) → (x : ℕ) → In (s x) → x < 4
inside = grind
";
    let text = format!("mod Shut\nfrom scratch.Shut use Good\n{HEAD}{text}");
    let out = run("key", &[("Lib.antt", &text), ("Shut.antt", shut)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let mut all = doc["declarations"].as_array().expect("declarations").iter();
    assert_eq!(all.find(|d| d["status"] != "admitted"), None);
}

/// What the text's terms compute to may show such a field, but nothing is made up or taken apart by it.
#[test]
fn a_private_field_is_neither_written_nor_opened() {
    let shut = "from Prim.Native.Nat use ℕ, ◌<◌

pub record Box : Type 0 where
  n : ℕ

abbrev pub peek : Box → ℕ
peek b = b.n

abbrev pub mk : ℕ → Box
mk a = record { n = a }

pub record Low : Type 0 where
  pub v : ℕ
  lt : v < 8

abbrev pub low : (a : ℕ) → a < 8 → Low
low a p = record { v = a; lt = p }
";
    let refused = [
        "(P : ℕ → Type 0) → ((b : Box) → P (peek b)) → (a : ℕ) → P a",
        "(a b : ℕ) (p : a < 8) (q : b < 8) → a ≡ b → low a p ≡ low b q",
        "(l m : Low) → l.v ≡ m.v → l ≡ m",
        "(p q : Box) → peek p ≡ peek q → p ≡ q",
        "(g : Box → ℕ) (p q : Box) → peek p ≡ peek q → g p ≡ g q",
        "(a : ℕ) → (b : Box) × (peek b ≡ a)",
        "(a : ℕ) → a < 8 → Low",
        "(l : Low) → l.v < 8",
    ];
    let proved = [
        "(p q : Box) → p ≡ q → peek p ≡ peek q",
        "(a b : ℕ) → a ≡ b → mk a ≡ mk b",
        "(p : Box) (a : ℕ) → p ≡ mk a → peek p ≡ a",
        "(a : ℕ) (p q : a < 8) (g : Low → ℕ) → g (low a p) ≡ g (low a q)",
    ];
    let each = |(i, goal)| format!("g{i} : {goal}\ng{i} = grind le_prop\n\n");
    let goals = String::from_iter(refused.iter().chain(&proved).enumerate().map(each));
    let uses =
        "mod Shut\nfrom scratch.Shut use Box, peek, mk, Low, low\nfrom native.Bridge use le_prop\n";
    let text = format!("{uses}{HEAD}{goals}");
    let out = run("private", &[("Lib.antt", &text), ("Shut.antt", shut)]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let all = doc["declarations"].as_array().expect("declarations");
    for (i, goal) in refused.iter().chain(&proved).enumerate() {
        let it = all
            .iter()
            .find(|d| d["name"] == format!("g{i}"))
            .expect(goal);
        assert_eq!(it["status"] == "admitted", i >= refused.len(), "{goal}");
    }
}

/// The proof would name a level that no term may write. The call checks its proof, so the next call of a row has its turn.
#[test]
fn a_proof_that_does_not_check_is_refused_in_grinds_words() {
    let said = report(
        "unwritable-level",
        "data D {a} : Type 0 where
  c : D
  d : D → D

abbrev D1 {a} : Type 0
D1 = D {a + 16777216}

abbrev g {a} : D {a} → ℕ
g c = zero
g (d x) = suc (g x)

abbrev g1 {a} : D1 {a} → ℕ
g1 x = g {a + 16777216} x

axiom step : (x y : D1 {1}) → x ≡ d y → g1 {1} x ≡ suc (g1 {1} y)

alone : (x y : D1 {1}) → x ≡ d y → g1 {1} x ≡ suc (g1 {1} y)
alone = grind arith

ground : (x y : D1 {1}) → x ≡ d y → g1 {1} x ≡ suc (g1 {1} y)
ground = grind_qf arith

row : (x y : D1 {1}) → x ≡ d y → g1 {1} x ≡ suc (g1 {1} y)
row = first_of (grind arith, assumption step)
",
    );
    for name in ["alone", "ground"] {
        assert_eq!(said[name].1, "grind-proof-is-ill-typed", "{}", said[name].2);
    }
    assert_eq!(said["row"].0, "admitted", "{}", said["row"].2);
}

#[test]
fn a_record_moves_under_a_type_that_names_its_fields() {
    let said = report(
        "moves",
        "axiom Cmd : ℕ → ℕ → Type 0
axiom cmd : (a b : ℕ) → Cmd a b
axiom run : (s : Pt) → Cmd s.x s.y → ℕ

mod _ (s u : Pt) (p : s.x ≡ u.x) (q : s.y ≡ u.y) where
  searched : run s (cmd s.x s.y) ≡ run u (cmd u.x u.y)
  searched = grind

  decided : run s (cmd s.x s.y) ≡ run u (cmd u.x u.y)
  decided = grind_qf
",
    );
    for name in ["searched", "decided"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

/// The call gives no ill-typed proof, so the next call of the list has its turn.
#[test]
fn a_goal_with_no_well_typed_line_is_refused_in_grinds_words() {
    let goal = "(t : (f : ℕ → ℕ) → ex (f 0)) (g : ℕ → ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ x. 0) (λ x. x) → g (t (λ x. 0)) ≡ g (t (λ x. x))";
    let said = report(
        "ill-typed-left",
        &format!(
            "next : {goal}
next = first_of (grind arith, cc)

out : ◌≡◌ {{A = ℕ → ℕ}} (λ x. 0) (λ x. x) → (a b : ℕ) → a ≡ b
out e a b = let n : 0 ≡ 1 = ap (λ (f : ℕ → ℕ). f 1) e in omega (arith, n)

passed : {goal}
passed t g e = first_of (grind arith, search out)

beside : ({goal}) × (1 ≤ 2)
beside = (grind arith, omega arith)

searched : {goal}
searched = search arith
"
        ),
    );
    assert_eq!(said["next"].1, "grind-not-looked-into");
    assert_eq!(said["passed"].0, "admitted", "{}", said["passed"].2);
    assert_eq!(said["beside"].1, "grind-not-looked-into");
    assert_eq!(said["searched"].1, "search-no-proof");
}

/// The check of `grind_qf`'s proof fails for what `late` computes to, and `search` gives the term. After an edit of `late` the first proof holds, so a check over the cache must not keep
/// the second.
#[test]
fn what_a_call_read_for_a_refusal_holds_the_cached_term() {
    let late = |body: &str| {
        format!(
            "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌\nfrom std.Bool use Bool, true, false, ◌&&◌\n\nabbrev is0 : ℕ → Bool\nis0 zero = true\nis0 (suc n) = false\n\nabbrev pub dear : ℕ → ℕ → Bool\ndear zero n = true\ndear (suc k) n = dear k (n + n) && dear k (suc (n + n))\n\nabbrev pub late : ℕ → Bool\nlate n = {body}\n"
        )
    };
    let goal = "g (t (λ x. 0)) ≡ g (t (λ x. x))";
    let same = "◌≡◌ {A = ℕ → ℕ} (λ x. 0) (λ x. x)";
    let verdict = |body: &str| {
        let door = format!(
            "from Prim.Native.Nat use ℕ
from std.Path use ◌≡◌
from std.Bool use Bool, ◌&&◌
from Prim.Native.Nat.Arith use arith
from scratch.ReadLate use dear, late

abbrev both : ℕ → Bool
both n = dear 3 n && late n

pub H : Bool → Type 0
H b = ℕ

t : (f : ℕ → ℕ) → H (both (f 0))
unfolding H
t f = 0

g : H (both 0) → ℕ
g x = 0

out : {goal}
unfolding g
out = λ i. 0

door : {same} → {goal}
door e = first_of (grind_qf arith steps 400000, search (out))

chk : (e : {same}) → Id ({goal}) (door e) out
unfolding door
chk e = refl
"
        );
        let top = "mod ReadLate\nmod LeftDoor\npub from scratch.LeftDoor use H\n";
        let (late, door) = (("ReadLate.antt", &*late(body)), ("LeftDoor.antt", &*door));
        let out = run("read-late", &[("Lib.antt", top), late, door]);
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
        doc["verdict"].as_str().expect("a verdict").to_string()
    };
    for before in ["is0 n", "is0 (n + n)"] {
        assert_eq!(verdict(before), "accepted");
        assert_eq!(verdict("true"), "rejected:user", "{before}");
    }
}

#[test]
fn a_table_of_tests_is_checked_row_by_row() {
    let each = |n: u32, f: &dyn Fn(u32) -> String| (1..=n).map(f).collect::<String>();
    let word = |j: u32| format!("(same w ({j} ∷ {j} ∷ []))");
    let text = format!(
        "same : List ℕ → List ℕ → Bool
same a b = true

abbrev first : List (Bool × ℕ) → Option ℕ
first [] = none
first ((true, v) ∷ r) = some v
first ((false, v) ∷ r) = first r

record R0 (w : List ℕ) : Type 0 where
  start : ℕ

{}t : (w : List ℕ) → R30 w → same w [] ≡ true → first ({}(same w [], 0) ∷ []) ≡ some 0
t = grind arith
",
        each(30, &|j| format!(
            "record R{j} (w : List ℕ) : Type 0 where\n  before : R{} w\n  r : Bool\n  is : r ≡ {}\n  no : r ≡ false\n\n",
            j - 1,
            word(j)
        )),
        each(30, &|j| format!("({}, {j}) ∷ ", word(j)))
    );
    let steps = kernel_steps("table", &text)["t"];
    assert!(steps < 100_000, "{steps}");
}

#[test]
fn far_records_are_not_opened_if_the_near_ones_prove_the_goal() {
    let level = |j: u32| {
        format!(
            "record R{j} : Type 0 where\n  before : R{}\n  a : ℕ\n  b : Bool\n  is : pick b a 1 ≡ idle {}\n\n",
            j - 1,
            10_000 + j
        )
    };
    let text = format!(
        "abbrev idle : ℕ → ℕ
idle zero = 1
idle (suc n) = idle n

record R0 : Type 0 where
  start : ℕ

{}near : (c : R40) → c.a ≤ 1 → pick c.b c.a 0 ≤ 1
near = grind arith steps 400000

farther : (c : R10) → pick (c{far}).b (c{far}).a 1 ≤ 1
farther = grind arith

abbrev big : ℕ
big = idle 70001

abbrev bigger : ℕ
bigger = idle 70002

record S0 (x : ℕ) : Type 0 where
  mid : x ≤ 9

record S1 (x : ℕ) : Type 0 where
  before : S0 x
  is : big ≡ 1

record S2 (x : ℕ) : Type 0 where
  before : S1 x
  is : bigger ≡ 1
  either : x ≤ 3 ⊎ x ≤ 5

twice : (x : ℕ) (c : S2 x) → ℕ → x ≤ 9
twice x c zero = grind arith
twice x c (suc n) = grind arith

beside : (x : ℕ) (c : S2 x) → (x ≤ 9) × (ℕ → ℕ)
beside = λ x c. (grind arith, λ n. elim n [ zero ↦ 0 | suc zero ↦ 1 | suc (suc m) ↦ m ])
",
        (1..=40).map(level).collect::<String>(),
        far = ".before".repeat(9)
    );
    let said = report("near", &text);
    for name in ["near", "farther", "twice", "beside"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn opening_many_terms_counts_even_where_it_takes_few_steps() {
    let level = |j: u32| {
        let fields = (0..4).map(|k| format!("  p{k} : Pt\n  e{k} : g (p{k}).x ≡ (p{k}).y\n"));
        let fields: String = fields.collect();
        format!(
            "record R{j} (g : ℕ → ℕ) : Type 0 where\n  before : R{} g\n  b : Bool\n{fields}\n",
            j - 1
        )
    };
    let text = format!(
        "record R0 (g : ℕ → ℕ) : Type 0 where
  start : ℕ

{}t : (g : ℕ → ℕ) (c : R200 g) → pick c.b 1 0 ≤ 1
t g c = grind arith steps 400000
",
        (1..=200).map(level).collect::<String>()
    );
    let said = report("many-records", &text);
    assert_eq!(said["t"].0, "admitted", "{}", said["t"].2);
}

#[test]
fn a_failed_early_try_leaves_nothing_behind() {
    let goal = |k: usize| {
        let far = format!("f {}a{}", "(s ".repeat(k), ")".repeat(k));
        format!(
            "record Far{k} (f s : ℕ → ℕ) (a w : ℕ) : Type 0 where
  e : {far} ≡ 7
  q : (n : ℕ) → f n ≤ w + 1

record Mid{k} (f s : ℕ → ℕ) (a w : ℕ) : Type 0 where
  before : Far{k} f s a w

record Near{k} (f s p : ℕ → ℕ) (a w : ℕ) : Type 0 where
  before : Mid{k} f s a w
  is : idle 3100{k} ≡ 1
  step : (n : ℕ) → f n + p n ≤ f (s n)
  start : f a ≤ 9
  low : (n : ℕ) → f n ≡ 7 → 5 ≤ p n

t{k} : (f s p : ℕ → ℕ) (a w : ℕ) (c : Near{k} f s p a w) → 11 ≤ w
t{k} f s p a w c = grind arith

"
        )
    };
    let idle = "abbrev idle : ℕ → ℕ\nidle zero = 1\nidle (suc n) = idle n\n\n";
    let tree = (1..=14).map(|i| {
        let j = i - 1;
        format!("record A{i} (n : ℕ) : Type 0 where\n  l : A{j} n\n  r : A{j} (suc n)\n\n")
    });
    let wide = format!(
        "record A0 (n : ℕ) : Type 0 where
  x : ℕ
  y : ℕ

{}record Wide (h : ℕ → ℕ) (n : ℕ) : Type 0 where
  tree : A14 n
  last : h n ≤ h n

record L0 (f : ℕ → ℕ) (a w : ℕ) : Type 0 where
  e : f a ≡ 7
  q : (n : ℕ) → f n ≡ 7 → f n ≡ w

record L1 (f : ℕ → ℕ) (a w : ℕ) : Type 0 where
  before : L0 f a w

record L2 (f h : ℕ → ℕ) (a w : ℕ) : Type 0 where
  before : L1 f a w
  is : idle 30000 ≡ 1
  long-to-read : (n : ℕ) → h n ≤ 1000 → Wide h n

wide : (f h : ℕ → ℕ) (a w : ℕ) (c : L2 f h a w) → w ≡ 7
wide f h a w c = grind arith
",
        tree.collect::<String>()
    );
    let said = report("left-over", &format!("{idle}{}{}{wide}", goal(4), goal(5)));
    for name in ["t4", "t5", "wide"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_chain_of_opened_records_is_tried_in_other_ways() {
    let many = |line: &dyn Fn(u32) -> String| (0..70).map(line).collect::<String>();
    let link = |name: &str, j: u32, fields: &str| {
        let before = format!("  before : {name}{} f g s\n  open before use *\n", j - 1);
        format!("record {name}{j} (f g s : ℕ → ℕ) : Type 0 where\n{before}{fields}\n")
    };
    let text = [
        format!(
            "record A0 (f g s : ℕ → ℕ) : Type 0 where\n  on : (n : ℕ) → g n ≤ g (s n)\n{}\n",
            many(&|i| format!("  e{i} : g {i} ≤ 9\n"))
        ),
        link(
            "A",
            1,
            "  one : (n : ℕ) → f n ≡ f (s (s n)) + 1\n  two : (n : ℕ) → 3 ≤ f (s n)\n",
        ),
        "newest : (f g s : ℕ → ℕ) (c : A1 f g s) → 4 ≤ f 0\nnewest f g s c = grind arith\n\n"
            .into(),
        "split : (f g s : ℕ → ℕ) (c : A1 f g s) (p : Bool) → 4 ≤ pick p (f 0) (f 0)\nsplit f g s c p = grind arith\n\n"
            .into(),
        "record B0 (f g s : ℕ → ℕ) : Type 0 where\n  low : f 0 ≤ 2\n\n".into(),
        link(
            "B",
            1,
            &many(&|i| format!("  b{i} : Bool\n  e{i} : pick b{i} 1 2 ≤ g {i}\n")),
        ),
        (2..5).map(|j| link("B", j, "")).collect(),
        link(
            "B",
            5,
            "  u : ℕ → Bool\n  y : ℕ\n  is : pick (u (s (s (s (s (s (s (s (s 0))))))))) (f 0) 1 ≡ y\n",
        ),
        "nearest : (f g s : ℕ → ℕ) (c : B5 f g s) → c.y ≤ 2\nnearest f g s c = grind arith\n"
            .into(),
        "
abbrev idle : ℕ → ℕ
idle zero = 1
idle (suc n) = idle n

record C0 (x : ℕ) : Type 0 where
  low : x ≤ 2

record C1 (x : ℕ) : Type 0 where
  before : C0 x
  open before use *
  slow : idle 12000 ≡ 1

record C2 (x : ℕ) : Type 0 where
  c1 : C1 x
  open c1 use *

record C3 (x : ℕ) : Type 0 where
  c2 : C2 x
  open c2 use *

record C4 (x : ℕ) : Type 0 where
  c3 : C3 x
  open c3 use *

record C5 (x : ℕ) : Type 0 where
  c4 : C4 x
  open c4 use *

spent : (x : ℕ) → C5 x → x ≤ 3
spent x c = grind arith steps 40000

H : ℕ → Type 0
H n = n ≡ n

other : (f : ℕ → ℕ) → H (f 0)
unfolding H
other f = refl

from-4 : (n : ℕ) → 4 ≤ n → H n
unfolding H
from-4 n _ = refl

twice : (f g s : ℕ → ℕ) (c : A1 f g s) → idle 3000 ≡ 1 → Bool → H (f 0)
twice f g s c u true = first_of (grind (arith, from-4) steps 10000, search (arith, other))
twice f g s c u false = first_of (grind (arith, from-4) steps 10000, search (arith, other))
"
        .into(),
    ];
    let said = report("chains", &text.concat());
    for name in ["newest", "split", "nearest", "spent", "twice"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn products_follow_the_order_of_their_factors() {
    let said = report(
        "products",
        "share : (a p : ℕ) → p ≤ 100 → a * p / 100 ≤ a
share = grind arith

cell : (x y w h n : ℕ) → x < w → y < h → n ≡ w * h → y * w + x < n
cell = grind arith

cube : (x y z w h d : ℕ) → x < w → y < h → z < d → (z * h + y) * w + x < d * h * w
cube = grind arith

fits : (a b : ℕ) → a < 65536 → b < 65536 → a * b < 4294967296
fits = grind arith

above : (x y : ℕ) → 0 < x → y ≤ x * y
above = grind arith

cancel : (a b c : ℕ) → 0 < c → a * c ≤ b * c → a ≤ b
cancel = grind arith

back : (a b : ℕ) → 0 < b → a * b / b ≡ a
back = grind arith

both : (a b c d : ℕ) → a ≤ b → c ≤ d → a * c ≤ b * d
both = grind arith

root : (r lo hi : ℕ) → lo * lo ≤ r → r < hi * hi → lo < hi
root = grind arith

over : (a b : ℕ) → a ≤ 10 → a * b ≤ 9 * b
over = grind arith

asked : (x y w h : ℕ) → x < w → y < h → y * w + x < w * h
asked = search arith

data R : ℕ → ℕ → Type 0 where
  r0 : (n : ℕ) → R n n
  r1 : (n m : ℕ) → R n m → R n (suc m)

later : (f g : ℕ → ℕ) (a b c d e : ℕ) → ((n m : ℕ) → R n m → f n ≤ g m) → a < b → a * c < b * d → c * d ≤ a * e → 0 < c → 0 < d → b * e / c ≡ a * d + c % d → (c ≤ d) ⊎ (d < c) → (f a ≤ g (suc (suc a))) × (f a ≤ g (suc a))
later f g a b c d e l p q r s t u v = search (arith, l, r0, r1) steps 40000

abbrev idle : ℕ → ℕ
idle zero = 1
idle (suc n) = idle n

H : ℕ → Type 0
H n = n ≡ n

cheap : (x y m : ℕ) → x ≤ m → H (m * y)
unfolding H
cheap x y m p = refl

slow : (p q y : ℕ) → idle 96000 ≡ 1 → idle 9000 ≡ 1 → H ((p + q) * y)
unfolding H
slow p q y _ _ = refl

twice : (x y m : ℕ) → x ≤ m → 1 ≤ x * y → Bool → H (m * y)
twice x y m p o true = first_of (grind (arith, slow), search (arith, cheap))
twice x y m p o false = first_of (grind (arith, slow), search (arith, cheap))

slower : (p q y : ℕ) → idle 20000 ≡ 1 → H ((p + q) * y)
unfolding H
slower p q y _ = refl

late : (x y m : ℕ) → x ≤ m → 1 ≤ x * y → idle 990000 ≡ 1 → Bool → H (m * y)
late x y m p o u true = first_of (grind (arith, slower), search (arith, cheap))
late x y m p o u false = cheap x y m p
",
    );
    let proved = [
        "share", "cell", "cube", "fits", "above", "cancel", "back", "both", "root", "asked",
        "later", "twice", "late",
    ];
    for name in proved {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["over"].0, "rejected");
}

#[test]
fn a_quotient_by_an_unknown_follows_its_order() {
    let said = report(
        "quotients",
        "small : (x n : ℕ) → x < n → x % n ≡ x
small = grind arith

once_more : (x n : ℕ) → 0 < n → (x + n) % n ≡ x % n
once_more = grind arith

column : (i b j : ℕ) → j < b → (i * b + j) % b ≡ j
column = grind arith

wrapped : (h i c : ℕ) → h < c → i < c → c ≤ h + i → (h + i) % c ≡ h + i - c
wrapped = grind arith

twice : (x n : ℕ) → 0 < n → (x % n) % n ≡ x % n
twice = grind arith

ring : (h i j c : ℕ) → h < c → i < c → j < c → (h + i) % c ≡ (h + j) % c → i ≡ j
ring = grind arith

any : (x n : ℕ) → x % n ≡ x
any = grind arith

wide_ring : (h i j c : ℕ) → h < c → i ≤ c → j < c → (h + i) % c ≡ (h + j) % c → i ≡ j
wide_ring = grind arith
",
    );
    for name in ["small", "once_more", "column", "wrapped", "twice", "ring"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    for name in ["any", "wide_ring"] {
        assert_eq!(said[name].0, "rejected", "{name}");
    }
}

#[test]
fn a_hypothesis_is_taken_where_no_term_shows_its_variables() {
    let said = report(
        "at-last",
        "abbrev Tag : List ℕ → ℕ → Type 0
Tag text n = (n < 128) × (text ≡ n ∷ [])

abbrev read : List ℕ → ℕ → ℕ → ℕ
read [] _ d = d
read (a ∷ _) zero d = a
read (_ ∷ l) (suc i) d = read l i d

abbrev Within : List ℕ → ℕ → ℕ → Type 0
Within l i k = (d : ℕ) → (read l i d ≤ k) × (k ≤ read l i d + 9)

abbrev Divides : ℕ → ℕ → Type 0
Divides d x = (k : ℕ) × (x ≡ k * d)

one_point : (t : ℕ) → ((n : ℕ) → n ≡ t → n < 128) → t < 200
one_point = grind arith

under_a_constructor : (s t : List ℕ) (x : ℕ) → s ≡ t → ((n : ℕ) → Tag s n → ⊥) → Tag t x → ⊥
under_a_constructor = grind arith

equal_numbers : (l : List ℕ) (n k i : ℕ) → (Within l n k → ⊥) → i ≤ n → n ≤ i → Within l i k → ⊥
equal_numbers = grind arith

lower_bound : (a c lo hi : ℕ) → ((k : ℕ) → a ≤ k → k < 10 → c ≤ k → (lo ≤ k) × (k < hi)) → a ≡ 0 → c ≡ 5 → lo < hi
lower_bound = grind arith

upper_bound : (n : ℕ) → ((k : ℕ) → k < n → k + 1 < n) → n ≡ 0
upper_bound = grind arith

each : (l : List ℕ) (r : ℕ) → l ≡ 3 ∷ 1 ∷ 8 ∷ 5 ∷ [] → r < len l → ((k : ℕ) → k < len l → get l k ≤ get l r) → r ≡ 2
each = grind arith

any_default : (l : List ℕ) (n : ℕ) → ((k : ℕ) (c : Color) → k < len l → (j : ℕ) × (j < n)) → 0 < len l → 0 < n
any_default = grind arith

witness : (a b : ℕ) → a < b → (k : ℕ) × (a ≤ k) × (k < b)
witness = grind arith

in_a_premise : (x y : ℕ) (P : ℕ → Type 0) → y ≡ 0 → ((d : ℕ) → Divides d x → Divides d y → P d) → P x
in_a_premise = grind arith

other_point : (t : ℕ) → ((n : ℕ) → n ≡ t + 1 → n < 128) → t < 126
other_point = grind arith

empty_range : (n : ℕ) → ((k : ℕ) → k < n → 3 ≤ k) → n ≡ 1
empty_range = grind arith

no_witness : (a b : ℕ) → a ≤ b → (k : ℕ) × (a ≤ k) × (k < b)
no_witness = grind arith
",
    );
    let refused = ["other_point", "empty_range", "no_witness"];
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = match refused.contains(&name.as_str()) {
            true => "rejected",
            false => "admitted",
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

/// At a bound of the hypothesis the first call computes `ack 7 7`; in `found` it finds 2. The last call of `beside` needs its last search, after three such calls.
#[test]
fn the_last_search_takes_nothing_from_a_later_call() {
    let text = "abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero x = x
iter f (suc n) x = f (iter f n x)

abbrev ack : ℕ → ℕ → ℕ
ack zero = λ n. suc n
ack (suc m) = λ n. iter (ack m) (suc n) 1

hidden : ℕ → ℕ
hidden x = x

hidden_is : (x : ℕ) → hidden x ≡ x
unfolding hidden
hidden_is x = refl

second : (x : ℕ) (g : ℕ → ℕ) → ((n : ℕ) → g n ≡ ack n n) → ((k : ℕ) → k < 8 → k ≤ g k) → x ≤ hidden x
second = first_of (grind arith, grind (arith, hidden_is))

alone : (x : ℕ) (g : ℕ → ℕ) → ((n : ℕ) → g n ≡ ack n n) → ((k : ℕ) → k < 8 → k ≤ g k) → x ≤ hidden x
alone = grind arith

abbrev Heavy : ℕ → Type 0
Heavy x = (g : ℕ → ℕ) → ((n : ℕ) → g n ≡ ack n n) → ((k : ℕ) → k < 8 → k ≤ g k) → x ≤ hidden x

beside : (x t : ℕ) → Heavy x × Heavy x × Heavy x × (((n : ℕ) → n ≡ t → n < 128) → t ≤ 200)
beside x t =
  ( first_of (grind arith, grind (arith, hidden_is))
  , first_of (grind arith, grind (arith, hidden_is))
  , first_of (grind arith, grind (arith, hidden_is))
  , grind arith )

other : ℕ
other = 0

in_place : (x : ℕ) → Heavy x
in_place x = unfold other in first_of (grind arith, grind (arith, hidden_is))

checked_after : (x n : ℕ) → Heavy x × Heavy x × Heavy x × (n + 1 ≤ n)
checked_after x n = unfold other in
  ( first_of (grind arith, grind (arith, hidden_is))
  , first_of (grind arith, grind (arith, hidden_is))
  , first_of (grind arith, grind (arith, hidden_is))
  , grind arith )

abbrev five : (n : ℕ) × (2 ≤ n) × (n < 9)
five = (5, omega arith, omega arith)

abbrev found : (n : ℕ) × (2 ≤ n) × (n < 9)
found = first_of (grind arith, grind (arith, five))

found_two : found.0 ≡ 2
found_two = refl
";
    let said = report("last-search", text);
    for name in ["found_two", "second", "beside", "in_place"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(
        said["alone"].1, "grind-not-looked-into",
        "{}",
        said["alone"].2
    );
    assert_eq!(said["checked_after"].1, "grind-goal-fails");
    let files = [("Lib.antt", &*format!("{HEAD}{text}"))];
    let for_the_editor = run_as("tokens", "last-search-tokens", &files).stdout;
    let for_the_editor = String::from_utf8_lossy(&for_the_editor);
    assert!(for_the_editor.contains("found_two") && !for_the_editor.contains("shows no types"));
}

/// The first call comes to the value 7 for `x`, and its check of that value computes `ack 7 7`.
#[test]
fn the_check_of_values_takes_nothing_from_a_later_call() {
    let goal = "(x : ℕ) → 7 ≤ x → x ≤ iter suc (ack x x) x";
    let text = format!(
        "abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero x = x
iter f (suc n) x = f (iter f n x)

abbrev ack : ℕ → ℕ → ℕ
ack zero = λ n. suc n
ack (suc m) = λ n. iter (ack m) (suc n) 1

grows : (n x : ℕ) → x ≤ iter suc n x
grows zero x = omega arith
grows (suc n) x = omega (arith, grows n x)

second : {goal}
second = first_of (grind arith, grind (arith, grows))

other : ℕ
other = 0

in_place : {goal}
in_place = unfold other in first_of (grind arith, grind (arith, grows))

by_search : {goal}
by_search = first_of (search arith, grind (arith, grows))

alone : {goal}
alone = grind arith

later : (x k y : ℕ) → 7 ≤ x → y ≡ ack x x → 0 < 2 ^ k
later = grind arith

looked : (x y : ℕ) → 7 ≤ x → y ≡ ack x x → (g : ℕ → ℕ) → ((x : ℕ) → (n : ℕ) × (n ≡ g x) × (x < n)) → (a : ℕ) → a < g a
looked = grind arith
"
    );
    let said = report("long-check", &text);
    for name in ["second", "in_place", "by_search", "later", "looked"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["alone"].1, "grind-count-met", "{}", said["alone"].2);
}

/// The hypothesis computes `ack 7 7`; `ack 3 6` takes 330,000 steps.
#[test]
fn one_computation_does_not_run_far_past_the_steps() {
    let goal = "(x : ℕ) (f : ℕ → ℕ) → f (ack 7 7) ≤ x → x ≤ x + 1";
    let text = format!(
        "abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero x = x
iter f (suc n) x = f (iter f n x)

abbrev ack : ℕ → ℕ → ℕ
ack zero = λ n. suc n
ack (suc m) = λ n. iter (ack m) (suc n) 1

by_grind_qf : {goal}
by_grind_qf = grind_qf arith steps 1000

by_grind : {goal}
by_grind = grind arith steps 1000

later : {goal}
later = first_of (grind_qf arith steps 1000, grind arith steps 1000, omega arith)

needed : (x : ℕ) → x + ack 3 6 ≡ 509 + x
needed = grind_qf arith steps 400000

record First (f : ℕ → ℕ) : Type 0 where
  low : f 0 ≤ 9

record Next (f g : ℕ → ℕ) : Type 0 where
  before : First f
  open before use *
  long : g (ack 7 7) ≤ 9

-- the searches over the chain meet it again
chained : (f g : ℕ → ℕ) → Next f g → f 0 ≤ 9
chained = first_of (grind arith steps 100000, omega arith)
"
    );
    let said = report("runs-on", &text);
    for name in ["by_grind_qf", "by_grind"] {
        assert_eq!(said[name].1, "grind-count-met", "{}", said[name].2);
    }
    assert_eq!(said["needed"].0, "admitted", "{}", said["needed"].2);
    let steps = steps_of("elaboration", "runs-on-steps", &text);
    for name in ["later", "chained"] {
        let took = steps.get(name).expect("it is admitted");
        assert!(*took < 2_300_000, "{name}: {took}");
    }
}

#[test]
fn a_relation_is_used_by_its_constructors() {
    let said = report(
        "relations",
        "data Steps (R : ℕ → ℕ → Type 0) : ℕ → ℕ → Type 0 where
  done : (a : ℕ) → Steps R a a
  more : (a b c : ℕ) → Steps R a b → R b c → Steps R a c

data Even : ℕ → Type 0 where
  start : Even 0
  next : (n : ℕ) → Even n → Even (n + 2)

data Fits : List ℕ → List ℕ → Type 0 where
  empty : Fits [] []
  same : (c : ℕ) (p s : List ℕ) → 0 < c → Fits p s → Fits (c ∷ p) (c ∷ s)
  any : (c : ℕ) (p s : List ℕ) → Fits p s → Fits (0 ∷ p) (c ∷ s)

data Cells : ℕ → Type 0 where
  no_cell : Cells 0
  cell : (n : ℕ) → Cells n → Cells (suc n)

data Bare : (n : ℕ) → Cells n → Type 0 where
  bare : Bare 0 no_cell

Near : ℕ → ℕ → Type 0
Near a b = a < b

Near-trans : (a b c : ℕ) → Near a b → Near b c → Near a c
unfolding Near
Near-trans a b c p q = omega arith

abbrev sum_to : ℕ → ℕ
sum_to zero = 0
sum_to (suc n) = sum_to n + suc n

built : (R : ℕ → ℕ → Type 0) (a b c d : ℕ) → Steps R a b → R b c → c ≡ d → Steps R a d
built = grind (arith, done, more)

searched : (R : ℕ → ℕ → Type 0) (a b c : ℕ) → a ≤ b → b ≤ c → c ≤ a → Steps R a (b + c - a)
searched = search (arith, done)

stuck : (R : ℕ → ℕ → Type 0) (a b : ℕ) → ((x y : ℕ) → R x y → ⊥) → Steps R a b → a ≡ b
stuck = grind arith

odd : Even 3 → ⊥
odd = grind arith

before : (n : ℕ) → Even (n + 2) → Even n
before = grind arith

tails : (p s : List ℕ) (a b : ℕ) → Fits (a ∷ p) (b ∷ s) → Fits p s
tails = grind arith

unlike : (p s t : List ℕ) (a b : ℕ) → t ≡ b ∷ s → 0 < a → (a ≡ b → ⊥) → Fits (a ∷ p) t → ⊥
unlike = grind arith

forward : (a b c : ℕ) → Near a b → Near b c → (d : ℕ) × Near a d × (c ≤ d)
forward = grind (arith, Near-trans)

unrolled : (h : ℕ) → 0 < h → sum_to h ≡ sum_to (h - 1) + h
unrolled = grind arith

either : (h : ℕ) → h ≤ sum_to h
either = grind arith

heads : (p s : List ℕ) (a b : ℕ) → Fits (a ∷ p) (b ∷ s) → a ≡ b
heads = grind arith

successor : (n : ℕ) → Even n → Even (n + 1)
successor = grind (arith, start, next)

dependent : (n : ℕ) (r : Cells n) → Bare n r → n ≡ 1
dependent = grind arith
",
    );
    let refused = ["heads", "successor", "dependent"];
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = match refused.contains(&name.as_str()) {
            true => "rejected",
            false => "admitted",
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

#[test]
fn a_long_row_of_shared_tests_stays_cheap_for_the_kernel() {
    let lets: String = (0..40)
        .map(|k| {
            format!(
                "let b{} : Bool = either (b{k} && y) true (b{k} && x) in ",
                k + 1
            )
        })
        .collect();
    let text = format!(
        "abbrev run : Bool → Bool → Bool
run x y = let b0 : Bool = x in {lets}b40

t : (x y : Bool) → run x y ≡ true → x ≡ true
t x y h = grind_qf arith
"
    );
    let steps = kernel_steps("shared-tests", &text);
    assert!(steps.get("t").is_some_and(|n| *n < 300_000), "{steps:?}");
}

#[test]
fn the_cases_of_a_match_are_looked_at_only_at_plain_data() {
    let text = "data T : Bool → Type 0 where
  at_true : T true
  at_false : T false

abbrev R : Bool → Type 0
R true = Bool
R false = Bool → Bool

abbrev k : (b : Bool) → T b → R b
k _ at_true = true
k _ at_false = λ z. z

in_a_family : (x : T false) (y : Bool) → k false x y ≡ true
in_a_family x y = grind_qf arith

data Round : Type 0 where
  base : Round
  loop : (i : 𝕀) → Round [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev cst : Round → ℕ → ℕ
cst base n = n
cst (loop _) n = n

with_a_path : (x : Round) (a : ℕ) → cst x a ≡ suc a
with_a_path x a = grind_qf arith
";
    let all = report("plain-data-alone", text);
    for name in ["in_a_family", "with_a_path"] {
        let (status, _, words) = &all[name];
        assert!(
            status == "rejected" && words.contains("`grind_qf`"),
            "{name}: {words}"
        );
    }
}

#[test]
fn grind_qf_pays_once_for_what_it_asks_of_each_pair() {
    let facts: String = (0..20).map(|k| format!("h (a + {k}) ≤ {k} → ")).collect();
    let same = |l: &str, r: &str| format!("◌≡◌ {{A = ℕ → ℕ}} (λ x. {l}) (λ x. {r})");
    let pairs: String = (1..31)
        .map(|k| {
            format!(
                "({} → P {k}) → ",
                same(&format!("g x {k}"), &format!("g {k} x"))
            )
        })
        .collect();
    let text = format!(
        "t : (g : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (P : ℕ → Type 0) (a b : ℕ) → {facts}a ≡ b → ({} → P 0) → {pairs}P 0
t = grind_qf arith
",
        same("g x (x + a)", "g x (b + x)")
    );
    let steps = steps_of("elaboration", "pairs-of-functions", &text);
    assert!(steps.get("t").is_some_and(|n| *n < 45_000), "{steps:?}");
}

#[test]
fn what_a_signature_states_does_not_turn_on_the_body() {
    let said = report(
        "states",
        "data At (A : Type 0) : A → Type 0 where
  at : (q : A) → At A q

shut : ℕ
shut = 3

abbrev Says : ℕ → ℕ → Type 0
Says a b = At (Dec (a ≡ b)) (grind arith) → ℕ

unfolds : (a b : ℕ) → At (Dec (a ≡ b)) (grind arith) → ℕ
unfolds a b _ = unfold shut in 0

same : (a b : ℕ) → Says a b
same = unfolds

again : (a b : ℕ) → At (Dec (a ≡ b)) (grind arith) → ℕ
again = λ a b (p : At (Dec (a ≡ b)) (grind arith)). unfold shut in 0
",
    );
    for name in ["same", "again"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn under_only_a_call_goes_by_its_list_alone() {
    let said = report(
        "only",
        "record Dear (x a : ℕ) : Type 0 where
  below : x < a
  far : evenb 9000000 ≡ true

mod _ (x a b : ℕ) (s : Dear x a) (far : evenb 9000000 ≡ true) (e : a ≡ b) where
  by_grind_qf : x < b
  by_grind_qf = grind_qf only (s.below, e)

  by_grind : x < b
  by_grind = grind only (s.below, e)

  by_omega : x < b
  by_omega = omega only (s.below, e)

  by_search : x < b
  by_search = search only (arith, s.below, e)

  tried : x < b
  tried = first_of (cc only e, grind_qf only (s.below, e) steps 100000)

  alone : x + a ≡ a + x
  alone = omega only

  unlisted : x < b
  unlisted = grind_qf only s.below

  without : suc x < b
  without = grind_qf (s.below, e) steps 100000

bound : (x a b : ℕ) (s : Dear x a) → a ≡ b → x < b
bound x a b s = grind_qf only s.below

named : (x a : ℕ) (only : x < a) → x < a
named x a only = search only «only»

the_word : (x a : ℕ) (only : x < a) → x < a
the_word x a only = search only depth 3
",
    );
    for name in [
        "by_grind_qf",
        "by_grind",
        "by_omega",
        "by_search",
        "tried",
        "alone",
        "bound",
        "named",
    ] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
    assert_eq!(said["the_word"].0, "rejected");
    assert_eq!(said["unlisted"].1, "grind-qf-not-from-the-facts");
    assert!(
        said["unlisted"].2.starts_with("under `only`"),
        "{}",
        said["unlisted"].2
    );
    let without = &said["without"].2;
    assert!(without.contains("`grind_qf only (…)`"), "{without}");
}

#[test]
fn a_recursion_on_data_is_unrolled_once_before_a_refusal() {
    let said = report(
        "unrolled",
        "data Ex : Type 0 where
  num : ℕ → Ex
  neg : Ex → Ex

abbrev Small : Ex → Type 0
Small (num n) = Unit {0}
Small (neg a) = Small a × (0 ≤ 1)

tag : Ex → ℕ
tag (num n) = 0
tag (neg a) = 1

tag-neg : (a : Ex) → tag (neg a) ≡ 1
unfolding tag
tag-neg a = refl

empty : (l : List ℕ) → len l ≡ 0 → l ≡ []
empty = grind arith

long : (l : List ℕ) → 0 < most l → 0 < len l
long = grind arith

first : (l : List ℕ) (k : ℕ) → All (λ a. a < k) l → 0 < len l → get l 0 < k
first = grind arith

goal : (x : Ex) → tag x ≡ 0 → Small x
goal = grind (arith, tag-neg)

written : (l : List ℕ) → len l ≡ 2 → get l 0 ≡ 1 → get l 1 ≡ 2 → l ≡ 1 ∷ 2 ∷ []
written = grind arith

sides : (l : List ℕ) → (l ≡ []) ⊎ ((x : ℕ) × (r : List ℕ) × (l ≡ x ∷ r))
sides = grind arith

flat : (c : Option ℕ) → (c ≡ none) ⊎ ((n : ℕ) × (c ≡ some n))
flat = grind arith

numbers : (f : ℕ → ℕ) (n : ℕ) → ((i : ℕ) → 0 < n → f i ≡ 1) → (n ≡ 0) ⊎ ((i : ℕ) → f i ≡ 1)
numbers = grind arith

abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero x = x
iter f (suc n) x = f (iter f n x)

abbrev ack : ℕ → ℕ → ℕ
ack zero = λ n. suc n
ack (suc m) = λ n. iter (ack m) (suc n) 1

abbrev filled : List ℕ → ℕ
filled [] = 0
filled (a ∷ l) = 1 + 0 * filled l

runs_on : (x : ℕ) (l : List ℕ) → ack (filled l + 3) 9 ≤ x → (e : Ex) → 1 ≤ tag (neg e)
runs_on = first_of (grind arith, grind (arith, tag-neg))

given_back : (b : Bool) (x y m : ℕ) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : List ℕ) → x ≤ m → 0 < len l0 → 0 < len l1 → 0 < len l2 → 0 < len l3 → 0 < len l4 → 0 < len l5 → 0 < len l6 → 0 < len l7 → 0 < len l8 → 0 < len l9 → 0 < len l10 → 0 < len l11 → pick b 0 0 ≡ 0 → x * y ≤ m * y
given_back = grind arith steps 3000

by_induction : (l : List ℕ) → len (l ++ []) ≡ len l
by_induction = grind arith

round : (l m : List ℕ) → l ≡ 1 ∷ l → m ≡ l
round = grind arith
",
    );
    let refused = ["by_induction", "round"];
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = match refused.contains(&name.as_str()) {
            true => "rejected",
            false => "admitted",
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

#[test]
fn a_number_is_taken_at_a_successor_or_solved_for() {
    let goals = [
        "(l : List ℕ) (a k : ℕ) → ((i : ℕ) → i < len (a ∷ l) → get (a ∷ l) i ≤ k) → (i : ℕ) → i < len l → get l i ≤ k",
        "(l : List ℕ) (a i : ℕ) → i < len l → get l i ≡ 3 → (k : ℕ) × (k < len (a ∷ l)) × (get (a ∷ l) k ≡ 3)",
        "(l : List ℕ) (a : ℕ) → ((i : ℕ) → i < len (a ∷ l) → (y : ℕ) × (get (a ∷ l) i ≡ expN y)) → (i : ℕ) → i < len l → (y : ℕ) × (get l i ≡ expN y)",
        "(a b : ℕ) → a ≤ b → (k : ℕ) × (a + k ≡ b)",
        "(n : ℕ) → n % 2 ≡ 0 → (k : ℕ) × (n ≡ 2 * k)",
        "(n : ℕ) → (k : ℕ) × ((n ≡ 2 * k) ⊎ (n ≡ 2 * k + 1))",
        "(n : ℕ) → (n ≡ 0) ⊎ ((k : ℕ) × (n ≡ suc k))",
    ];
    proves("successor", "arith", &goals);
}

#[test]
fn numbers_are_split_on_under_a_goal_above_type_0() {
    let said = report(
        "above-type-0",
        "order {ℓ} : {A : Type ℓ} (f : ℕ → A) (x : A) (k : ℕ) → f 0 ≡ x → (0 < k → f k ≡ x) → f k ≡ x
order f x k p q = grind arith

equal {ℓ} : (P : Type ℓ) (k j : ℕ) → (k ≡ j → P) → ((k ≡ j → ⊥) → P) → P
equal = grind_qf arith

many : (P : ℕ → Type 1) (k : ℕ) → k ≤ 3 → P 0 → P 1 → P 2 → P 3 → P k
many = grind arith

premise {ℓ} : (P : ℕ → Type ℓ) (n : ℕ) → P 0 → ((k : ℕ) → 0 < k → P k) → (((j : ℕ) → P j) → n ≤ 3) → n ≤ 4
premise P n p q r = grind arith
",
    );
    for name in ["order", "equal", "many", "premise"] {
        assert_eq!(said[name].0, "admitted", "{name}: {}", said[name].2);
    }
}

#[test]
fn a_refusal_names_the_listed_lemmas_that_it_did_not_use() {
    let said = report(
        "not-used",
        "ruleset puts = (arith, len-put)

unfit : (l : List ℕ) → size l ≤ 3
unfit = grind (arith, len-put)

unproved : (l : List ℕ) (i j : ℕ) → get (put l i 7) j ≡ sealed 7
unproved = grind (arith, get-same, len-put)

brought : (l : List ℕ) → size l ≤ 3
brought = grind puts

taken : (l : List ℕ) → size (1 ∷ l) ≤ 3
taken = grind (arith, size-cons)
",
    );
    let unfit = "no term at which to take `len-put`; `len-put` was not used so far: list it with";
    assert!(said["unfit"].2.contains(unfit), "{}", said["unfit"].2);
    let unproved = "it did not apply `get-same`: a premise was not proved";
    assert!(
        said["unproved"].2.contains(unproved),
        "{}",
        said["unproved"].2
    );
    for name in ["brought", "taken"] {
        assert!(!said[name].2.contains("Up to there"), "{}", said[name].2);
    }
}

#[test]
fn a_refusal_names_the_hypotheses_that_had_no_instance() {
    let said = report(
        "not-taken",
        "record Laws (P : ℕ → Type 0) (a : ℕ) : Type 0 where
  one : (n : ℕ) → P n → sealed a ≡ 0

idle : (P : ℕ → Type 0) (a : ℕ) → ((n : ℕ) → P n → sealed a ≡ 0) → sealed a ≡ 0
idle P a h = grind

field : (P : ℕ → Type 0) (a : ℕ) → Laws P a → sealed a ≡ 0
field P a w = grind

at-a-count : (P : ℕ → Type 0) (g : ℕ → ℕ) (a : ℕ) → ((n : ℕ) → g n ≡ g (n + 1) + 1) → ((n : ℕ) → P n → g a ≡ 7) → g a ≡ 7
at-a-count P g a up h = grind

four : (P Q R S : ℕ → Type 0) (a : ℕ) → ((n : ℕ) → P n → sealed a ≡ 0) → ((n : ℕ) → Q n → sealed a ≡ 0) → ((n : ℕ) → R n → sealed a ≡ 0) → ((n : ℕ) → S n → sealed a ≡ 0) → sealed a ≡ 0
four P Q R S a h i j k = grind

twice : (g : ℕ → ℕ) (a : ℕ) → ((n : ℕ) → g n ≡ 1) → ((n : ℕ) → g n ≡ 1) → g a ≡ sealed a
twice g a h k = grind

unwritten : (P : ℕ → Type 0) (a : ℕ) {h : (n : ℕ) → P n → sealed a ≡ 0} → sealed a ≡ 0
unwritten P a = grind

listed : (a : ℕ) → ((n : ℕ) → n * 2 ≤ a) → sealed a ≤ 3
listed a h = grind (h 7)

listed-field : (P : ℕ → Type 0) (a : ℕ) → Laws P a → sealed a ≡ 0
listed-field P a w = grind (w.one 7)

listed-bare : (P : ℕ → Type 0) (a : ℕ) → ((n : ℕ) → P n → sealed a ≡ 0) → sealed a ≡ 0
listed-bare P a h = grind (h)

facts-alone : (P : ℕ → Type 0) (a : ℕ) → ((n : ℕ) → P n → sealed a ≡ 0) → sealed a ≡ 0
facts-alone P a h = grind_qf steps 10

pasted : (P : ℕ → Type 0) (a : ℕ) → Laws P a → ((n : ℕ) → P n) → sealed a ≡ 0
pasted P a w h = grind (w.one 3, h 3)
",
    );
    let says = |name: &str, what: &str| {
        assert!(said[name].2.contains(what), "{name}: {}", said[name].2);
    };
    says("idle", "no instance of `h` (if the goal needs one");
    says("field", "no instance of `w.one` (");
    assert_eq!(said["at-a-count"].1, "grind-count-met");
    says("at-a-count", "no instance of `h` (");
    says("four", "no instance of `h`, `i`, `j` (");
    says("listed-bare", "no instance of `h` (");
    for name in [
        "twice",
        "unwritten",
        "facts-alone",
        "listed",
        "listed-field",
    ] {
        assert_ne!(said[name].0, "admitted");
        assert!(!said[name].2.contains("no instance"), "{}", said[name].2);
    }
    assert_eq!(said["pasted"].0, "admitted", "{}", said["pasted"].2);
}

#[test]
fn a_refusal_tells_of_hypotheses_that_are_bound_as_blanks() {
    let said = report(
        "blanks",
        "by-omega : (a b : ℕ) → a < b → a + 1 ≤ b
by-omega a b _ = omega

by-grind : (a b : ℕ) → a < b → a + 1 ≤ b
by-grind = λ a b _. grind arith

by-cc : (g : ℕ → ℕ) (a b : ℕ) → a ≡ b → g a ≡ g b
by-cc g a b _ = cc

in-a-pattern : (a b c : ℕ) → a < c × c < b × c < 3 → a + 1 ≤ b
in-a-pattern a b c (_, _, _) = omega

implicit : (a b : ℕ) {h : a < b} → a + 1 ≤ b
implicit a b {h = _} = omega

unwritten : (a b : ℕ) {_ : a < b} → a + 2 ≤ b
unwritten a b = omega

under-only : (a b : ℕ) → a < b → a + 1 ≤ b
under-only a b _ = omega only arith

named : (a b : ℕ) → a < b → a + 1 ≤ b
named a b h = omega

record AllBelow (g : ℕ → ℕ) (a : ℕ) : Type 0 where
  all : {n : ℕ} → g n < a

at-a-label : (g : ℕ → ℕ) (a : ℕ) → AllBelow g a → g 0 < a
at-a-label g a (record { all = _ }) = grind

in-a-case : (n : ℕ) → n < 1 → n ≡ 0
in-a-case zero _ = refl
in-a-case (suc n) _ = omega
",
    );
    let told = |name: &str| {
        said[name]
            .2
            .contains("see an argument bound as `_`. If it's")
    };
    for name in ["by-omega", "by-grind", "by-cc", "in-a-case", "in-a-pattern"] {
        assert!(told(name), "{name}: {}", said[name].2);
    }
    for name in ["implicit", "unwritten", "under-only", "at-a-label"] {
        assert_ne!(said[name].0, "admitted");
        assert!(!told(name), "{}", said[name].2);
    }
    assert_eq!(said["named"].0, "admitted", "{}", said["named"].2);
}

#[test]
fn under_a_probe_the_remarks_stand_in_the_goals_block() {
    let text = "x : (f : ℕ → ℕ) (a : ℕ) → a < 3 → ((n : ℕ) → n * 2 ≤ a) → f a ≤ a\nx f a _ h = {! grind !}\n";
    let out = run_as("check", "probe", &[("Lib.antt", &format!("{HEAD}{text}"))]);
    let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    for line in ["the first search took no", "this tactic doesn't see"] {
        assert!(said.contains(&format!("\n  {line}")), "{said}");
    }
}

#[test]
fn a_lemma_has_more_keys_before_a_refusal() {
    let said = report(
        "more-keys",
        "word : ℕ → ℕ → ℕ
word k zero = 0
word k (suc d) = k + d

symbol : ℕ → ℕ → ℕ
symbol k d = k + d

word-suc : (k d : ℕ) → word k (suc d) ≡ symbol k d
unfolding word symbol
word-suc k d = refl

run : ℕ → List ℕ → ℕ
run d [] = 0
run d (b ∷ bs) = pick (evenb (symbol d 0)) b (run d bs)

run-cons : (u : Bool) (d b : ℕ) (bs : List ℕ) → evenb (symbol d 0) ≡ u → run d (b ∷ bs) ≡ pick u b (run d bs)
unfolding run
run-cons u d b bs e = ap (λ v. pick v b (run d bs)) e

first_call : (d b : ℕ) (bs : List ℕ) → evenb (symbol d 0) ≡ true → run d (b ∷ bs) ≡ b
first_call = grind (arith, run-cons)

other_side : (n a b : ℕ) → ((j : ℕ) → j < n → word a j ≡ word b j) → (d : ℕ) → d + 1 < n → symbol a d ≡ symbol b d
other_side = grind (arith, word-suc)

successor : (k j d : ℕ) → j ≡ d + 1 → word k j ≡ symbol k d
successor = grind (arith, word-suc)

constructor : (P : List ℕ → Type 0) → P [] → ((a : ℕ) (l : List ℕ) → P (a ∷ l)) → (l : List ℕ) → P l
constructor = grind arith

power : ((k h : ℕ) → k < h → 1 * 2 ^ k % 2 ^ h ≡ 2 ^ k) → (k : ℕ) → k < 8 → 1 * 2 ^ k % 2 ^ 32 ≡ 2 ^ k
power = grind arith

numeral : ((x a b : ℕ) → x < 2 ^ (a + b) → x / 2 ^ b < 2 ^ a) → (x n : ℕ) → 8 ≤ n → x < 2 ^ n → x / 2 ^ (n - 8) < 256
numeral = grind arith

inside : (f : ℕ → ℕ → ℕ) (x : ℕ) → ((k n : ℕ) → f n (2 ^ k) ≤ k + n) → f x 256 ≤ 8 + x
inside = grind arith

long : (f : ℕ → ℕ) → ((k : ℕ) → f (2 ^ k) ≡ k) → f (2 ^ 2000000 + 1) ≡ 3
long = grind arith
",
    );
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = if name == "long" {
            "rejected"
        } else {
            "admitted"
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

/// `escapes` and `round` do not follow.
#[test]
fn keys_fit_more_terms_in_a_later_attempt() {
    let (sum, deep, close) = ("ℕ ⊎ (".repeat(24), "inr (".repeat(24), ")".repeat(24));
    let cells = "1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9";
    let said = report(
        "wider-fits",
        &format!(
            "eqb : ℕ → ℕ → Bool
eqb a b = true

count : (ℕ → ℕ → Bool) → List ℕ → ℕ
count e l = 0

count-eqb : (l : List ℕ) → count eqb l ≤ 3
unfolding count
count-eqb l = omega arith

count-long : (t : ℕ → ℕ → ℕ → Bool) (m : ℕ) (l : List ℕ) → count (λ a b. t m a b) l ≤ m
unfolding count
count-long t m l = omega arith

abbrev first : (ℕ → ℕ → Bool) → List ℕ → Bool
first e [] = true
first e (x ∷ l) = e x x

record Above (x : ℕ) : Type 0 where
  next : ℕ
  is : next ≡ sealed x
  up : x ≤ next

above : (x : ℕ) → Above x
unfolding sealed
above x = record {{ next = x; is = refl; up = omega arith }}

long : (k : List ℕ) (n : ℕ) → n ≤ count (λ a b. eqb a b) k → n ≤ 3
long = grind (arith, count-eqb)

short : (t : ℕ → ℕ → ℕ → Bool) (k : List ℕ) (n : ℕ) → count (t (n + 1)) k ≤ n + 1
short = grind (arith, count-long)

computes : (k : List ℕ) → count (λ a b. either true (eqb a b) false) k ≤ 3
computes = grind (arith, count-eqb)

by_an_equation : (k : List ℕ) (e : ℕ → ℕ → Bool) → e ≡ eqb → count (λ a b. e a b) k ≤ 3
by_an_equation = grind (arith, count-eqb)

captured : (k : List ℕ) (b : Bool) → ((l : List ℕ) → first eqb l ≡ true) → b ≡ first (λ x y. eqb x y) k → b ≡ true
captured = grind arith

twice : (two : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (a : ℕ) → ((f : ℕ → ℕ) → two f f ≤ 1) → two (λ x. x + a) (λ y. pick true (y + a) 0) ≤ 2
twice = grind arith

nested : (hi : ((ℕ → ℕ) → ℕ) → ℕ → ℕ) (at : (ℕ → ℕ) → ℕ) (n : ℕ) → ((m k : ℕ) → hi (λ f. at (λ x. f (x + m))) k ≤ m) → hi (λ f. at (λ x. f (x + (n + 1)))) 0 ≤ n + 1
nested = grind arith

escapes : (sum : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) → ((c k : ℕ) → sum (λ i. c) k ≤ c) → sum (λ i. i + 1) n ≤ n + 1
escapes = grind arith

round : (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (P : (ℕ → ℕ) → ℕ → ℕ) → f ≡ (λ x. f x) → ((y z : ℕ) → P (g y) z ≤ y) → P f 1 ≤ 1
round = grind arith

variant : (f : {sum}ℕ{close} → ℕ) → ((n : ℕ) → f ({deep}n{close}) ≡ n) → (e : {sum}ℕ{close}) (a : ℕ) → e ≡ {deep}a{close} → f e ≤ a
variant = grind arith

cell : (f : List ℕ → ℕ) (a : ℕ) (l : List ℕ) → ((x : ℕ) → f ({cells} ∷ 10 ∷ 11 ∷ 12 ∷ x ∷ []) ≡ x) → l ≡ 12 ∷ a ∷ [] → f ({cells} ∷ 10 ∷ 11 ∷ l) ≤ a
cell = grind arith

tail : (f : List ℕ → ℕ) (a : ℕ) (r : List ℕ) → ((x y z : ℕ) → f (x ∷ y ∷ z ∷ []) ≤ z) → {cells} ∷ r ≡ {cells} ∷ 10 ∷ 11 ∷ a ∷ [] → f r ≤ a
tail = grind arith

field : (a : ℕ) → a ≤ sealed a
field = grind (arith, above)

pair : (g : ℕ → ℕ) → ((x : ℕ) → (n : ℕ) × (n ≡ g x) × (x < n)) → (a : ℕ) → a < g a
pair = grind arith

abbrev set : Pt → ℕ → Pt
set p v = record p {{ x = v }}

cons : (f : List ℕ → ℕ) → ((xs ys : List ℕ) → f (xs ++ ys) ≡ f xs + f ys) → (x : ℕ) (xs ys : List ℕ) → f ((x ∷ xs) ++ ys) ≡ f (x ∷ xs) + f ys
cons = grind arith

inside : (f : List ℕ → ℕ → ℕ) → ((xs ys : List ℕ) (k : ℕ) → f (xs ++ ys) k ≤ len xs) → (x : ℕ) (xs ys : List ℕ) → f ((x ∷ xs) ++ ys) 0 ≤ len xs + 1
inside = grind arith

over : (f : Pt → ℕ) → ((p : Pt) (v : ℕ) → f (set p v) ≤ f p + 1) → (p : Pt) → f (set (set p 3) 4) ≤ f (set p 3) + 1
over = grind arith

wanted : (k : List ℕ) (e : ℕ → ℕ → Bool) (n : ℕ) → e ≡ eqb → n ≤ count (λ a b. eqb a b) k → (n ≤ 3) × ((λ a b. eqb a b) ≡ e)
wanted = grind (arith, count-eqb)

listed : (g : ℕ → ℕ) → ((x : ℕ) → (n : ℕ) × (n ≡ g x) × (x < n)) → (a : ℕ) → a < g a
listed g h a = first_of (search arith, grind arith)

abbrev zip : (ℕ → ℕ → ℕ) → List ℕ → List ℕ → List ℕ
zip g [] ys = []
zip g (x ∷ xs) [] = []
zip g (x ∷ xs) (y ∷ ys) = g x y ∷ zip g xs ys

lanes : (P : List ℕ → Type 0) (f g : ℕ → ℕ → ℕ) (x : ℕ) (ys zs : List ℕ) → ((y : ℕ) (xs ys : List ℕ) → P (zip f (y ∷ xs) ys)) → ((xs ys : List ℕ) → P xs → P (zip g xs ys)) → P (zip g (zip f (x ∷ x ∷ x ∷ x ∷ []) ys) zs)
lanes = grind arith

abbrev fill : ℕ → List ℕ
fill zero = []
fill (suc n) = 0 ∷ fill n

counted : (i : ℕ) → i < 256 → get (put (fill 512) i 7) 300 ≡ 0
counted = grind (arith, get-other)
"
        ),
    );
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = match name.as_str() {
            "escapes" | "round" => "rejected",
            _ => "admitted",
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

/// A λ has the type of its place in a call that has computed, or in a type former, in a late run, which moves no proof of the runs before. `escapes` and `turned` do not follow.
#[test]
fn a_lambda_in_a_key_has_the_type_of_its_place() {
    let said = report(
        "lambda-in-a-call",
        "abbrev map : {A B : Type 0} → (A → B) → List A → List B
map f [] = []
map f (x ∷ l) = f x ∷ map f l

abbrev sum : List ℕ → ℕ
sum [] = 0
sum (x ∷ l) = x + sum l

abbrev Each : (ℕ → ℕ → Type 0) → List ℕ → List ℕ → Type 0
Each P [] ys = Unit {0}
Each P (x ∷ xs) [] = Unit {0}
Each P (x ∷ xs) (y ∷ ys) = P x y × Each P xs ys

abbrev both : ((ℕ → ℕ) × (ℕ → ℕ)) → List ℕ → ℕ
both fg [] = 0
both fg (x ∷ l) = fg.0 x + fg.1 (both fg l)

data Every (P : ℕ → Type 0) : List ℕ → Type 0 where
  done : Every P []
  next : (x : ℕ) (l : List ℕ) → P x → Every P l → Every P (x ∷ l)

record Pair (P : ℕ → Type 0) (a b : ℕ) : Type 0 where
  left : P a
  right : P b

numeral : ((k : ℕ) (l : List ℕ) → sum l ≤ sum (map (λ a. a + k) l)) → (m : List ℕ) → sum m ≤ sum (map (λ a. a + 2) m)
numeral = grind arith

variable : ((k : ℕ) (l : List ℕ) → sum l ≤ sum (map (λ a. a + k) l)) → (j : ℕ) (m : List ℕ) → sum m ≤ sum (map (λ a. a + j) m)
variable = grind arith

fired : (P Q : ℕ → Type 0) (op : ℕ → ℕ → ℕ → ℕ) → ((f : ℕ) (xs ys : List ℕ) → Each (λ a b. P (op f a b)) xs ys ⊎ (Q (len ys) → ⊥)) → (c : ℕ) (m : List ℕ) → Q (len m) → Each (λ a b. P (op 3 a b)) (c ∷ c ∷ []) m
fired = grind arith

paired : (P : ℕ → Type 0) → ((k : ℕ) (l : List ℕ) → P (both ((λ a. a * k), (λ a. a)) l)) → (m : List ℕ) → P (both ((λ a. a * 3), (λ a. a)) m)
paired = grind arith

two_types : ((A : Type 0) (l : List A) → map (λ x. x) l ≡ l) → (m : List ℕ) (b : List Bool) → (map (λ x. either true x x) b ≡ b) × (map (λ x. either true x x) m ≡ m)
two_types = grind arith

family : (Q : List ℕ → Type 0) → ((k : ℕ) (l : List ℕ) → Every (λ a. a ≤ k) l → Q l) → (m : List ℕ) → Every (λ a. a ≤ 3) m → Q m
family = grind arith

declared : (F : Type 0 → Type 0) → ((k a : ℕ) → F (Pair (λ x. x ≤ k) a a)) → (a : ℕ) → F (Pair (λ x. x ≤ 9) a a)
declared = grind arith

sixteen : (P Q : ℕ → Type 0) (op : ℕ → ℕ → ℕ → ℕ) → ((f : ℕ) (xs ys : List ℕ) → Each (λ a b. P (op f a b)) xs ys ⊎ (Q (len ys) → ⊥)) → (c : ℕ) (m : List ℕ) → Q (len m) → Each (λ a b. P (op 3 a b)) (c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ []) m
sixteen = grind arith

appended : (f : List ℕ → ℕ) → ((xs ys : List ℕ) → f ys ≤ f (xs ++ ys)) → (c : ℕ) (m : List ℕ) → f m ≤ f ((c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ c ∷ []) ++ m)
appended = grind arith

second_look : ((k : ℕ) (l : List ℕ) → sum l ≤ sum (map (λ a. a + k) l)) → (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) (m : List ℕ) → ((a b : ℕ) → f (a, b) ≡ a + b) → sum (map (λ a. a + 2) m) ≤ p.0 → sum m ≤ f p → (sum m ≤ p.0 + p.1) × (f p ≤ p.0 + p.1)
second_look = grind arith

idle_row : (S : (ℕ → ℕ) → List ℕ → ℕ) (u : ℕ → ℕ) (h : ℕ → ℕ → ℕ) (m : List ℕ) → ((k : ℕ) (l : List ℕ) → Every (λ a. a ≤ k) l → Every (λ a. a ≤ k + 1) l) → Every (λ a. a ≤ 2) m → ((k : ℕ) (l : List ℕ) → S (λ a. h a k) l ≤ u k) → ((x : ℕ) → u x ≤ x) → S (λ x. h x 3) m ≤ 4
idle_row = grind arith

in_either_order : (S : (ℕ → ℕ) → List ℕ → ℕ) (h : ℕ → ℕ → ℕ) → ((k : ℕ) (l : List ℕ) → S (λ a. h a k) l ≤ k) → ((k : ℕ) (l : List ℕ) → sum l ≤ sum (map (λ a. a + k) l)) → (m : List ℕ) → (S (λ x. h x 3) m ≤ 4) × (sum m ≤ sum (map (λ a. a + 2) m))
in_either_order = grind arith

unwr : Wr → ℕ
unwr (wr n) = n

abbrev Equal : Wr → Wr → Type 0
Equal p q = (unwr p ≤ unwr q) × (unwr q ≤ unwr p)

keeps_its_term : (m : List ℕ) (Q : Type 0) (a b : Wr) → ((p q : Wr) → Equal p q → Equal p q → p ≡ q) → unwr a ≡ unwr b → ((k : ℕ) (l : List ℕ) → Every (λ t. t ≤ k) l → Q) → Every (λ t. t ≤ 2) m → (w : (a ≡ b) ⊎ Q) × (isLeft w ≡ true)
keeps_its_term m Q a b good e lam ev = (grind arith, refl)

escapes : ((c : ℕ) (l : List ℕ) → sum (map (λ a. c) l) ≤ c * len l) → (P : ℕ → Type 0) (m : List ℕ) → P (sum (map (λ a. a + 1) m)) → P (len m)
escapes = grind arith

turned : (Q : ℕ → List ℕ → Type 0) → ((k : ℕ) (l : List ℕ) → Every (λ a. a ≤ k) l → Q k l) → (m : List ℕ) → Every (λ a. 3 ≤ a) m → Q 3 m
turned = grind arith
",
    );
    for (name, (status, _, words)) in said.iter().filter(|d| !HEAD.contains(d.0.as_str())) {
        let expected = match name.as_str() {
            "escapes" | "turned" => "rejected",
            _ => "admitted",
        };
        assert_eq!(status, expected, "{name}: {words}");
    }
}

/// A third look that meets a long computation is broken off, and the entries before it are not made again.
#[test]
fn a_third_look_that_is_broken_off_costs_its_own_steps_alone() {
    let steps = steps_of(
        "elaboration",
        "third-look-broken-off",
        "data Every (P : ℕ → Type 0) : List ℕ → Type 0 where
  done : Every P []
  next : (x : ℕ) (l : List ℕ) → P x → Every P l → Every P (x ∷ l)

unwr : Wr → ℕ
unwr (wr n) = n

abbrev Equal : Wr → Wr → Type 0
Equal p q = (unwr p ≤ unwr q) × (unwr q ≤ unwr p)

abbrev big : ℕ → ℕ
big k = either (evenb (k * 3000000)) 1 1

even : (n : ℕ) → evenb n ≡ true → evenb n ≡ true
even n p = p

plain : (a b : Wr) → ((p q : Wr) → Equal p q → Equal p q → p ≡ q) → unwr a ≡ unwr b → a ≡ b
plain a b u v = first_of (cc (even 10000 refl), grind arith)

beside : (m : List ℕ) (Q P : ℕ → Type 0) (g : ℕ → ℕ → ℕ) (a b : Wr) → ((p q : Wr) → Equal p q → Equal p q → p ≡ q) → unwr a ≡ unwr b → ((k : ℕ) (l : List ℕ) → Every (λ t. P (g k t)) l → Q (big k)) → Every (λ t. P (g 3 t)) m → a ≡ b
beside m Q P g a b u v w x = first_of (cc (even 10000 refl), grind arith)
",
    );
    assert!(steps["beside"] < steps["plain"] + 200_000, "{steps:?}");
}

/// The first call's term stands, a goal of many cases is not split first, and no look computes far.
#[test]
fn keys_that_fit_more_terms_leave_a_later_call_its_turn() {
    let steps = steps_of(
        "elaboration",
        "wider-fits-tried",
        "eqb : ℕ → ℕ → Bool
eqb a b = true

count : (ℕ → ℕ → Bool) → List ℕ → ℕ
count e l = 0

count-eqb : (l : List ℕ) → count eqb l ≤ 3
unfolding count
count-eqb l = omega arith

Good : Type 0
Good = ℕ

good : Good
unfolding Good
good = 0

abbrev Either : List ℕ → Type 0
Either k = (b : Bool) × ((pick b (count (λ x y. eqb x y) k) 9 ≤ 3) ⊎ Good)

abbrev second : (k : List ℕ) → Either k
second k = (false, inr good)

value : (k : List ℕ) (Q : ℕ → Type 0) → Q (count (λ x y. eqb x y) k) → (w : Either k) × (w.0 ≡ true)
value k Q q = (first_of (grind (arith, count-eqb), search (second k)), refl)

