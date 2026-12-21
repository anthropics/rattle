// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs that are long enough to be lowered: what they must not take for equal, and what they must share.

mod common;

const YES: u8 = 0;
const NO: u8 = 2;
const LIMIT: u8 = 3;

const BELOW: &str = "data B : Type 0 where
  t : B
  f : B

data N : Type 0 where
  z : N
  s : (n : N) → N

data L : Type 0 where
  nil : L
  cons : (b : B) → (l : L) → L

data W : Type 0 where
  leaf : W
  sup : (g : B → W) → W

not : B → B
not = λ b. elim B {0} (λ _. B) f t b

add : N → N → N
add = λ a b. elim N {0} (λ _. N) b (λ _ h. s h) a

dbl : N → N
dbl = λ a. add a a

spin : N → B → B
spin = λ n b. elim N {0} (λ _. B) b (λ _ h. h) n

bomb : N → B
bomb = λ n. spin (elim N {0} (λ _. N) (s z) (λ _ h. dbl h) (add n (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))) t

Fn : N → Type 0
Fn = λ n. elim N {1} (λ _. Type 0) B (λ _ r. B → r) n

";

fn num(n: usize) -> String {
    match n {
        0 => "z".into(),
        _ if n % 2 == 1 => format!("(s {})", num(n - 1)),
        _ => format!("(dbl {})", num(n / 2)),
    }
}

/// Each pair is equal. They are compared in order, after a run that is long enough.
fn claim(name: &str, pairs: &[(&str, &str)]) -> String {
    let side = |k: usize| String::from_iter(pairs.iter().map(|p| format!(" ({})", [p.0, p.1][k])));
    let (arrows, warm) = ("B → ".repeat(pairs.len()), num(20_000));
    format!(
        "{name} : (P : B → {arrows}Type 0) → P (spin {warm} t){} → P t{}\n{name} = λ P p. p\n\n",
        side(0),
        side(1)
    )
}

/// Definitions d0 to d40 of this type, each made of the one before.
#[cfg(not(antt_plain_way))]
fn tower(ty: &str, first: &str, next: &str) -> String {
    let one = |k: usize, body: &str| format!("d{k} : {ty}\nd{k} = {body}\n\n");
    let rest = (1..=40).map(|k| one(k, &next.replace('#', &format!("d{}", k - 1))));
    one(0, first) + &String::from_iter(rest)
}

/// The answers to the items whose names begin with "claim". All others are admitted.
fn answers(text: &str, bytes: u64) -> Vec<u8> {
    let text = format!("{BELOW}{}", text.trim());
    let ask = move || common::answers(&text, 1 << 23, bytes);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    let (claims, others): (Vec<_>, _) = all.into_iter().partition(|it| it.0.starts_with("claim"));
    others
        .iter()
        .for_each(|(name, answer)| assert_eq!(*answer, YES, "{name}"));
    claims.into_iter().map(|it| it.1).collect()
}

/// The function is the identity, and is called often enough.
#[cfg(not(antt_plain_way))]
fn is_identity(defined: &str, f: &str) {
    let calls = ["t", "f", "(spin (s z) t)", "(spin (s (s z)) t)"].map(|x| format!("{f} {x}"));
    let pairs = Vec::from_iter(calls.iter().map(|it| &it[..]).zip(["t", "f", "t", "t"]));
    let text = format!("{defined}\n\n{}", claim("claim", &pairs));
    assert_eq!(answers(&text, 1 << 28), [YES]);
}

fn holds(defined: &str, a: &str, b: &str) {
    let text = format!("{defined}\n\n{}", claim("claim", &[(a, b)]));
    assert_eq!(answers(text.trim_start(), 1 << 28), [YES]);
}

#[test]
fn each_long_run_has_its_two_answers() {
    each_unit_of(include_str!("long_runs.core.antt"));
}

#[test]
fn the_operations_answer_at_literals_alone() {
    each_unit_of(include_str!("natives.core.antt"));
}

#[test]
fn a_logarithm_is_not_charged_the_width_of_its_argument() {
    let below = include_str!("natives.core.antt").split("\n\n-- ").next();
    let text = format!(
        "{}\n\nf : N → N → N\n\
         f = λ x n. elim N {{0}} (λ _. N) zero (λ i r. plus r (log2 (elim N {{0}} (λ _. N) x (λ _ _. x) i))) n\n\n\
         yes : Path N (f (pow (\\nat 2) (\\nat 1000000)) (\\nat 1000)) (\\nat 1000000000)\n\
         yes = ⟨_⟩ \\nat 1000000000",
        below.expect("the items below")
    );
    let ask = move || common::answers(&text, 1 << 17, 1 << 30);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!(all.last().expect("an item").1, YES);
}

fn each_unit_of(file: &'static str) {
    let ask = move || {
        let mut units = file.split("\n\n-- ");
        let below = units.next().expect("the items below");
        for unit in units {
            let all = common::answers(&format!("{below}\n\n-- {unit}"), 1 << 25, 1 << 30);
            let wanted = |name: &str| if name == "no" { NO } else { YES };
            let head = unit.lines().next();
            (all.iter())
                .for_each(|(name, answer)| assert_eq!(*answer, wanted(name), "{name}: {head:?}"));
        }
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    thread.expect("a thread").join().expect("answers");
}

#[test]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
fn the_length_of_each_tail_of_a_long_list_is_found_once() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    // (so many cells, successors for each, and successors above each length)
    for (cells, each, above) in [(300_000, 1, 0), (100_000, 2, 1), (100_000, 4, 3)] {
        let claim = |name: &str, sum: usize| {
            let half = cells / 2;
            format!(
                "{name} : Path N (all (two (\\nat {half}))) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
            )
        };
        let sum = each * cells * (cells - 1) / 2 + above * cells;
        let text = format!(
            "{}\n\n-- Tails.\n\ntwo : N → L\ntwo = λ n. elim N {{0}} (λ _. L) nil (λ _ r. cons (cons r)) n\n\n\
             len : L → N\nlen = λ l. elim L {{0}} (λ _. N) zero (λ _ r. {}) l\n\n\
             all : L → N\nall = λ l. elim L {{0}} (λ _. N) zero (λ t r. plus {} r) l\n\n{}{}",
            below.expect("the items below"),
            sucs(each, "r"),
            sucs(above, "(len t)"),
            claim("yes", sum),
            claim("no", sum + 1),
        );
        each_unit_of(text.trim_end().to_string().leak());
    }
}

/// Recursions that call themselves twice at an argument made of a link of a long run.
#[test]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
fn a_link_of_a_long_run_takes_nothing_from_dear_calls() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    let yes =
        |f: &str, sum: u64| format!("yes : Path N ({f}) (\\nat {sum})\nyes = ⟨_⟩ \\nat {sum}");
    let (seven, next) = (sucs(7, "a"), "r (suc (g (pr a zero)))");
    let eight = format!(
        "let p : N = {} in let p : N = {} in",
        sucs(4, "a"),
        sucs(4, "p")
    );
    let (old, again) = (sucs(7, "first"), "r (suc (g q)) old");
    let text = format!(
        "{}\n\ndata P : Type 0 where\n  pr : N → N → P\n\ndata Q : Type 0 where\n  bq : P → Q\n\n\
         none : N → N\nnone = λ a. elim N {{0}} (λ _. N) zero (λ _ _. zero) a\n\n\
         up : N → N → N\nup = λ a n. elim N {{0}} (λ _. N) (none a) (λ _ r. suc r) n\n\n\
         g : P → N\ng = λ p. elim P {{0}} (λ _. N) (λ a _. up a (\\nat 1100)) p\n\n\
         h : N → N → N → N\nh = λ a i n. elim N {{0}} (λ _. N) (none a) (λ _ r. plus r zero) n\n\n\
         dear : N → N → N\ndear = λ a n. elim N {{0}} (λ _. N) zero (λ i r. plus (h a i (\\nat 12)) r) n\n\n\
         -- It is still kept with its parts.\n\n\
         f : N → N → N\nf = λ k. elim N {{0}} (λ _. N → N) (λ a. plus (plus {seven} zero) (dear a (\\nat 60000))) \
         (λ _ r a. plus (plus {seven} zero) (plus ({next}) ({next}))) k\n\n{}\n\n\
         -- It does not hide one that was made in its place.\n\n\
         held : N → Q → N\nheld = λ n w. elim N {{0}} (λ _. Q → N) (λ _. zero) (λ _ r w. plus (r w) zero) n w\n\n\
         walk : N → N → N\nwalk = λ n o. elim N {{0}} (λ _. N → N) (λ _. zero) (λ _ r o. elim N {{0}} (λ _. N) zero (λ a _. r a) o) n o\n\n\
         f : N → N → N → N\nf = λ k a o. elim N {{0}} (λ _. N → N → N) (λ a o. plus (plus o zero) ({eight} dear p (\\nat 300))) \
         (λ _ r a o. plus (plus o zero) (let q : P = pr a (\\nat 5) in let first : N = suc (g q) in let old : N = {old} in {eight} \
         plus (held (\\nat 3) (bq q)) (plus (walk (\\nat 8) old) (plus (dear p (\\nat 30000)) \
         (plus ({again}) (plus (dear (suc p) (\\nat 1000)) ({again}))))))) k a o\n\n{}",
        below.expect("the items below"),
        yes(
            "f (\\nat 40) (suc (g (pr zero zero)))",
            1108 * ((1 << 41) - 1)
        ),
        yes("f (\\nat 50) (\\nat 1) zero", 1108 * ((1 << 51) - 2)),
    );
    each_unit_of(text.leak());
}

#[test]
fn what_is_derived_is_typed_within_a_bound() {
    let face = |k: usize| {
        format!(
            "  q{} : (x : D) → (i : 𝕀) → D [i = 0 ↦ q{k} (q{k} x 0) 0]\n",
            k + 1
        )
    };
    let first =
        "data D : Type 0 where\n  n : (x : D) → D\n  q0 : (x : D) → (i : 𝕀) → D [i = 0 ↦ n x]\n";
    let tower = first.to_string() + &String::from_iter((0..40).map(face));
    let ask = move || common::answers(&tower, u64::MAX, 1 << 40);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!(all[0].1, YES);
}

#[test]
fn code_for_few_arguments_is_not_run_at_many() {
    let many = format!("last {} {}", num(16_385), "t ".repeat(16_385));
    let few = ["t t", "t f", "f t", "f f"].map(|args| format!("last (s z) {args}"));
    for pad in 0..4 {
        let mut pairs = Vec::from_iter(few.iter().map(|it| (&it[..], &it[it.len() - 1..])));
        let (ends_t, ends_f) = (format!("{many}t"), format!("{many}f"));
        pairs.push((&ends_t, &ends_f));
        let text = format!(
            "pad : {}B\npad = {}t\n\nlast : (n : N) → B → Fn n\nlast = λ n. elim N {{0}} (λ n. B → Fn n) (λ b. b) (λ _ h b c. h c) n\n\n{}",
            "B → ".repeat(pad),
            "λ _. ".repeat(pad),
            claim("claim", &pairs),
        );
        assert_eq!(answers(&text, 1 << 30), [NO]);
    }
}

/// At the end of the stack as well: the depths go past it.
#[test]
fn a_wide_frame_stays_in_its_room() {
    let wide = num(9_500);
    let mut text = format!(
        "same : (n : N) → B → Fn n\nsame = λ n b. elim N {{0}} Fn b (λ _ r _. r) n\n\ndeep : Fn {wide} → B → N → B\ndeep = λ g v n. elim N {{0}} (λ _. B) (g {}) (λ _ r. not (not r)) n\n\n",
        "v ".repeat(9_500)
    );
    let depths = (1..40).map(|k| k * k * 200);
    for (k, depth) in depths.enumerate() {
        let run = format!("deep (same {wide} t) f {}", num(depth));
        text += &claim(&format!("claim{k}"), &[(&run, ["t", "f"][k % 2])]);
    }
    let all = answers(&text, (1 << 25) - 2048);
    assert_eq!((&all[..2], all.last()), (&[YES, NO][..], Some(&LIMIT)));
    (all.iter().zip([YES, NO].iter().cycle())).for_each(|(a, b)| assert!(a == b || *a == LIMIT));
}

/// A face leaves a substitution that waits in the cell of `T 0`. Were it taken for the type, the function would be
/// its own domain, and the arguments would be compared at a type that has no field q.
#[test]
fn what_a_call_came_to_under_a_face_is_forced() {
    let lets =
        String::from_iter((1..=60).map(|k| format!("let y{k} : Type 0 = K i y{} in ", k - 1)));
    let uses = ["i", "i", "j i", "i"].into_iter().zip(0..).map(|(is, k)| {
        let n = (0..k).fold("z".to_string(), |n, _| format!("(s {n})"));
        format!("let k{k} : ({is} : 𝕀) → U {n} i → R = λ ({is} : 𝕀) x. x a in\n  ")
    });
    let text = format!(
        "K : (i : 𝕀) → Type 0 → Type 0\nK = λ (i : 𝕀) X. X

D : Type 0\nD = {{p : B; q : B}}

A : Type 0\nA = B → D

R : Type 0\nR = {{p : B}}

T : (i : 𝕀) → Type 0
T = λ (i : 𝕀). let y0 : Type 0 = A in {lets}elim N {{1}} (λ _. Type 0) (K i A → R) (λ _ r. r) {}

U : N → (i : 𝕀) → Type 0\nU = λ n (i : 𝕀). T i

a : A\na = λ _. record {{p = t; q = t}}

ap : (n : N) → (i : 𝕀) → U n i → A → R\nap = λ n (i : 𝕀) g x. g x

claim : (g : U {five} 0) → (r : D) → Path R (ap {five} 0 g (λ _. r)) (ap {five} 0 g (λ _. record {{p = r.p; q = f}}))
claim = λ g r. let w : Path B (spin {} t) t = ⟨_⟩ t in {}let h : (i : 𝕀) → (x : T i) → Path R (x a) (x a) → [i = 0] → Path R (x a) (x a) = λ (i : 𝕀) x e. λ [i = 0]. e in
  ⟨_⟩ ap {five} 0 g (λ _. r)",
        num(80),
        num(20_000),
        String::from_iter(uses),
        five = "(s (s (s (s (s z)))))",
    );
    assert_eq!(answers(&text, 1 << 28), [NO]);
}

/// The second text lies where the first lay, which was refused; only the first needs its argument.
#[test]
fn what_a_task_learned_of_a_text_ends_with_it() {
    let text = |name: &str, on: &str, step: &str, end: &str| {
        let base = format!("λ a. elim B {{0}} (λ _. B) f f {on}");
        let run = format!(
            "elim N {{0}} (λ _. B → B) ({base}) (λ _ h a. h ({step} a)) (s (s (s (s (s z))))) y"
        );
        format!(
            "{name} : (P : B → Type 0) → let y : B = t in P ({run}) → P {end}\n{name} = λ P p. p\n\n"
        )
    };
    let slow = "slow : B → B\nslow = λ a. bomb z\n\n";
    let both =
        slow.to_string() + &text("claim0", "a", "not", "t") + &text("claim1", "y", "slow", "f");
    assert_eq!(answers(&both, 1 << 28), [NO, YES]);
}

/// The same of what was found again among old objects: the second text makes its objects at the same places.
#[test]
fn what_a_task_found_again_ends_with_it() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let list = "data M : Type 0 where\n  mn : M\n  mc : N → M → M

sum : M → N\nsum = λ l. elim M {0} (λ _. N) (\\nat 0) (λ x _ r. plus x r) l\n\n";
    let text = |name: &str, by: u64, sum: u64| {
        let each = format!("let q : N = p in times q (\\nat {by})");
        let make =
            format!("λ k. elim N {{0}} (λ _. M) (mc k mn) (λ p r. mc ({each}) r) (\\nat 20000)");
        let both = "plus (sum (make (\\nat 0))) (sum (make (\\nat 1)))";
        format!(
            "{name} : let make : N → M = {make} in Path N ({both}) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
        )
    };
    let sum = |by: u64| by * 20_000 * 19_999 + 1;
