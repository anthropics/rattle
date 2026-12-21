






























































                      level of the tree";
               t : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) (Q : ◌≡◌ {A = ℕ → ℕ} (λ x. a) (λ x. a) → (ℕ → a ≡ a) → Type 0)\n    \
               t a l y Q u = rw (zero-add y) u\n";
               → Q (λ i. λ x. l y i) (λ z. λ j. l y j) → Q (λ i. λ x. k a l y i) (λ z. λ j. k a l y j)\n\
             a : ℕ → ℕ → ℕ\na z n = z + n\n\nb : ℕ → ℕ → ℕ\nb z n = z + n\n\n\
             at-u : (z n : ℕ) → op ⦃d = record {{ of = u z }}⦄ n ≡ a z n\nunfolding op u a\nat-u z n = λ i. z + n\n\n\
             at-v : (z n : ℕ) → op ⦃d = record {{ of = v z }}⦄ n ≡ b z n\nunfolding op v b\nat-v z n = λ i. z + n\n\n\
             instance abbrev c{k} : {{A : Type 0}} ⦃c : C{k} A⦄ → {below} A\nc{k} ⦃c⦄ = c.to\n\n"
             record Dict : Type 0 where\n  of : ℕ\n\nop : ⦃d : Dict⦄ → ℕ → ℕ\nop ⦃d⦄ n = d.of + n\n\n\
             t : {t}\nt {proof}\n",
             u : ℕ → ℕ\nu n = n\n\nu-id : ⦃k : Ok⦄ (x : ℕ) → u x ≡ x\nunfolding u\nu-id x = λ i. x\n\n\
             v : ℕ → ℕ\nv n = n\n\nu-v : ⦃k : Ok⦄ (x : ℕ) → u x ≡ v x\nunfolding u v\nu-v x = λ i. x\n\n\
            "abbrev {g}{k} : {ty}\n{g}{k} f x y = f ({below} f x y) ({below} f {second} y)\n\n"
            "record C{k} (A : Type 0) : Type 0 where\n  to : {below} A\n\n\
            "The places inside the dictionary are probably tried at first",
            "Z".into()
            "{}record Ok : Type 0 where\n  out : ℕ\n\ninstance ok : Ok\nok = record {{ out = zero }}\n\n\
            format!("C{}", k - 1)
            src,
            tree("g", 17, "x", "x")
         abbrev fan : ℕ → ℕ → Fan Q\n  \
         abbrev G : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) (L : ℕ → Type 0) {q} (c : L a) → Type 0\n\
         abbrev G : (a : ℕ) {q} (c : M L2 a) → Type 0\nG a L2 Q c = Q (λ w. c) c\n\n\
         add-nil : {A : Type 0} ⦃z : Z A⦄ (a : A) → z.add a z.nil ≡ a\nadd-nil ⦃z⦄ a = z.law a\n\n\
         data T : ℕ → Type 0 where\n\n",
         fan a b = record {{ app = {cases}; law = law a b; tied = g9 f (mk (u y) p) y }}\n\n  \
         G a l y L Q c = Q (λ i. λ x. k a l y i) (λ w. c) c\n\n\
         instance abbrev z-fun : {I : Type 0} {B : I → Type 0} ⦃z : (i : I) → Z (B i)⦄ → Z ((i : I) → B i)\n\
         instance abbrev z-nat : Z ℕ\nz-nat = record { add = plus; nil = zero; law = plus-zero }\n\n\
         mod _ {TIED} (Q : (ℕ → ℕ) → Type 0) (law : (a b : ℕ) → Q ({cases})) where\n  \
         plus : ℕ → ℕ → ℕ\nplus a b = a + b\n\n\
         plus-zero : (a : ℕ) → plus a zero ≡ a\nunfolding plus\nplus-zero a = λ i. a\n\n\
         t : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) (L : ℕ → Type 0) {q} (v : L a)\n    \
         t : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) {q} (v : M L2 a)\n    \
         t : (take : Fan Q → ℕ) (v : ℕ → ℕ) (ev : (x : ℕ) → v x ≡ x) (a b : ℕ) → take (fan (v a) (v b)) ≡ take (fan a b)\n  \
         t a l y L Q v u = rw (zero-add y) u\n"
         t a l y L2 Q v u = rw (zero-add y) u\n"
         t P f mk a b y e p q = simp e\n",
         t P f x y u = rw (zero-add y) u\n",
         t take v ev a b = {proof}\n",
         z-fun ⦃z⦄ = record { add = λ f g i. (z i).add (f i) (g i); nil = λ i. (z i).nil; law = λ f j i. (z i).law (f i) j }\n\n\
         → G a l y L Q (coe 0 1 (z. L (k a l y z)) v)\n\
         → G a L2 Q (coe 0 1 (z. M L2 (l (zero + y) z)) v)\n\
         → Q (λ i. λ x. l y i) (λ w. coe 0 1 (z. L (l y z)) v) (coe 0 1 (z. L (l y z)) v)\n    \
         → Q (λ w. coe 0 1 (z. M L2 (l y z)) v) (coe 0 1 (z. M L2 (l y z)) v)\n    \
        "abbrev k : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) → a ≡ a\nk a l y = λ i. l (zero + y) i\n\n\
        "abbrev M : (L2 : ℕ → (ℕ → ℕ) → Type 0) → ℕ → Type 0\nM L2 X = L2 X (λ u. X)\n\n\
        "h : {all} → ℕ → ℕ\nh x = x\n\nt : {all} (x : ℕ) → plus (h x) zero ≡ h x\nt x = simp add-nil\n"
        "record Z (A : Type 0) : Type 0 where\n  add : A → A → A\n  nil : A\n  law : (a : A) → add a nil ≡ a\n\n\
        "rw (zero-add y), a place in every leaf",
        "The call probably ends in the try",
        "The memo probably served what was rebuilt in another context",
        "The memo probably served what was rebuilt in another context",
        "The memo probably served, for a call under one binder of a dimension, what was rebuilt under another",
        "What the memo served for a call is probably not what the call is rebuilt to",
        "{PRELUDE}{}record Fan (Q : (ℕ → ℕ) → Type 0) : Type 0 where\n  app : ℕ → ℕ\n  law : Q app\n  tied : ℕ\n\n\
        "{what} took {steps} elaboration steps (bound {bound}; {when_set} when set). {ADVICE}"
        "{}t : (P : ℕ → Type 0) (f : ℕ → ℕ → ℕ) (mk : (n : ℕ) → P n → ℕ) (a b y : ℕ) (e : a ≡ b) (p q : P a) → {} ≡ {}\n\
        "{}{}t : (P : ℕ → Type 0) (f : ℕ → ℕ → ℕ) (x y : ℕ) → P (h10 f x y) → P (g10 f x y)\n\
        ("rw (zero-add y)", 75_000, 59_659),
        ("rw zero-add", 157_000, 125_270),
        ("simp zero-add", 101_000, 81_035),
        )
        );
        );
        );
        58_534,
        73_000,
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(d.status, admitted, "`t` is well typed. {or_else}. {d:?}");
        assert_under(proof, beside_the_tree("(suc x)", proof), bound, when_set);
        d.steps.elaboration
        format!("{text} steps 1000000\n"),
        let (g, tied) = (tree("g", k, "x", "x"), format!("g{k} f (mk (u y) p) y"));
        let admitted = antt_elab::session::Status::Admitted;
        let below = format!("{g}{}", k - 1);
        let below = if k == 0 {
        let checked = antt_elab::session::check_file(&format!("{PRELUDE}{src}"), stack);
        let checked = antt_elab::session::check_file(&src, stack);
        let checked = antt_elab::session::check_file_with(&format!("{PRELUDE}{text}\n"), options);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(2_000_000);
        let options = antt_elab::session::CheckOptions::under(limits);
        let src = format!(
        let src = format!("{g}t : {TIED} → u ({tied}) ≡ {tied}\nt P f u e mk y p = simp e\n");
        let t = (checked.decls.iter()).find(|d| d.name == "t");
        let t = (checked.decls.iter()).find(|d| d.name.ends_with('t'));
        side("a"),
        side("b")
        src += &format!(
        src += &format!(
        src,
        src,
        src,
        src.to_string(),
        steps <= bound,
        steps,
        steps_of_t(
        steps_of_t(src, "A try probably writes the whole line anew")
        t.expect("t").status
        t.expect("t").status
        tree("g", 10, "f x (zero + y)", "(suc x)"),
        tree("g", 17, "x", "x"),
        tree("g", 9, "x", "x")
        tree("h", 10, "f x y", "(suc x)"),
        } else {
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
    );
    );
    );
    // (so too where `at-u` takes the call first)
    // (so too with a little less room, as in a trial run)
    // (the call begins anew, and goes in)
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(ten * 2 < nine * 5, "twice the places: {ten} for {nine}");
    assert_eq!(over_a_fan("simp (e, ev)"), Status::Admitted);
    assert_eq!(over_a_fan("simp ev"), Status::Admitted);
    assert_eq!(over_a_fan(row), Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_under(
    assert_under("1,024 refused places", nine, 250_000, 198_357);
    assert_under("beside 2¹⁷ tied places", steps, 120_000, 102_189);
    assert_under("beside thirty instances", steps, 24_000, 20_367);
    assert_under("inside, beside 2¹⁰ tied places", steps, 800_000, 644_362);
    assert_under("simp zero-add", steps, 5_700, 4_602);
    assert_under("with a little less room", steps, 120_000, 102_189);
    for (proof, bound, when_set) in [
    for k in 0..9 {
    for k in 1..=levels {
    infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
    infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nm + zero = m\nm + suc n = suc (m + n)\n\n\
    let (nine, ten) = (at(9), at(10));
    let all = Vec::from_iter((0..30).map(one)).join(" ");
    let at = |k| {
    let beside = format!("{given} → {} ≡ {}", op(tied, "(u y)"), op(tied, "y"));
    let cases = "λ j. elim j as (λ _. ℕ) [ | zero ↦ a | suc _ ↦ b ]";
    let fan = "g10 f (mk (u y) p) y";
    let given = "(P : ℕ → Type 0) (f : ℕ → ℕ → ℕ) (mk : (n : ℕ) → P n → ℕ) (y : ℕ) (p : P (u y))";
    let inner = op("u z", "y");
    let inside = format!("{given} (z : ℕ) → {} ≡ {}", side("u z"), side("z"));
    let mut src = format!("abbrev {g}0 : {ty}\n{g}0 f x y = {leaf}\n\n");
    let mut src = String::from(
    let number = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let number = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let number = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let one = |k| format!("⦃d{k} : C8 (T {}zero{})⦄", "(suc ".repeat(k), ")".repeat(k));
    let op = |of: &str, x: &str| format!("op ⦃d = record {{ of = {of} }}⦄ {x}");
    let order = format!("{given} (z : ℕ) → f ({fan}) ({inner}) ≡ f ({fan}) (b z y)");
    let over = |t: &str, proof: &str| {
    let q = "(L2 : ℕ → (ℕ → ℕ) → Type 0) (Q : (ℕ → M L2 a) → M L2 a → Type 0)";
    let q = "(Q : ◌≡◌ {A = ℕ → ℕ} (λ x. a) (λ x. a) → (ℕ → L a) → L a → Type 0)";
    let row = "first_of (simp (e, ev), assumption)";
    let side = |x| format!("f (f (mk a p) (mk a q)) (g17 f {x} y)");
    let side = |z| format!("f ({}) ({})", op("g10 f (mk (u y) p) y", "y"), op(z, "y"));
    let src = "abbrev k : (a : ℕ) (l : ℕ → a ≡ a) (y : ℕ) → a ≡ a\nk a l y = λ i. l (zero + y) i\n\n\
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{}{t}\nt f x y = {proof}\n", tree("g", 40, "x", second));
    let status = antt_terms::with_large_stack(move |stack| {
    let steps = beside_the_tree("x", "simp zero-add");
    let steps = over(&beside, "P f mk y p = simp u-id steps 9500000");
    let steps = over(&beside, "P f mk y p = simp u-id");
    let steps = over(&inside, "P f mk y p z = simp u-id");
    let steps = steps_of_t(
    let steps = steps_of_t(src, "A bundle is probably looked up at each part of `h`");
    let t = "t : (f : ℕ → ℕ → ℕ) (x y : ℕ) → f (g40 f x y) (zero + y) ≡ f (g40 f x y) y";
    let text = r#"data Bool : Type 0 where
    let text = r#"record Mon (A : Type 0) : Type 0 where
    let text = r#"record Mon (A : Type 0) : Type 0 where
    let text = text.replace("400", &number(400)).replace("55", &number(55));
    let text = text.replace("600", &number(600)).replace("80", &number(80));
    let text = text.replace("70", &number(70)).replace("80", &number(80));
    let tied = "g17 f (mk (u y) p) y";
    let ty = "(ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ";
    over(&order, "P f mk y p z = simp (u-v, at-u, at-v)");
    println!("{what}: {steps} elaboration steps");
    src
    src += &format!(
    steps_of_t(
    steps_of_t(
    steps_of_t(
    steps_of_t(
    steps_of_t(src, "The call probably ends at its ceiling");
    steps_of_t(src, ADVICE)
    steps_of_t(text, "The kernel probably computes what the try has left");
    steps_of_t(text, "The try's terms are probably still counted");
    zero-add : (n : ℕ) → zero + n ≡ n\nzero-add zero = λ i. zero\nzero-add (suc n) = λ i. suc (zero-add n i)\n\n";
    }
    }
    }
    })
    })
    });
    };
    };
    ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
  false : Bool
  h : ℕ → A → A
  k : ℕ → A → A
  law : (x : A) → op x one ≡ x
  law : (x : A) → op x one ≡ x
  law : (x : A) → op x one ≡ x
  law : (x : ℕ) (z : A) → h (F ⦃d = record { v = add x zero }⦄ x) z ≡ k x z
  one : A
  one : A
  one : A
  op : A → A → A
  op : A → A → A
  op : A → A → A
  true : Bool
  u : ℕ
  v : ℕ
  v : ℕ
  v : ℕ
  → f (g f 80 x) (f (add y zero) (F ⦃d = record { v = add x zero; u = y }⦄ f b))
  ≡ f (g f 80 x) (f y (F ⦃d = record { v = x; u = y }⦄ f b))
"#;
"#;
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
//!
//! `40 − k` times `suc`. The other
//! `rw` and `simp` do not pay again for a call that they have met, written alike.
//! leaves, but that tree holds only 861 calls that are written differently, `gk f (suc … x) y` with at most
//! of a fixture, and the normal form of `g40 f x y` has 2⁴⁰ leaves.
//! tests hold the answers to be right. The texts are built here, not kept as fixtures: other tests normalize every definition
//! The first two tests guard the cost, on `g(k+1) f x y = f (gk f x y) (gk f (suc x) y)`, forty levels. The goal unfolds to a tree of 2⁴⁰
/// 4.9 million steps at eight levels, and the call's ceiling at nine.
/// `fan` opens to a record whose law ties the arguments to the cases of an eliminator, beside the tied leaves. The stage in the cases is
/// `h` with some of its instances is a function part, whose type binds the others.
/// `k a l y i` under `i, x` and `k a l y j` under `z, j` stand at one depth, and the two dimensions are the same to the kernel's
/// `simp` walks the goal under a dimension.
/// `u-id` wants an instance that no place shows. Past 100,000 steps it is not looked up inside an argument in `⦃ ⦄`, at first.
/// `{g}0 f x y = {leaf}` and `{g}(k+1) f x y = f ({g}k f x y) ({g}k f {second} y)`, up to `{g}{levels}`.
/// admitted only if each of the 1,024 leaves is rewritten.
/// An outer lemma would lead that try astray. Under a bound below the default it is not made.
/// at two depths, so that one node stands at one depth under `z, u` and under `w, z`.
/// evaluator, which counts the dimensions in scope alone. But they are read back as two indices, so what is rebuilt for the one call is not
/// Every leaf of the tree holds a place to rewrite, so a call that is written again is rebuilt again. `t` is
/// One value at 131,072 places, and at two that are tied: to tell them apart takes all that the call has.
/// stopped by the number of places, and the calls as they are written serve.
/// The elaboration steps of `t`, which must be admitted, in `src` after the prelude. `or_else`: what to say if it is not.
/// The kernel gives a coercion's line back as it stands where the fresh dimension is the bound one, so the coercion `c`, which `G` puts at
/// The kernel's evaluator makes one node of two calls with the same argument nodes, but not under a dimension, and a round of
/// the other, nor for the call under `i, x`.
/// The places at fault are found by tries, about two for each place. A try that wrote the whole line anew made that a square:
/// The rounds anew do not pay for the terms of the try.
/// The same of a stuck value: `l (zero + y) z` stands in the line and under `u` in it, and the line is met
/// The steps of `t f x y = {proof}` at `f (g40 f x y) (zero + y) ≡ f (g40 f x y) y`: the one place to rewrite stands beside the tree.
/// two depths, brings ONE node of the call `k a l y z` under `z` and under `w, z`. What is found for that node in one context is no answer in
/// What that try leaves must close soon, or the kernel would pay for it.
/// what the other is rebuilt to.
/// What ties `u y` at each leaf of `gk f (mk (u y) p) y`: no leaf can be rewritten by `e`, since `p` stays at its type.
abbrev F : ⦃d : D⦄ → (ℕ → ℕ → ℕ) → Bool → ℕ
abbrev g : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
abbrev g : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
abbrev g : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
abbrev hv : D → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
abbrev pr : ℕ → ℕ
add : ℕ → ℕ → ℕ
add : ℕ → ℕ → ℕ
add : ℕ → ℕ → ℕ
add m (suc n) = suc (add m n)
add m (suc n) = suc (add m n)
add m n = m
add m zero = m
add m zero = m
add0 : (x : ℕ) → add x zero ≡ x
add0 : (x : ℕ) → add x zero ≡ x
add0 : (x : ℕ) → add x zero ≡ x
add0 x = λ _. x
add0 x = λ _. x
add0 x = λ _. x
ast : {A : Type 0} ⦃c : Cls A⦄ (x : ℕ) (z : A) → c.h (F ⦃d = record { v = add x zero }⦄ x) z ≡ c.k x z
ast ⦃c⦄ x z = c.law x z
const ADVICE: &str = "The walk probably opens a call again that it has met, written alike, at another node, which doubles with each \
const PRELUDE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
const TIED: &str = "(P : ℕ → Type 0) (f : ℕ → ℕ → ℕ) (u : ℕ → ℕ) (e : (x : ℕ) → u x ≡ x) (mk : (n : ℕ) → P n → ℕ) (y : ℕ) (p : P (u y))";
F : ⦃d : D⦄ → ℕ → ℕ
F : ⦃d : D⦄ → ℕ → ℕ
F ⦃d⦄ f false = zero
F ⦃d⦄ f true = hv d f zero 600 zero
F ⦃d⦄ y = add d.v y
F ⦃d⦄ y = y
fn a_call_in_a_line_that_is_met_in_two_contexts_is_rebuilt_in_each() {
fn a_dimension_is_known_by_its_place_in_the_context() {
fn a_long_call_looks_nothing_up_inside_a_dictionary_at_first() {
fn a_stuck_value_in_a_line_that_is_met_in_two_contexts_is_rebuilt_in_each() {
fn a_try_that_leaves_much_to_compute_does_not_stand() {
fn an_idle_entry_does_not_keep_the_calls_from_being_read_as_written() {
fn assert_under(what: &str, steps: u64, bound: u64, when_set: u64) {
fn at_the_ceiling_the_calls_are_read_as_written() {
fn beside_the_tree(second: &str, proof: &str) -> u64 {
fn calls_that_differ_in_an_argument_are_opened_once_for_each_way_they_are_written() {
fn nothing_is_looked_up_for_a_call_that_is_short_of_its_instances() {
fn one_call_written_twice_is_opened_once_under_a_dimension_too() {
fn over_a_fan(proof: &str) -> Status {
fn places_that_are_refused_take_steps_by_their_number() {
fn steps_of_t(src: String, or_else: &'static str) -> u64 {
fn the_rounds_anew_cost_what_they_cost_without_a_try() {
fn tree(g: &str, levels: usize, leaf: &str, second: &str) -> String {
fn under_a_lower_bound_nothing_is_left_out() {
fn what_was_rebuilt_for_a_call_serves_the_call_written_again() {
g f (suc n) x = f (g f n x) (g f n (suc x))
g f (suc n) x = f (g f n x) (g f n (suc x))
g f (suc n) x = f (g f n x) (g f n (suc x))
g f zero x = x
g f zero x = x
g f zero x = x
hN : ℕ → ℕ → ℕ
hN a b = add a b
hv d f c (suc n) x = f (hv d f (pr c) n x) (hv d f (pr c) n (suc x))
hv d f c zero x = f x (elim c [ zero ↦ d.u | suc _ ↦ d.v ])
instance abbrev nat_cls : Cls ℕ
instance abbrev nat_mon : Mon ℕ
instance abbrev nat_mon : Mon ℕ
instance abbrev nat_mon : Mon ℕ
kl : (x y : ℕ) → kN x y ≡ pick (lN x y) (g hN 400 x)
kl x y = λ _. kN x y
kN : ℕ → ℕ → ℕ
kN x z = hN (F ⦃d = record { v = add x zero }⦄ x) z
lawN : (x z : ℕ) → hN (F ⦃d = record { v = add x zero }⦄ x) z ≡ kN x z
lawN x z = λ _. hN (F ⦃d = record { v = add x zero }⦄ x) z
lN : ℕ → ℕ → ℕ
lN x y = kN x y
mul_one : {A : Type 0} ⦃m : Mon A⦄ (x : A) → m.op x m.one ≡ x
mul_one : {A : Type 0} ⦃m : Mon A⦄ (x : A) → m.op x m.one ≡ x
mul_one : {A : Type 0} ⦃m : Mon A⦄ (x : A) → m.op x m.one ≡ x
mul_one ⦃m⦄ x = m.law x
mul_one ⦃m⦄ x = m.law x
mul_one ⦃m⦄ x = m.law x
nat_cls = record { h = hN; k = kN; law = lawN }
nat_mon = record { op = add; one = zero; law = add0 }
nat_mon = record { op = add; one = zero; law = add0 }
nat_mon = record { op = add; one = zero; law = add0 }
pick : ℕ → ℕ → ℕ
pick a b = a
pr (suc k) = k
pr zero = zero
record Cls (A : Type 0) : Type 0 where
record D : Type 0 where
record D : Type 0 where
record D : Type 0 where
record Mon (A : Type 0) : Type 0 where
step : (k n : ℕ) → v (suc k) n ≡ v k n
step k n = λ _. n
t : (f : ℕ → ℕ → ℕ) (x y : ℕ) (b : Bool)
t : (f : ℕ → ℕ → ℕ) (x y : ℕ) → f (g f 55 x) (hN (F ⦃d = record { v = add x zero }⦄ x) y) ≡ f (g f 55 x) (hN (F ⦃d = record { v = x }⦄ x) y)
t : (f : ℕ → ℕ → ℕ) (x y : ℕ) → f (g f 80 (v 70 x)) (F ⦃d = record { v = add x zero }⦄ y) ≡ f (g f 80 (v zero x)) (F ⦃d = record { v = x }⦄ y)
t f x y = simp (mul_one, ast, kl)"#;
t f x y = simp (mul_one, step)
t f x y b = simp mul_one
u : ℕ → ℕ
u n = n
unfolding add
unfolding add
unfolding add
unfolding kN
unfolding pick lN
unfolding v
use antt_elab::session::Status;
v : ℕ → ℕ → ℕ
v k n = n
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
