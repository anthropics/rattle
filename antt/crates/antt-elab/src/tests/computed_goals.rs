// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal is shown as it is stated and then COMPUTED: a call is opened where something fires, or where that makes a long call much shorter (see
//! `values/simplified.rs`).

use crate::session::{
    Cache, CheckOptions, Checked, DeclReport, Fault, FaultAt, MemoryModules, check_with,
    check_with_fault,
};

/// A small verification condition: a function by cases on the command, in continuation style, that computes a type.
const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev not : Bool → Bool
not true = false
not false = true

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

abbrev len : {A : Type 0} → L A → ℕ
len nil = zero
len (cons x xs) = suc (len xs)

abbrev T : Bool → Type 0
T true = Unit {0}
T false = ⊥

abbrev ltb : ℕ → ℕ → Bool
ltb n zero = false
ltb zero (suc m) = true
ltb (suc n) (suc m) = ltb n m

infix 4 ◌<◌
abbrev ◌<◌ : ℕ → ℕ → Type 0
a < b = T (ltb a b)

abbrev when : Bool → Type 0 → Type 0
when true X = X
when false X = ⊥

data Cmd : Type 0 where
  skip : Cmd
  seq : Cmd → Cmd → Cmd
  load : ℕ → Cmd
  test : ℕ → Cmd → Cmd → Cmd
  guard : ℕ → Cmd

abbrev branch : Bool → Type 0 → Type 0 → Type 0
branch b X Y = (T b → X) × (T (not b) → Y)

abbrev wp : Cmd → L ℕ → (L ℕ → Type 0) → Type 0
wp skip s Q = Q s
wp (seq a b) s Q = wp a s (λ s'. wp b s' Q)
wp (load i) s Q = (i < len s) × Q (cons i s)
wp (test i a b) s Q = branch (ltb i (len s)) (wp a s Q) (wp b s Q)
wp (guard i) s Q = when (ltb i (suc (suc zero))) (Q s)

abbrev Computes : Cmd → Type 0
Computes c = (s : L ℕ) → wp c s (λ s'. len s' ≡ len s)

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

fn goal(c: &Checked, name: &str) -> String {
    crate::report::goal_type_text(&decl(c, name).goals[0])
}

/// The condition of a piece of code is computed: each call of `wp` fires on the code, `Computes` and `branch`, which only stand for a Π and a Σ,
/// are opened where a proof's next step hangs on them, and what is stuck on a variable keeps its name (`len s`, `0 < len s`).
#[test]
fn a_goal_is_computed_where_something_fires() {
    let c = check(
        "a : Computes (seq (load zero) (test (suc zero) skip (load zero)))
a = ?

b : Computes (seq (guard zero) (load zero))
b = ?
",
    );
    // (over one line's room: laid out by shape)
    assert_eq!(
        goal(&c, "a"),
        "(s : L ℕ) →
        0 < len s
      × ( ( T (ltb 0 (len s)) →
              suc (len s) ≡ len s )
      × ( T (not (ltb 0 (len s))) →
              Unit {0}
            × suc (suc (len s)) ≡ len s ))
    (computed from: Computes (seq (load 0) (test 1 skip (load 0))))"
    );
    assert_eq!(
        goal(&c, "b"),
        "Computes (seq (guard 0) (load 0))  (computed: (s : L ℕ) → 0 < len s × suc (len s) ≡ len s)"
    );
    // (the normal form is still in the report)
    let shown = decl(&c, "b").goals[0].goal.as_ref().expect("a type");
    assert_eq!(
        shown.normal.as_deref(),
        Some("(s : L ℕ) → T (ltb 0 (len s)) × Path ℕ (suc (len s)) (len s)")
    );
}

/// The line of a `tcoe` stops at the family's parameters, also before an implicit or an instance index, and the printed goal reads back. The first parameter is a block's, which is not written.
#[test]
fn a_tcoe_before_an_index_that_is_not_written_pastes_back() {
    for indices in ["{X : Type 0} → L X", "⦃u : Unit {0}⦄ → L ⊥"] {
        let text = |body: &str| {
            format!(
                "mod _ (B : Type 0) where\n  data E (A : Type 0) : {indices} → Type 1 where\n\n  t : (xs : L ⊥) (p : E ℕ xs) (P : E ℕ xs → Type 0) → P (coe 0 1 (k. E ℕ xs) p)\n  t xs p P = {body}\n"
            )
        };
        let shown = goal(&check(&text("?")), "t");
        assert!(shown.contains("tcoe 0 1 (k. E ℕ) p"), "{shown}");
        let (stated, _) = shown.split_once("  (").unwrap_or((&shown, ""));
        let pasted = check(&text(&format!("let it : {stated} = ? in it")));
        assert!(decl(&pasted, "t").errors.is_empty(), "{stated}");
    }
}

/// A system under two faces is written under the first, or it would be read against that.
#[test]
fn a_system_under_two_faces_pastes_back() {
    let stated = "G ([ i = 0 ↦ [ j = 0 ↦ a | j = 1 ↦ b ] ])";
    for rest in ["[ j = 0 ∨ j = 1 ] → ℕ", "(([ j = 0 ∨ j = 1 ] → ℕ) [ ])"] {
        let text = format!(
            "t : (i j : 𝕀) (a b : ℕ) (G : ([ i = 0 ] → {rest}) → Type 0) → {stated}\nt i j a b G = ?\n"
        );
        assert_eq!(goal(&check(&text), "t"), stated);
    }
}

/// The line of a `tcoe` keeps its data type's name where a `let` has the line, or its head, for its definition.
#[test]
fn a_tcoe_is_not_shown_along_a_let() {
    for definition in ["ℕ → Type 0 = E a b", "ℕ → ℕ → Type 0 = E a"] {
        let text = |body: &str| {
            format!(
                "data E (a b : ℕ) : ℕ → Type 0 where\n\nt : (a b : ℕ) (p : E a b 0) (P : E a b 0 → Type 0) → P (coe 0 1 (k. E a b 0) p)\nt a b p P = let F : {definition} in {body}\n"
            )
        };
        let shown = goal(&check(&text("?")), "t");
        assert!(shown.contains("tcoe 0 1 (k. E a b) p"), "{shown}");
        let (stated, _) = shown.split_once("  (").unwrap_or((&shown, ""));
        let pasted = check(&text(&format!("let it : {stated} = ? in it")));
        assert!(decl(&pasted, "t").errors.is_empty(), "{stated}");
    }
}

/// A call that comes to a long list stays the call, also as the tail of a list. A short one is computed, and so is what a long one is used for.
#[test]
fn a_call_that_comes_to_a_long_list_stays_the_call() {
    let c = check(
        "abbrev rep : ℕ → ℕ → L ℕ
rep zero x = nil
rep (suc n) x = cons x (rep n x)

abbrev more : L ℕ → L ℕ
more nil = nil
more (cons x xs) = cons x (cons x xs)

a : (f : L ℕ → L ℕ → ℕ) → f (rep 64 0) (rep 2 0) ≡ len (rep 64 0)
a f = ?

b : (f : L ℕ → ℕ) (xs : L ℕ) → f (cons 1 (rep 70 0)) ≡ f (more (cons 1 xs))
b f xs = ?

abbrev pair : ℕ → L (L ℕ)
pair zero = nil
pair (suc n) = cons (go 64) nil
  where
    go : ℕ → L ℕ
    go zero = nil
    go (suc k) = cons n (go k)

c : (f : L (L ℕ) → ℕ) → f (pair 1) ≡ 0
c f = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    // (no text here can name `go`)
    let written_out = computed("c").expect("computed");
    assert!(
        written_out.starts_with("f (cons (cons 0 (cons 0 ") && !written_out.contains("go"),
        "{written_out}"
    );
    assert_eq!(
        computed("a").as_deref(),
        Some("f (rep 64 0) (cons 0 (cons 0 nil)) ≡ 64")
    );
    assert_eq!(
        computed("b").as_deref(),
        Some("f (cons 1 (rep 70 0)) ≡ f (cons 1 (cons 1 xs))")
    );
}

/// Of the calls on the way to a long list, a long one gives way to a much shorter one, and one that the place cannot write to the next.
#[test]
fn a_long_call_that_comes_to_a_long_list_gives_way_to_the_call_that_makes_it() {
    let c = check(
        "abbrev rep : ℕ → ℕ → L ℕ
rep zero x = nil
rep (suc n) x = cons x (rep n x)

abbrev get : ℕ → L (L ℕ) → L ℕ
get n nil = nil
get zero (cons x xs) = x
get (suc n) (cons x xs) = get n xs

abbrev onto : ℕ → L ℕ → L ℕ
onto zero xs = xs
onto (suc n) xs = onto n (cons n xs)

abbrev zeros : ℕ → L ℕ
zeros n = rep n 0

abbrev table : L ℕ
table = rep 64 1

abbrev model : ℕ → ℕ → ℕ → ℕ → record { now : L ℕ; then : ℕ }
model a b c d = record { now = table; then = a }

abbrev pair : ℕ → L (L ℕ)
pair zero = nil
pair (suc n) = cons (go n) nil
  where
    go : ℕ → L ℕ
    go k = rep 64 k

row : (f : L ℕ → ℕ) (a b : L ℕ) → f (get 2 (cons a (cons b (cons (rep 64 0) nil)))) ≡ 0
row f a b = ?

grown : (f : L ℕ → ℕ) (a : L ℕ) → f (get 1 (cons a (cons (onto 64 nil) nil))) ≡ 0
grown f a = ?

field : (f : L ℕ → ℕ) (a b : ℕ) → f (model a b a b).now ≡ 0
field f a b = ?

hidden : (f : L (L ℕ) → ℕ) → f (pair 8) ≡ 0
hidden f = ?

short : (f : L ℕ → ℕ) → f (zeros 64) ≡ len (zeros 64)
short f = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    for (name, shown) in [
        ("row", "f (rep 64 0) ≡ 0"),
        // (not a later call of `onto`, which holds the list so far)
        ("grown", "f (onto 64 nil) ≡ 0"),
        ("field", "f table ≡ 0"),
        ("hidden", "f (cons (rep 64 7) nil) ≡ 0"),
        ("short", "f (zeros 64) ≡ 64"),
    ] {
        assert_eq!(computed(name).as_deref(), Some(shown), "{name}");
    }
}

/// A name that a match defines as `inr x` is written for that value where it is handed on, and not for the same value at another type.
#[test]
fn a_name_that_a_match_defines_is_not_written_at_another_type() {
    let c = check(
        "data Either (A B : Type 0) : Type 0 where
  inl : A → Either A B
  inr : B → Either A B

abbrev other : (A B C : Type 0) → B → Either A C → Either B C
other A B C b (inl a) = inl b
other A B C b (inr c) = inr c

abbrev kept : (A C : Type 0) → Bool → Either A C → Either A C
kept A C true e = e
kept A C false e = e

elsewhere : (A B C : Type 0) (b : B) (K : Either B C → Type 0) (e : Either A C) → K (other A B C b e)
elsewhere A B C b K (inl a) = ?
elsewhere A B C b K e = ?

here : (A C : Type 0) (K : Either A C → Type 0) (e : Either A C) → K (kept A C true e)
here A C K (inl a) = ?
here A C K e = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[1].computed.clone();
    assert_eq!(computed("elsewhere").as_deref(), Some("K (inr x)"));
    assert_eq!(computed("here").as_deref(), Some("K e"));
}

/// A case of `dear` has a normal form beyond the display's steps. A stuck call of it is shown without that case.
#[test]
fn a_refusal_shows_its_sides_computed_though_a_stuck_calls_case_is_dear() {
    let big = format!("{}(suc zero){}", "(dbl ".repeat(17), ")".repeat(17));
    let c = check(&format!(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
         abbrev dear : ℕ → ℕ\ndear zero = {big}\ndear (suc n) = suc (dear n)\n\
         t : (n : ℕ) → dear (suc n) ≡ dear n\nt n = λ i. dear n\n\
         g : (n : ℕ) → dear (suc n) ≡ dear n\ng n = ?\n\
         hid : ℕ\nhid = zero\nabbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\
         abbrev behind : ℕ → ℕ\nbehind zero = add hid {big}\nbehind (suc n) = suc (behind n)\n\
         data Tag : L ℕ → Type 0 where\n  tag : (l : L ℕ) → Tag l\n\
         u : (n : ℕ) → Tag (cons (behind n) nil) → Tag (cons (dear n) nil)\nu n x = x\n"
    ));
    let shown = goal(&c, "g");
    assert!(!shown.contains("not shown"), "{shown}");
    // (what an `unfolding` line could open is still looked for as where there is no normal form)
    let told = format!("{:?}", decl(&c, "u").notes);
    assert!(told.contains("unfolding hid"), "{told}");
    let said = decl(&c, "t").errors[0].words().into_owned();
    assert!(
        said.contains("`suc (dear n)`") && !said.contains("200000 steps"),
        "{said}"
    );
}

/// Where a call comes to a variable's projections, an argument that it never looks at is not computed, however dear it is: the goal is shown to its end.
#[test]
fn an_argument_that_the_call_never_looks_at_is_not_computed() {
    let rounds = format!("{}(suc zero){}", "(dbl ".repeat(22), ")".repeat(22));
    let c = check(&format!(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
         abbrev spin : ℕ → ℕ → ℕ\nspin zero m = m\nspin (suc n) m = spin n m\n\
         abbrev hd : L (ℕ × ℕ) → ℕ × ℕ\nhd nil = (zero, zero)\nhd (cons p ps) = p\n\
         abbrev get : L (ℕ × ℕ) × ℕ → ℕ\nget rows = (hd rows.0).0\n\
         g : (p : ℕ × ℕ) → get (cons p nil, spin {rounds} zero) ≡ len (cons zero nil)\ng p = ?\n"
    ));
    assert_eq!(decl(&c, "g").goals[0].computed.as_deref(), Some("p.0 ≡ 1"));
}

/// A goal lists the projections from variables in scope that its type shows: of the computed form, or else of the normal form.
#[test]
fn a_goal_lists_the_projections_that_it_shows() {
    let c = check(
        "record In : Type 0 where
  a : ℕ
  l : L ℕ

record Out : Type 0 where
  inner : In
  n : ℕ

abbrev first : Bool → Out → ℕ
first true c = c.inner.a
first false c = c.n

abbrev Short : In → Type 0
Short i = len i.l ≡ i.a

data At : In → Type 0 where
  at : (i : In) → At i

computed : (c d : Out) → first true c ≡ first false d
computed c d = ?

unfolded : (c : Out) → Short c.inner
unfolded c = ?

stated : (c : Out) → At c.inner × (c.inner.a ≡ c.inner.a)
stated c = ?

bound : (c : Out) → L ((d : Out) → d.n ≡ c.n)
bound c = ?

none : (c : Out) → ℕ
none c = ?

label : (c : Out) → record {c : Out; y : At c.inner} × (c.n ≡ zero)
label c = ?

abbrev W : Out → Type 0
W o = record {c : Out; y : o.n ≡ zero; w : At c.inner}

hidden : (c : Out) → W c
hidden c = ?

waits : (c : Out) → ℕ
waits c = let x : c.n ≡ ? = ? in zero
",
    );
    let listed = |name, hole: usize| {
        let all = decl(&c, name).goals[hole].projections.as_ref()?;
        let each = all
            .iter()
            .map(|p| format!("{}.{}", p.variable, p.labels.join(".")));
        Some(each.collect::<Vec<_>>().join(" "))
    };
    for (name, shown) in [
        ("computed", "c.inner.a d.n"),
        ("unfolded", "c.inner.l c.inner.a"),
        ("stated", "c.inner c.inner.a"),
        ("bound", "c.n"),
        ("none", ""),
        ("label", "c.n"),
        ("hidden", "c.n"),
    ] {
        assert_eq!(listed(name, 0).as_deref(), Some(shown), "{name}");
    }
    assert_eq!(listed("waits", 1), None);
}

/// A call that is stuck stays a call, and its arguments are computed by the same rule. A call that has fired on one argument and waits on
/// another counts as stuck: `ltb i 2`, not the eliminator that is left of it.
#[test]
fn a_stuck_call_stays_and_its_arguments_are_computed() {
    let c = check(
        "c : (s : L ℕ) (i : ℕ) → wp (seq (guard i) (load zero)) s (λ s'. len s' ≡ len s)
c s i = ?

f : (s : L ℕ) → len (cons zero s) ≡ len s
f s = ?

h : (s : L ℕ) → ltb (suc zero) (suc (len s)) ≡ true
h s = ?
",
    );
    let waits = "(`len s` computes no further: `len` matches on `s`)";
    assert_eq!(
        goal(&c, "c"),
        format!(
            "wp (seq (guard i) (load 0)) s (λ s'. len s' ≡ len s)  (computed: when (ltb i 2) (0 < len s × suc (len s) ≡ len s))  {waits}"
        )
    );
    assert_eq!(
        goal(&c, "f"),
        format!("len (cons 0 s) ≡ len s  (computed: suc (len s) ≡ len s)  {waits}")
    );
    // (a clause of `ltb` has fired, and the recursive call that it left is shown as that call)
    assert_eq!(
        goal(&c, "h"),
        format!("ltb 1 (suc (len s)) ≡ true  (computed: ltb 0 (len s) ≡ true)  {waits}")
    );
}

/// Where nothing fires the computed form reads as the type does, and is not said: the goal shows its normal form, as it did.
#[test]
fn where_nothing_fires_the_normal_form_is_shown() {
    let c = check(
        "d : (s : L ℕ) → zero < len s
d s = ?

e : (s : L ℕ) → zero < len (cons zero s)
e s = ?
",
    );
    assert_eq!(
        goal(&c, "d"),
        "0 < len s  (unfolded: T (ltb 0 (len s)))  (`len s` computes no further: `len` matches on `s`)"
    );
    assert_eq!(decl(&c, "d").goals[0].computed, None);
    assert_eq!(goal(&c, "e"), "0 < len (cons 0 s)  (computed: Unit {0})");
}

/// Where the type alone tells how a proof begins, a definition that stands for a record type is opened, as one that stands for a Π or a Σ is: the unit
/// type is an empty record, and `tt` is all that can be written there. In an argument it stays.
#[test]
fn a_definition_that_stands_for_a_record_type_is_opened_where_a_proof_begins() {
    let c = check(
        "record Both : Type 0 where
  one : ℕ
  two : ℕ

abbrev Nothing : ℕ → Type 0
Nothing n = Unit {0}

abbrev Pair : ℕ → Type 0
Pair n = Both

u : (n : ℕ) → Nothing n × Pair n × T (ltb n zero) × when (ltb n (suc zero)) (Nothing n)
u n = ?
",
    );
    assert_eq!(
        decl(&c, "u").goals[0].computed.as_deref(),
        Some("Unit {0} × Both × ⊥ × when (ltb n 1) (Nothing n)")
    );
}

/// `First` comes to its own argument `A`, which is what a proof has to give. It stays in an argument of a call that stays, behind another definition, and where the argument cannot be written.
#[test]
fn a_definition_that_hands_on_an_argument_gives_way_where_a_proof_begins() {
    let c = check(
        "abbrev itself : (G : Type 0) → G → G
itself G g = g

abbrev First : {A : Type 0} {B : A → Type 0} → ((a : A) × B a → (a : A) × B a) → Type 0
First {A = A} f = A

abbrev Also : (A : Type 0) → (A → Type 0) → Type 0
Also A B = (a : A) × B a

abbrev Small : ℕ → Type 0
Small n = zero < n

closed : ℕ → Type 0
closed n = ℕ

abbrev N : Type 0 → ℕ → Type 0
N X n = record
  { low : First (itself (Also (Small n) (λ low. ℕ)))
  ; shut : First (itself (Also (closed n) (λ low. ℕ)))
  ; any : First (itself (Also X (λ low. ℕ)))
  ; within : L (First (itself (Also X (λ low. ℕ))))
  }

u : (X : Type 0) (n : ℕ) → N X n
u X n = ?

abbrev Behind : ℕ → Type 0
Behind n = First (itself (Also (Small n) (λ low. ℕ)))

abbrev Dom : {A : Type 0} → (A → A) → Type 0
Dom {A = A} f = A

v : {A : Type 0} (f : A → A) (n : ℕ) → Behind n × Dom f × T true
v f n = ?
",
    );
    assert_eq!(
        decl(&c, "u").goals[0].computed.as_deref(),
        Some("record {low : Small n; shut : closed n; any : X; within : L X}")
    );
    assert_eq!(
        decl(&c, "v").goals[0].computed.as_deref(),
        Some("Behind n × Dom f × Unit {0}")
    );
}

/// In an argument of a call that stays: no clause fires under a λ whose body is code, and a bare name stays.
#[test]
fn under_a_lambda_in_an_argument_no_clause_fires_and_a_bare_name_stays() {
    let c = check(
        "abbrev prog : Cmd
prog = seq (load zero) skip

abbrev twice : Bool → (L ℕ → Type 0) → L ℕ → Type 0
twice true K s = K s
twice false K s = K (cons zero s)

abbrev runs : Bool → Cmd → Type 0
runs true c = Unit {0}
runs false c = ⊥

k : (b : Bool) (s : L ℕ) → twice b (λ s'. wp prog s' (λ s''. len s'' ≡ len s)) s
k b s = ?

n : (b : Bool) → runs b prog × runs true prog
n b = ?
",
    );
    assert_eq!(decl(&c, "k").goals[0].computed, None);
    assert_eq!(
        decl(&c, "n").goals[0].computed.as_deref(),
        Some("runs b prog × Unit {0}")
    );
}

/// A λ whose body is written as an equation or a product states something: clauses fire under it.
#[test]
fn under_a_lambda_that_states_something_clauses_fire() {
    let c = check(
        "abbrev made : Bool → (ℕ → Type 0) → Type 0
made true P = P zero
made false P = ⊥

e : (b : Bool) (s : L ℕ) → made b (λ n. len (cons n s) ≡ n)
e b s = ?

p : (b : Bool) (s : L ℕ) → made b (λ n. T (not true) × (n ≡ n))
p b s = ?

abbrev twice : Cmd → Cmd
twice c = seq c c

long : (b : Bool) (s : L ℕ) → made b (λ n. wp (twice (twice (twice (twice (load n))))) s (λ t. len t ≡ n) × (n ≡ n))
long b s = ?

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev even : ℕ → Bool
even zero = true
even (suc n) = not (even n)

abbrev dear : ℕ → ℕ
dear n = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl n)))))))

beside : (b : Bool) (s : L ℕ) → made b (λ n. T (even (dear (dear (suc zero)))) × (n ≡ n)) × (len (cons zero s) ≡ zero)
beside b s = ?
",
    );
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    assert_eq!(computed("e"), Some("made b (λ n. suc (len s) ≡ n)"));
    assert_eq!(computed("p"), Some("made b (λ n. ⊥ × n ≡ n)"));
    // (it would be many times as long)
    assert_eq!(computed("long"), None);
    // (the steps run out under the λ: the rest is shown as if it had not been tried)
    let beside = computed("beside").expect("computed");
    assert!(beside.ends_with("suc (len s) ≡ 0"), "{beside}");
}

/// A goal whose computed form takes more steps than a normal form may is still shown to its end.
#[test]
fn a_holes_computed_form_has_more_steps_than_a_normal_form() {
    let rounds = format!("{}(suc zero){}", "(dbl ".repeat(16), ")".repeat(16));
    let c = check(&format!(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
         abbrev spin : ℕ → ℕ → ℕ\nspin zero m = m\nspin (suc n) m = spin n m\n\
         g : (n : ℕ) → spin {rounds} n ≡ len (cons zero nil)\ng n = ?\n"
    ));
    let g = &decl(&c, "g").goals[0];
    assert!(g.normal_note.is_some(), "the normal form fits its steps");
    assert_eq!(g.computed.as_deref(), Some("n ≡ 1"));
}

/// What the display's steps do not reach is left out, and the rest is shown: the first things that a long condition asks come first.
#[test]
fn a_long_condition_is_shown_as_far_as_the_steps_reach() {
    let c = check(
        "abbrev many : ℕ → Cmd
many zero = skip
many (suc n) = seq (load zero) (many n)

abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus' m (times n m)
  where
    plus' : ℕ → ℕ → ℕ
    plus' zero k = k
    plus' (suc j) k = suc (plus' j k)

l : Computes (many (times (ten zero) (times (ten zero) (times (ten zero) (ten zero)))))
l = ?

abbrev even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

abbrev Row : ℕ → Type 0
Row zero = ⊥
Row (suc n) = T (even (times (suc n) (times (ten zero) (ten (ten zero))))) × Row n

r : Row (times (ten zero) (ten zero))
r = ?

abbrev ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes : Type 0
ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes = Row (times (ten zero) (ten zero))

r' : ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes
r' = ?
",
    );
    let g = &decl(&c, "l").goals[0];
    // (the normal form takes more steps than a display has, and until now nothing was shown of such a goal)
    let note = g.normal_note.as_deref().expect("no normal form");
    assert!(
        note.starts_with("computing it took more than 200000 steps"),
        "{note}"
    );
    let computed = g.computed.as_deref().expect("shown in part");
    // (what a cut text shows whole reads as usual)
    assert!(
        computed.starts_with("(s : L ℕ) → 0 < len s × (Unit {0} × "),
        "{computed}"
    );
    assert!(computed.len() > crate::report::WHOLE_IN_TEXT, "{computed}");
    // (It is laid out by shape, though the form is longer than what is printed of it. That there is no normal form is not said
    // under a computed form that is shown; the record keeps it.)
    let text = crate::report::goal_type_text(g);
    assert!(
        text.starts_with("(s : L ℕ) →\n        0 < len s\n      × ( Unit {0}\n"),
        "{text}"
    );
    assert!(
        text.contains("\n    (computed from: Computes (many (times (ten 0) ")
            && text.contains("does not paste back")
            && !text.contains("normal form not shown"),
        "{text}"
    );
    // (each component takes some thousands of steps: those that the steps reach are shown, and the rest is said not to be reached)
    let g = &decl(&c, "r").goals[0];
    let computed = g.computed.as_deref().expect("shown in part");
    assert!(
        computed.starts_with("Unit {0} × (Unit {0} × ("),
        "{computed}"
    );
    assert!(computed.contains(" × …[not reached])"), "{computed}");
    // (Such a form is short, and yet not whole: a display that leaves something out does not give way to it.)
    let g = &decl(&c, "r'").goals[0];
    let computed = g.computed.as_deref().expect("shown in part");
    assert!(computed.contains(antt_text::show::NOT_REACHED) && computed.len() < 1_000);
    let text = crate::report::goal_type_text(g);
    assert!(
        !g.by_shape.as_ref().expect("a display").whole
            && text.contains("\n    × ")
            && text.contains("does not paste back"),
        "{text}"
    );
}

const MORE: &str = "\
dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev ite : Bool → ℕ → ℕ → ℕ
ite true a b = a
ite false a b = b

abbrev even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

";

/// A clause has fired: of a function that is abstract and unfolds here by the `unfolding` line; where what it leaves is a bare variable, or a variable
/// applied, on which nothing waits. A call that a fired clause leaves is shown under the function's own name, not under that of the definition
/// that holds its body.
#[test]
fn what_counts_as_a_clause_that_has_fired() {
    let c = check(&format!(
        "{MORE}sealed : (n : ℕ) (s : L ℕ) → len (cons zero s) ≡ dbl (suc n)
unfolding dbl
sealed n s = ?

bare : (x y : ℕ) (s : L ℕ) → len (cons zero s) ≡ ite true x y
bare x y s = ?

applied : (Q : L ℕ → Type 0) (s : L ℕ) → (zero < len (cons zero s)) × wp skip s Q
applied Q s = ?

abbrev uses : ℕ → Bool → ℕ
uses n true = dbl n
uses n false = n

left : (n : ℕ) (s : L ℕ) → len (cons zero s) ≡ uses n true
unfolding dbl
left n s = ?
"
    ));
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    assert_eq!(computed("sealed"), Some("suc (len s) ≡ suc (suc (dbl n))"));
    assert_eq!(computed("bare"), Some("suc (len s) ≡ x"));
    assert_eq!(computed("applied"), Some("Unit {0} × Q s"));
    assert_eq!(computed("left"), Some("suc (len s) ≡ dbl n"));
}

/// A case that takes a tuple apart is made a definition of its own, under a name that no text can write. A clause that fires through one has fired, and the
/// name is not shown.
#[test]
fn a_clause_fires_through_a_case_that_antt_made_a_definition() {
    let c = check(
        "abbrev pick : ℕ → ℕ × ℕ → ℕ
pick zero (a , b) = a
pick (suc n) (a , b) = b

pair : (x y : ℕ) → pick zero (x , y) ≡ y
pair x y = ?

variable : (p : ℕ × ℕ) → pick (suc zero) p ≡ zero
variable p = ?

stuck : (n : ℕ) (p : ℕ × ℕ) → pick n p ≡ zero
stuck n p = ?
",
    );
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    assert_eq!(computed("pair"), Some("x ≡ y"));
    assert_eq!(computed("variable"), Some("p.1 ≡ 0"));
    assert_eq!(computed("stuck"), None);
}

/// No clause has fired: where the outer of two nested patterns has matched and the inner waits; where a pattern has only taken a tuple apart; where a
/// coercion is stuck. The call stays, and if nothing else fires there is no computed form.
#[test]
fn what_counts_as_stuck() {
    let c = check(&format!(
        "{MORE}nested : (n : ℕ) → T (even (suc n))
nested n = ?

abbrev z : ℕ × ℕ → Bool
z (zero , m) = true
z (suc n , m) = false

tuple : (x y : ℕ) → T (z (x , y))
tuple x y = ?

abbrev carry : (A : 𝕀 → Type 0) → A 0 → A 1
carry A a = coe 0 1 (i. A i) a

coercion : (A : 𝕀 → Type 0) (a : A 0) (P : A 1 → Type 0) (s : L ℕ) → P (carry A a) × (zero < len (cons zero s))
coercion A a P s = ?
"
    ));
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    assert_eq!(computed("nested"), None);
    assert_eq!(computed("tuple"), None);
    assert_eq!(computed("coercion"), Some("P (carry A a) × Unit {0}"));
}

/// A projection that waits on a call. It has not fired where the call only stands for something stuck: the call stays as it was written. It has fired where
/// the call is a record.
#[test]
fn a_projection_of_a_call() {
    let c = check(
        "record Mag : Type 0 where
  mul : ℕ → ℕ → ℕ

hidden : Mag → Mag
hidden m = m

abbrev stands : Mag → Mag
stands m = hidden m

abbrev made : Mag → Mag
made m = record { mul = λ a b. suc (m.mul b a) }

p : (m : Mag) (a b : ℕ) (s : L ℕ) → (stands m).mul a b ≡ len (cons zero s)
p m a b s = ?

q : (m : Mag) (a b : ℕ) → (made m).mul a b ≡ zero
q m a b = ?
",
    );
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    assert_eq!(computed("p"), Some("(stands m).mul a b ≡ suc (len s)"));
    assert_eq!(computed("q"), Some("suc (m.mul b a) ≡ 0"));
}

/// What an opened name computes to is printed by that name again, and a definition over it stays unless a clause fires.
#[test]
fn a_computed_form_keeps_the_opened_names() {
    let c = check(
        "record P (s : L ℕ) (n : ℕ) : Type 0 where

record Ops : Type 1 where
  ◌∗◌ : L ℕ → L ℕ → L ℕ
  size : L ℕ → ℕ
  ◌⊨◌ : L ℕ → ℕ → Type 0
  Word : Type 0
  ◌≈◌ : ℕ → ℕ → Type 0
  infixr 35 ◌∗◌
  infix 20 ◌⊨◌ ◌≈◌

join : ℕ → L ℕ → L ℕ → L ℕ
join k s t = s

abbrev ops : ℕ → Ops
ops k = record { ◌∗◌ = join k; size = len; ◌⊨◌ = λ (s : L ℕ) n. P s n; Word = L ℕ; ◌≈◌ = ◌≡◌ }

mod _ (k : ℕ) where
  open ops k use ◌∗◌, size, ◌⊨◌, Word, ◌≈◌

  stays : (s t : L ℕ) → s ∗ t ⊨ size s → ℕ
  stays = ?

  an_operator : (n : ℕ) → n ≈ n
  an_operator n = ?

  begins : (s t : L ℕ) → s ∗ t ⊨ size s
  begins s t = ?

  in_a_field : (s : L ℕ) → record { it : s ⊨ size s }
  in_a_field s = ?

  with_a_binder : (s : L ℕ) → record { s as x : ℕ; so : s ⊨ x }
  with_a_binder s = ?

  abbrev twice : L ℕ → L ℕ
  twice s = s ∗ s

  abbrev one_more : L ℕ → ℕ
  one_more s = size (cons zero s)

  over_it : (s : L ℕ) → twice s ⊨ one_more s → ℕ
  over_it s = ?

  fires : (s : L ℕ) → s ∗ s ⊨ size (cons zero s) → ℕ
  fires s = ?

  at_another : (j : ℕ) (s : L ℕ) → (ops j).◌∗◌ s s ⊨ zero → ℕ
  at_another j s = ?

  a_whole_type : (Word → ℕ) → ℕ
  a_whole_type = ?

outside : (k : ℕ) (s : L ℕ) → P ((ops k).◌∗◌ s s) zero
outside k s = ?

over_it_outside : (k : ℕ) (s : L ℕ) → P (twice k s) zero
over_it_outside k s = ?

record One : Type 1 where
  on : L ℕ → L ℕ
  Ty : Type 0

abbrev pick : ℕ → ℕ → Type 0 → One
pick zero k A = record { on = cons k; Ty = A }
pick (suc n) k A = record { on = join k nil; Ty = A }

same : L ℕ → L ℕ
same s = s

nil' : L ℕ
nil' = nil

abbrev plain : Type 0 → One
plain A = record { on = same; Ty = A }

mod _ (k : ℕ) where
  open pick zero k ℕ use on
  open plain ℕ use Ty

  abbrev through : L ℕ → L ℕ
  through s = on s

  abbrev Named : Type 0
  Named = Ty

  by_cases : (s : L ℕ) → P (through s) zero
  by_cases s = ?

  a_parameter : Named
  a_parameter = ?

abbrev second : ℕ → ℕ → ℕ → ℕ → L ℕ → L ℕ
second a b c d s = cons d s

abbrev long : ℕ → ℕ → ℕ → ℕ → One
long a b c d = record { on = second a b c d; Ty = ℕ }

mod _ (a b c d : ℕ) where
  open long a b c d use on as o

  gives_way : (s : L ℕ) → P (cons a (o s)) zero → P (cons a (o s)) zero
  gives_way s h = ?

record Boxed : Type 0 where
  it : ℕ

abbrev boxed : ℕ → Boxed
boxed k = record { it = k }

abbrev joins : ℕ → One
joins k = record { on = join k nil'; Ty = ℕ }

mod _ (k : ℕ) where
  open joins (boxed k).it use on as early
  open joins k use on as late

  as_it_stands : (s : L ℕ) → P (join k nil' s) zero
  as_it_stands s = ?

open plain ℕ use on as upon

with_no_block : (s : L ℕ) → P (upon s) zero
with_no_block s = ?
",
    );
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let stated = |name| &decl(&c, name).goals[0].goal.as_ref().expect("a goal").glued;
    assert_eq!(computed("stays"), None);
    assert_eq!(computed("begins"), Some("P (s ∗ t) (size s)"));
    assert_eq!(computed("in_a_field"), Some("record {it : P s (size s)}"));
    assert_eq!(
        computed("with_a_binder"),
        Some("record {s as s' : ℕ; so : P s s'}")
    );
    assert_eq!(computed("by_cases"), Some("P (cons k s) 0"));
    assert_eq!(computed("a_parameter"), Some("ℕ"));
    assert_eq!(stated("as_it_stands"), "P (late s) 0");
    assert_eq!(computed("gives_way"), Some("P (cons a (cons d s)) 0"));
    let context = decl(&c, "gives_way").goals[0].context_text();
    assert!(
        context.contains("(computed: P (cons a (cons d s)) 0)"),
        "{context}"
    );
    assert_eq!(computed("an_operator"), Some("n ≡ n"));
    assert_eq!(computed("with_no_block"), None);
    assert_eq!(computed("over_it"), Some("twice s ⊨ suc (len s) → ℕ"));
    assert_eq!(computed("over_it_outside"), None);
    assert_eq!(computed("fires"), Some("s ∗ s ⊨ suc (len s) → ℕ"));
    assert_eq!(computed("at_another"), Some("join j s s ⊨ 0 → ℕ"));
    assert_eq!(computed("a_whole_type"), Some("(L ℕ → ℕ) → ℕ"));
    assert_eq!(computed("outside"), Some("P (join k s s) 0"));
}

/// A function whose recursion goes two below is compiled through `ℕ.Below`. The recursive call that a fired clause leaves is its eliminator applied to the
/// memo too, and is displayed as the call.
#[test]
fn a_recursion_that_goes_two_below_shows_its_call_once_a_clause_has_fired() {
    let c = check(&format!(
        "{MORE}two : (n : ℕ) → T (even (suc (suc n)))
two n = ?
"
    ));
    let computed = decl(&c, "two").goals[0]
        .computed
        .as_deref()
        .expect("a clause has fired");
    assert_eq!(computed, "T (even n)");
}

/// A case of a match at an indexed family takes the index equations by `Prim.J'`, and what that comes to is applied to the memo. At `Prim.refl` such a call has fired. It is not the
/// stuck call, though something in the memo is waited on: `Prim.J'` matches on its proof alone (a call that carries an equation waits on its proof alone;
/// a known fault, where this goal was 4 KB of raw eliminators).
#[test]
fn a_call_that_carries_an_equation_has_fired_at_refl_whatever_it_is_then_applied_to() {
    let c = check(
        "data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

mutual
  fa : {n : ℕ} → Vec ℕ n → ℕ
  fa vnil = zero
  fa (vcons x vnil) = zero
  fa (vcons x (vcons y v)) = fb v
  fb : {n : ℕ} → Vec ℕ n → ℕ
  fb vnil = zero
  fb (vcons x vnil) = zero
  fb (vcons x (vcons y v)) = fa v

g : (P : ℕ → Type 0) {m : ℕ} (v : Vec ℕ m) → P (fb (vcons zero (vcons zero v)))
unfolding fa
g P v = ?
",
    );
    let computed = decl(&c, "g").goals[0].computed.as_deref();
    assert_eq!(computed, Some("P (fa v)"));
}

/// The same where the variable that is waited on stands in an EARLIER argument of `Prim.J`: its endpoints.
#[test]
fn a_call_that_carries_an_equation_has_fired_at_refl_whatever_its_case_waits_on() {
    let c = check(
        "abbrev wf : ℕ → ℕ
wf n = J ℕ n (λ y _. ℕ) (elim n [ zero ↦ zero | suc k ↦ k ]) n Prim.refl

g : (P : ℕ → Type 0) (n : ℕ) → P (wf n)
g P n = ?
",
    );
    let computed = decl(&c, "g").goals[0].computed.as_deref();
    assert_eq!(
        computed,
        Some("P (elim n as (λ x. ℕ) [ zero ↦ 0 | suc k ↦ k ])")
    );
}

/// A hole at a type of `rows` rows. Each row takes some thousands of steps to compute, and computes to `Unit`.
fn rows(rows: &str) -> String {
    format!(
        "{PRE}abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

abbrev times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus m (times n m)

abbrev odd : ℕ → Bool → Bool
odd zero b = b
odd (suc n) false = odd n true
odd (suc n) true = odd n false

-- (`none f n` gives each row, each time that it is read, a call of its own: with `zero` the rows would share their sums)
abbrev none : (ℕ → ℕ) → ℕ → ℕ
none f n = zero

abbrev Row : (ℕ → ℕ) → ℕ → Type 0
Row f zero = ⊥
Row f (suc n) = T (odd (times (suc n) (ten (ten (none f n)))) true) × Row (λ x. f x) n

r : Row (λ n. n) ({rows})
r = ?h
"
    )
}

/// What one run says of `r`.
struct Seen {
    goal: crate::report::Goal,
    /// its group met a limit of this run's, and gets no record
    felt: bool,
    /// it came from a record
    reused: bool,
}

impl Seen {
    /// The computed form stops short.
    fn cut(&self) -> bool {
        let computed = self.goal.computed.as_deref();
        computed.is_some_and(|t| t.contains("…[not reached]"))
    }

    /// All that the goal shows: its text, and the normal form, which the text leaves out beside a computed form that is whole.
    fn shown(&self) -> (String, Option<String>) {
        let normal = self.goal.goal.as_ref().and_then(|g| g.normal.clone());
        (crate::report::goal_type_text(&self.goal), normal)
    }
}

/// One run over `src` and the cache at `dir`, under the step limit `steps` if one is given. Under `plain` no eliminator is shown as a call, so
/// the task that makes the goal's normal form ends with the normal form.
fn run_over(src: &str, dir: &std::path::Path, steps: Option<u64>, plain: bool) -> Seen {
    let (src, dir) = (src.to_string(), dir.to_path_buf());
    antt_terms::with_large_stack(move |stack| {
        let on = CheckOptions::on(stack);
        let options = CheckOptions {
            allow_holes: true,
            cache: Some(Cache { dir, threads: 0 }),
            limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
            ..on
        };
        let fault = Fault {
            declaration: String::new(),
            at: FaultAt::NoCallShown,
        };
        let modules = &mut MemoryModules(Default::default());
        let c = match plain {
            true => check_with_fault(&src, "lib.App", modules, options, fault),
            false => check_with(&src, "lib.App", modules, options),
        };
        let record = c.group_records.iter().find(|g| g.name == "r");
        let r = decl(&c, "r");
        Seen {
            goal: r.goals[0].clone(),
            felt: record.is_some_and(|g| g.felt_the_limit),
            reused: r.reused,
        }
    })
}

/// [`run_over`] an empty cache.
fn run_once(src: &str, steps: u64, plain: bool) -> Seen {
    let dir = scratch(&format!("{steps}-{plain}"));
    let seen = run_over(src, &dir, Some(steps), plain);
    let _ = std::fs::remove_dir_all(&dir);
    seen
}

/// A folder that no other call has: the tests of this file run side by side in one process.
fn scratch(tag: &str) -> std::path::PathBuf {
    static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = format!("antt-computed-{tag}-{}-{call}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// Two runs over one cache, at the default limits: the first records `r`, and the second takes it from the record and shows the same.
fn recorded_and_shown_alike(src: &str, tag: &str) -> Seen {
    let dir = scratch(tag);
    let cold = run_over(src, &dir, None, false);
    assert!(!cold.reused, "the cache was not empty");
    assert!(!cold.felt, "the first run made no record of `r`");
    let warm = run_over(src, &dir, None, false);
    assert!(warm.reused, "the second run elaborated `r` again");
    assert_eq!(warm.shown(), cold.shown());
    let _ = std::fs::remove_dir_all(&dir);
    cold
}

/// The greatest step limit of a run that is below the display's own budget.
const BELOW: u64 = crate::elab::NF_GOAL_STEPS - 1;

/// The display's own steps are the same in every run. So a goal whose computed form they cut short is recorded like any other.
#[test]
fn a_goal_that_is_shown_in_part_reads_the_same_from_the_cache() {
    let thousand = "times (ten zero) (times (ten zero) (ten zero))";
    let cold = recorded_and_shown_alike(&rows(thousand), "in-part");
    assert!(cold.cut(), "shown whole: {:?}", cold.goal.computed);
}

/// A goal whose normal form takes nearly all of the display's own steps is recorded too. The number of rows is searched for: the last that fits just below the display's budget.
#[test]
fn a_normal_form_that_nearly_fills_the_displays_own_steps_is_recorded() {
    let src = (1..16)
        .map(|n| rows(&(8 * n).to_string()))
        .take_while(|src| !run_once(src, BELOW, false).felt)
        .last()
        .expect("eight rows fit");
    let cold = recorded_and_shown_alike(&src, "plain");
    assert_eq!(cold.goal.normal_note, None);
}

/// A run's own step limit, where it is below the display's budget, is another matter: what a goal then shows holds for that limit only. A
/// computed form that it cuts short is not recorded.
///
/// The limit is searched for: the greatest at which the computed form is cut. The normal form drops what is dear, so at that limit it is
/// still made whole. So the computed form alone meets a limit.
#[test]
fn a_computed_form_that_the_runs_own_limit_cuts_short_is_not_recorded() {
    let row = a_row_that_is_not_reached("Boxed ℕ");
    let src = format!("{PRE}{row}\nr : (s : L ℕ) → Row s 6\nr = ?h\n");
    let top = run_once(&src, BELOW, true);
    assert!(
        !top.cut() && top.goal.normal_note.is_none() && !top.felt,
        "at {BELOW} steps all should fit: cut {}, felt {}, {:?}",
        top.cut(),
        top.felt,
        top.goal.normal_note
    );
    let (steps, seen) = (1..BELOW / 1_000)
        .rev()
        .map(|k| (k * 1_000, run_once(&src, k * 1_000, true)))
        .find(|(_, seen)| seen.cut())
        .expect("no step limit cuts the computed form short");
    assert_eq!(
        seen.goal.normal_note, None,
        "at {steps} steps the normal form ran out too"
    );
    assert!(seen.felt, "cut short at {steps} steps, and recorded");
}

// ------------------------------------------------------------------ by shape

/// The lines of the display by shape of `name`'s one goal.
fn by_shape<'c>(c: &'c Checked, name: &str) -> &'c [String] {
    let d = decl(c, name);
    let laid = d
        .goals
        .first()
        .unwrap_or_else(|| panic!("{name} has no goal: {:?}", d.errors));
    &(laid.by_shape.as_ref())
        .unwrap_or_else(|| panic!("{name} is on one line: {}", goal(c, name)))
        .lines
}

fn is_whole(c: &Checked, name: &str) -> bool {
    decl(c, name).goals[0]
        .by_shape
        .as_ref()
        .is_some_and(|laid| laid.whole)
}

/// As many brackets are closed as are opened, of each kind.
fn balanced(lines: &[String]) -> bool {
    let count = |c: char| lines.iter().map(|l| l.matches(c).count()).sum::<usize>();
    count('(') == count(')') && count('{') == count('}') && count('[') == count(']')
}

/// A goal that does not fit on a line is laid out by the shape of its proofs. A λ's hypothesis has a line, and what follows stands further in. Each part of a
/// tuple has a line. A pair that is the last part of a pair goes on in the same column behind `× ( `, so a chain of pairs, which is what a run
/// of statements owes, does not drift. A tuple of five and four nested pairs are different types, and are shown differently.
#[test]
fn a_long_goal_is_laid_out_by_the_shape_of_its_proofs() {
    let c = check(
        "a : Computes (seq (load zero) (seq (load (suc zero)) (seq (load (suc (suc zero))) (test (suc zero) skip (load zero)))))
a = ?

abbrev Flat : L ℕ → Type 0
Flat s = (zero < len s) × (suc zero < len s) × (suc (suc zero) < len s) × (suc (suc (suc zero)) < len s) × (len s ≡ len s)

abbrev Nest : L ℕ → Type 0
Nest s = (zero < len s) × ((suc zero < len s) × ((suc (suc zero) < len s) × ((suc (suc (suc zero)) < len s) × (len s ≡ len s))))

b : (s : L ℕ) → Flat (cons zero (cons zero s)) × Nest (cons zero (cons zero s))
b = ?
",
    );
    assert_eq!(
        crate::report::goal_text(&decl(&c, "a").goals[0]),
        "  ⊢ (s : L ℕ) →
        0 < len s
      × ( 1 < suc (len s)
      × ( 2 < suc (suc (len s))
      × ( ( Unit {0} →
              suc (suc (suc (len s))) ≡ len s )
      × ( ⊥ →
              Unit {0}
            × suc (suc (suc (suc (len s)))) ≡ len s ))))
    (computed from: Computes (seq (load 0) (seq (load 1) (seq (load 2) (test 1 skip (load 0))))))
"
    );
    assert_eq!(
        goal(&c, "b"),
        "(s : L ℕ) →
        (   Unit {0}
          × Unit {0}
          × 2 < suc (suc (len s))
          × 3 < suc (suc (len s))
          × suc (suc (len s)) ≡ suc (suc (len s)) )
      × ( Unit {0}
      × ( Unit {0}
      × ( 2 < suc (suc (len s))
      × ( 3 < suc (suc (len s))
      × suc (suc (len s)) ≡ suc (suc (len s)) ))))
    (computed from: (s : L ℕ) → Flat (cons 0 (cons 0 s)) × Nest (cons 0 (cons 0 s)))"
    );
    // (the report on one line is as it was)
    let computed = decl(&c, "b").goals[0].computed.as_deref();
    assert!(
        computed.is_some_and(|text| !text.contains('\n')),
        "{computed:?}"
    );
}

/// A display by shape that leaves nothing out is the type's text with line breaks in it: pasted where a type is written, lines and all, it is read as
/// the type of the goal. Among the parts: named ones, one of them a function; a part in brackets before another part; a product with named
/// parts that is no last part.
#[test]
fn what_is_laid_out_whole_reads_back() {
    let holes = "a : Computes (seq (load zero) (seq (load (suc zero)) (seq (load (suc (suc zero))) (test (suc zero) skip (load zero)))))
a = ?

d : Computes (test zero (test (suc zero) (test zero (load zero) (load zero)) (test zero (load zero) (load zero))) (test (suc zero) (test zero (load zero) (load zero)) (test zero (load zero) (load zero))))
d = ?

infixr 1 ◌⊎◌
data ◌⊎◌ (A B : Type 0) : Type 0 where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

abbrev Dep : L ℕ → Type 0
Dep s = (x : ℕ) × (f : ℕ → ℕ) × (T (ltb x (len s)) ⊎ T (ltb (f x) (len s))) × ((y : ℕ) × (f y < len s) × (len s ≡ len s)) × (len s ≡ len s)

n : (s : L ℕ) → Dep (cons zero s)
n = ?
";
    let c = check(holes);
    let named = by_shape(&c, "n");
    let has = |text: &str| named.iter().any(|l| l.trim_start() == text);
    assert!(has("(x : ℕ)") && has("× (x' : ℕ → ℕ)"), "{named:#?}");
    assert!(
        has("× (T (ltb x (suc (len s))) ⊎ T (ltb (x' x) (suc (len s))))"),
        "{named:#?}"
    );
    let mut pasted = holes.to_string();
    for name in ["a", "d", "n"] {
        let lines = by_shape(&c, name);
        assert!(lines.len() > 5 && balanced(lines), "{lines:#?}");
        assert!(
            is_whole(&c, name) && !lines.iter().any(|l| l.contains('…')),
            "{lines:#?}"
        );
        assert!(!goal(&c, name).contains("paste back"));
        // (as `antt check` prints them: four columns in)
        pasted += &format!(
            "\n{name}' :\n    {}\n{name}' = {name}\n",
            lines.join("\n    ")
        );
    }
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for name in ["a'", "d'", "n'"] {
        let d = decl(&c, name);
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{name}: {:?}",
            d.errors
        );
    }
}

/// A part that is too wide for a line, and takes more than the display's room even filled, loses what stands in its innermost brackets, and the display is not
/// whole.
#[test]
fn a_wide_part_is_cut_by_its_brackets() {
    let nest = (0..2_400).fold("s".to_string(), |inner, _| format!("(app s {inner})"));
    let c = check(&format!(
        "abbrev app : L ℕ → L ℕ → L ℕ
app nil t = t
app (cons x xs) t = cons x (app xs t)

abbrev Wide : L ℕ → Type 0
Wide s = (zero < len {nest}) × (len s ≡ len s)

e : (s : L ℕ) → Wide s
e = ?

data Kept (A : Type 0) (a : A) : Type 0 where
  kept : Kept A a

abbrev Named : L ℕ → Type 0
Named s = (p : L (L (zero < len {nest}))) × Kept (L ℕ) s × Kept (L (L (zero < len s))) nil × Kept (L (L (zero < len {nest}))) p

m : (s : L ℕ) → Named s
m = ?
"
    ));
    // (a part with a name keeps the name)
    let named = by_shape(&c, "m")[1].trim_start();
    assert!(
        named.starts_with("(x : L (L (0 < len (app s (")
            && named.contains("(…)")
            && named.ends_with(')'),
        "{named}"
    );
    assert!(balanced(by_shape(&c, "m")), "{:#?}", by_shape(&c, "m"));
    let lines = by_shape(&c, "e");
    assert_eq!(lines.len(), 3, "{lines:#?}");
    assert!(balanced(lines), "{lines:#?}");
    let wide = &lines[1];
    assert!(
        wide.trim_start().starts_with("0 < len (app s (app s (") && wide.contains("(…)"),
        "{wide}"
    );
    assert!(
        wide.len() <= crate::report::BY_SHAPE.width,
        "{}",
        wide.len()
    );
    assert!(
        wide.len() > crate::report::BY_SHAPE.width - 16,
        "as much as fits: {wide}"
    );
    assert_eq!(lines[2].trim_start(), "× len s ≡ len s");
    assert!(!is_whole(&c, "e"));
}

/// `three s (three s …) (three s …)`, so many calls deep: stuck on `s`, so it is shown as it stands.
fn tree(deep: usize) -> String {
    match deep {
        0 => "s".to_string(),
        _ => format!("(three s {0} {0})", tree(deep - 1)),
    }
}

const THREE: &str = "abbrev three : L ℕ → L ℕ → L ℕ → L ℕ
three nil a b = a
three (cons x xs) a b = b
";

#[test]
fn a_wide_record_type_is_broken_between_its_fields() {
    let fact =
        |n: usize| ["a-long-name-for-a-number ≡ a-long-name-for-a-number"; 2][..n].join(" → ");
    let (one, two) = (fact(1), fact(2));
    let c = check(&format!(
        "e : (a-long-name-for-a-number : ℕ) → record {{ p : {two}; q : {one}; r : {two} }}\ne a-long-name-for-a-number = ?\n"
    ));
    let lines = [
        format!("record {{p : {two};"),
        format!("  q : {one};"),
        format!("  r : {two}}}"),
    ];
    assert_eq!(by_shape(&c, "e"), lines);
}

#[test]
fn a_row_of_short_pieces_fills_its_lines() {
    let row = "a ∷ b ∷ ".repeat(40);
    let c = check(&format!(
        "infixr 5 ◌∷◌\ndata R : Type 0 where\n  end : R\n  ◌∷◌ : ℕ → R → R\n\ne : (a b : ℕ) → Id R ({row}end) end\ne a b = ?\n"
    ));
    let lines = by_shape(&c, "e");
    assert!(lines.len() < 9 && is_whole(&c, "e"), "{lines:#?}");
}

/// A part that is too wide for a line is broken over lines, if the display has room for them. Nothing is left out then, and the display
/// pastes back.
#[test]
fn a_wide_part_is_broken_over_lines_where_there_is_room() {
    let src = format!(
        "{THREE}
abbrev Wide : L ℕ → Type 0
Wide s = (zero < len {}) × (len s ≡ len s)

e : (s : L ℕ) → Wide s
e = ?
",
        tree(5)
    );
    let c = check(&src);
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    assert!(lines.len() > 3 && lines.len() <= room.lines, "{lines:#?}");
    assert!(
        is_whole(&c, "e") && balanced(lines) && !lines.iter().any(|l| l.contains('…')),
        "{lines:#?}"
    );
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(!goal(&c, "e").contains("paste back"));
    assert_eq!(
        lines.last().map(|l| l.trim_start()),
        Some("× len s ≡ len s")
    );
    // (as `antt check` prints them: four columns in)
    let pasted = format!("{src}\ne' :\n    {}\ne' = e\n", lines.join("\n    "));
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let d = decl(&c, "e'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// A goal's stated and computed forms do not stand TOGETHER on a line that is wider than the display, and a type in which nothing computes does not stand on one, if it can be
/// helped: a reader's tool may cut a check's lines, with no mark where one goes on. A goal with nothing to compute, whose type as it is stated is too wide for a line, has a display too: by its shape, or filled. And a display that
/// would leave something out gives way to the whole type filled over lines, and not to the whole on one line.
#[test]
fn a_goals_stated_and_computed_forms_are_not_left_on_one_wide_line() {
    let list = |items: usize| {
        (0..items).rev().fold("nil".to_string(), |tail, n| {
            let number = (0..n % 3).fold("zero".to_string(), |m, _| format!("(suc {m})"));
            format!("(cons {number} {tail})")
        })
    };
    // (a hypothesis for each number, so that by its shape the display has more lines than its room)
    let many = |n: usize| {
        (0..n)
            .map(|k| {
                format!(
                    "Holds (cons {} nil) → ",
                    "(suc ".repeat(k % 5) + "zero" + &")".repeat(k % 5)
                )
            })
            .collect::<String>()
    };
    let src = format!(
        "data Holds : L ℕ → Type 0 where

n : Holds {}
n = ?

a : (s : L ℕ) → {}Holds s
a = ?

abbrev Many : L ℕ → Type 0
Many s = {}Holds s

m : (s : L ℕ) → Many s
m = ?

abbrev Named : L ℕ → Type 0
Named nil = zero < zero
Named (cons x s) = Holds s

t : (s : L ℕ) → Named (cons zero {})
t s = ?

abbrev Gone : L ℕ → Type 0
Gone nil = Holds nil
Gone (cons x s) = Holds nil

r : Gone {}
r = ?

abbrev Same : L ℕ → L ℕ
Same s = s

u : (s : L ℕ) → Holds (Same {})
u s = ?

data {} : Type 0 where

w : (s : L ℕ) → {} → Holds s
w = ?

k : Holds {}
k = ?
",
        list(64),
        "Holds (cons zero (cons (suc zero) s)) → ".repeat(8),
        many(420),
        list(16),
        list(64),
        list(64),
        "Z".repeat(200),
        "Z".repeat(200),
        list(40)
    );
    let c = check(&src);
    let room = crate::report::BY_SHAPE;
    for name in ["n", "a", "m"] {
        let lines = by_shape(&c, name);
        assert!(is_whole(&c, name) && balanced(lines), "{name}: {lines:#?}");
        assert!(
            lines.len() > 1 && lines.iter().all(|l| l.len() <= room.width),
            "{name}: {lines:#?}"
        );
        assert!(!goal(&c, name).contains("paste back"), "{name}");
    }
    // nothing computes in the first two: the display is the stated type's own, and no line under it says what it was computed from
    for name in ["n", "a"] {
        assert_eq!(decl(&c, name).goals[0].computed, None, "{name}");
        assert!(
            !goal(&c, name).contains("computed"),
            "{name}: {}",
            goal(&c, name)
        );
    }
    // (a chain of arrows by its shape: a line for the binder, one for each of the eight hypotheses, one for the conclusion)
    assert_eq!(by_shape(&c, "a").len(), 10, "{:#?}", by_shape(&c, "a"));
    // (420 hypotheses take more lines by their shape than the room has: filled they take few)
    assert!(by_shape(&c, "m").len() < 120, "{}", by_shape(&c, "m").len());
    // Two forms that each fit a line, and do not fit one together, have a line each: the computed form first.
    let two = &decl(&c, "t").goals[0];
    let (stated, computed) = (
        &two.goal.as_ref().expect("a goal").glued,
        two.computed.as_ref().expect("computed"),
    );
    assert!(two.by_shape.is_none() && stated.len() <= room.width && computed.len() <= room.width);
    assert!(
        stated.len() + computed.len() > room.width,
        "{stated}\n{computed}"
    );
    let shown = goal(&c, "t");
    // (the stated type stands whole under it, not cut short as under a display: nothing that stood on the one line is left out)
    assert!(
        shown.starts_with(&format!("{computed}\n    (computed from: {stated})"))
            && !shown.contains('…'),
        "{shown}"
    );
    // (so also where the stated type is wider than a line, which is then filled over lines: the cut under a display would take most of it)
    let wide_stated = &decl(&c, "r").goals[0];
    let (stated, computed) = (
        &wide_stated.goal.as_ref().expect("a goal").glued,
        wide_stated.computed.as_ref().expect("computed"),
    );
    assert!(wide_stated.by_shape.is_none() && stated.len() > room.width);
    let lines = wide_stated.stated_lines.as_ref().expect("filled");
    assert_eq!(
        goal(&c, "r"),
        format!(
            "{computed}\n    (computed from:\n      {})",
            lines.join("\n      ")
        )
    );
    // Under a display of the stated type stands its normal form, as it stood behind the type on one line.
    let under = goal(&c, "u");
    assert!(
        decl(&c, "u").goals[0].computed.is_none() && is_whole(&c, "u"),
        "{under}"
    );
    assert!(
        under.contains("\n    (unfolded:\n      Holds (cons 0 ") && !under.contains("computed"),
        "{under}"
    );
    // A word that is wider than a line cannot be helped: the display leaves something out, and the whole type stands in for it on one line, as before.
    let wide = goal(&c, "w");
    assert!(!is_whole(&c, "w") && !wide.contains('…'), "{wide}");
    assert!(
        wide.lines()
            .next()
            .is_some_and(|l| l.len() > room.width && l.ends_with("→ Holds s")),
        "{wide}"
    );
    // A nest that would fit by its shape, each item further in, and would be mostly blanks so, is filled.
    let nest = by_shape(&c, "k");
    assert!(
        is_whole(&c, "k") && (2..=4).contains(&nest.len()),
        "{nest:#?}"
    );
    let pasted = format!(
        "{src}\nn' :\n    {}\nn' = n\n\na' :\n    {}\na' = a\n\nm' :\n    {}\nm' = m\n",
        by_shape(&c, "n").join("\n    "),
        by_shape(&c, "a").join("\n    "),
        by_shape(&c, "m").join("\n    ")
    );
    let c = check(&pasted);
    for name in ["n'", "a'", "m'"] {
        let d = decl(&c, name);
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{name}: {:?}",
            d.errors
        );
    }
}

/// A long list written as a nest, `cons a (cons b …)`. Broken by its shape, each nest stands further in, and the closing brackets, all on the last line, pass the
/// width. So the display's wide lines are filled: as many words on a line as fit, every line but the first at one margin. Nothing is left
/// out, the parts round them keep their lines, and the display pastes back.
#[test]
fn a_deep_nest_is_filled_and_the_goal_keeps_its_lines() {
    let list = |items: usize| {
        (0..items).rev().fold("nil".to_string(), |tail, n| {
            let number = (0..n % 3).fold("zero".to_string(), |m, _| format!("(suc {m})"));
            format!("(cons {number} {tail})")
        })
    };
    // (The shorter list would fit by its shape, an item to a line and each further in. It is filled with the longer, which would not.)
    let src = format!(
        "data Holds : L ℕ → Type 0 where

abbrev Wide : L ℕ → Type 0
Wide s = (len s ≡ len s) × (Holds {} → Holds {} → (zero < len s) × (len s ≡ len s))

e : (s : L ℕ) → Wide s
e = ?

abbrev Rel : L ℕ → Type 0
Rel nil = zero < zero
Rel (cons x s) = Holds {}

q : (s : L ℕ) → Rel (cons zero s)
q s = ?

abbrev Long : L ℕ → Type 0
Long s = (len s ≡ len s) × Holds {}

l : (s : L ℕ) → Long s
l = ?
",
        list(64),
        list(57),
        list(64),
        list(400)
    );
    let c = check(&src);
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    assert!(
        is_whole(&c, "e") && balanced(lines) && !lines.iter().any(|l| l.contains('…')),
        "{lines:#?}"
    );
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    // (the two lists take few lines, none far in)
    let of_the_lists: Vec<&String> = lines.iter().filter(|l| l.contains("cons")).collect();
    assert!((4..=16).contains(&of_the_lists.len()), "{lines:#?}");
    let margin = |l: &String| l.len() - l.trim_start().len();
    assert!(lines.iter().all(|l| margin(l) <= 16), "{lines:#?}");
    assert!(goal(&c, "e").starts_with(lines[0].as_str()) && !goal(&c, "e").contains("paste back"));
    assert_eq!(
        lines.last().map(|l| l.trim_start()),
        Some("× len s ≡ len s )")
    );
    // (A nest ends in as many closing brackets as it is deep. Where they are more than a line holds, a line is broken among them.)
    let long = by_shape(&c, "l");
    assert!(is_whole(&c, "l") && balanced(long), "{long:#?}");
    assert!(long.iter().all(|l| l.len() <= room.width), "{long:#?}");
    assert!(
        long.iter().any(|l| l.trim_start().starts_with(")))")),
        "{long:#?}"
    );
    // (a goal that has no shape is filled likewise, where it stood on one line)
    let alone = by_shape(&c, "q");
    assert!(
        is_whole(&c, "q") && (2..=8).contains(&alone.len()) && alone[0].starts_with("Holds (cons"),
        "{alone:#?}"
    );
    assert!(alone.iter().all(|l| l.len() <= room.width), "{alone:#?}");
    let pasted = format!(
        "{src}\ne' :\n    {}\ne' = e\n\nl' :\n    {}\nl' = l\n",
        lines.join("\n    "),
        long.join("\n    ")
    );
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for name in ["e'", "l'"] {
        let d = decl(&c, name);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    }
}

/// A goal that is no function type and no product has nothing to lay out by shape. If its computed form is too wide for a line, it is broken over lines all the
/// same.
#[test]
fn a_wide_goal_that_has_no_shape_is_broken_over_lines() {
    // (165 bytes with what stands before it: too long for the goal's one line, and not too wide for a line of the display)
    let small = format!("(three s {} (three s {} {}))", tree(3), tree(2), tree(1));
    let c = check(&format!(
        "{THREE}
abbrev Rel : L ℕ → Type 0
Rel nil = zero < zero
Rel (cons x s) = zero < len {}

abbrev Small : L ℕ → Type 0
Small nil = zero < zero
Small (cons x s) = zero < len {}

q : (s : L ℕ) → Rel (cons zero s)
q s = ?

r : (s : L ℕ) → Small (cons zero s)
r s = ?
",
        tree(5),
        small
    ));
    let (lines, room) = (by_shape(&c, "q"), crate::report::BY_SHAPE);
    assert!(
        lines.len() > 1 && is_whole(&c, "q") && balanced(lines),
        "{lines:#?}"
    );
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines[0].starts_with("0 <"), "{lines:#?}");
    assert!(decl(&c, "r").goals[0].by_shape.is_none());
}

/// Such a goal has a display only if that leaves nothing out. One line that is cut for width would show less than the form on one line does.
#[test]
fn a_goal_that_has_no_shape_and_cannot_be_shown_whole_stays_on_one_line() {
    // (too many lines for the room; and longer than all that is printed to be laid out)
    for deep in [11, 14] {
        let c = check(&format!(
            "{THREE}
abbrev Rel : L ℕ → Type 0
Rel nil = zero < zero
Rel (cons x s) = zero < len {}

q : (s : L ℕ) → Rel (cons zero s)
q s = ?
",
            tree(deep)
        ));
        let g = &decl(&c, "q").goals[0];
        assert!(g.by_shape.is_none() && g.computed.is_some(), "{deep}");
        assert!(goal(&c, "q").len() > 4_000, "{}", goal(&c, "q").len());
    }
}

/// Several lines are broken. Each keeps what the layout wrote behind it, and the display pastes back.
#[test]
fn each_broken_line_keeps_what_follows_it() {
    let t = tree(5);
    let src = format!(
        "{THREE}
abbrev Three : L ℕ → Type 0
Three s = (zero < len {t}) → (zero < len {t}) → (zero < len {t})

e : (s : L ℕ) → Three s
e = ?
"
    );
    let c = check(&src);
    let lines = by_shape(&c, "e");
    assert!(is_whole(&c, "e") && balanced(lines), "{lines:#?}");
    assert_eq!(
        lines.iter().filter(|l| l.ends_with('→')).count(),
        3,
        "{lines:#?}"
    );
    let pasted = format!("{src}\ne' :\n    {}\ne' = e\n", lines.join("\n    "));
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let d = decl(&c, "e'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// Where the room does not do for every line that is too wide, the last line is broken first, which is the conclusion; then the others from the top. A line
/// that cannot be broken within what is left, by its shape or filled, is cut by its brackets, as before.
#[test]
fn the_conclusion_is_broken_first() {
    let two = |hypothesis: usize, conclusion: usize| {
        check(&format!(
            "{THREE}
abbrev Two : L ℕ → Type 0
Two s = (zero < len {}) → (zero < len {})

e : (s : L ℕ) → Two s
e = ?
",
            tree(hypothesis),
            tree(conclusion)
        ))
    };
    let marked = |c: &Checked| -> Vec<usize> {
        let lines = by_shape(c, "e");
        assert!(
            lines.len() <= crate::report::BY_SHAPE.lines && balanced(lines),
            "{lines:#?}"
        );
        (0..lines.len())
            .filter(|k| lines[*k].contains('…'))
            .collect()
    };
    // (there is room for both)
    let c = two(8, 8);
    assert!(
        marked(&c).is_empty() && is_whole(&c, "e"),
        "{:?} of {}",
        marked(&c),
        by_shape(&c, "e").len()
    );
    // (for both still, filled: by their shapes there is room for the conclusion alone)
    let c = two(9, 9);
    assert!(
        marked(&c).is_empty() && is_whole(&c, "e") && by_shape(&c, "e").len() < 100,
        "{:?} of {}",
        marked(&c),
        by_shape(&c, "e").len()
    );
    // (for one: the hypothesis, which is the second line, stays cut)
    let c = two(10, 10);
    assert!(
        marked(&c) == [1] && !is_whole(&c, "e"),
        "{:?} of {}",
        marked(&c),
        by_shape(&c, "e").len()
    );
    // (the conclusion is too long for all the room: then the hypothesis has it)
    let c = two(9, 11);
    assert_eq!(marked(&c), [by_shape(&c, "e").len() - 1]);
    assert!(by_shape(&c, "e").len() > 20);
}

/// Where there are too many lines, every branch is shown equally far: as many lines down from the first line, counted along its own way, as fit the
/// room. Beyond that a function type shows its hypothesis and `→ …`, and a product `× …`.
#[test]
fn too_many_lines_are_cut_equally_far_down_each_branch() {
    let mut code = "(load zero)".to_string();
    for _ in 0..9 {
        code = format!("(test zero {code} {code})");
    }
    let c = check(&format!("f : Computes {code}\nf = ?\n"));
    let lines = by_shape(&c, "f");
    let room = crate::report::BY_SHAPE;
    assert!(
        lines.len() <= room.lines && lines.len() > room.lines / 2,
        "{lines:#?}"
    );
    assert!(balanced(lines) && !is_whole(&c, "f"), "{lines:#?}");
    let at_column = |n: usize, text: &str| {
        (lines.iter())
            .filter(|l| l.len() - l.trim_start().len() == n && l.trim_start() == text)
            .count()
    };
    assert_eq!(at_column(4, "( T (ltb 0 (len s)) →"), 1, "{lines:#?}");
    assert_eq!(
        at_column(2, "× ( T (not (ltb 0 (len s))) →"),
        1,
        "{lines:#?}"
    );
    // (marks in the first branch and in the second)
    let second = (lines
        .iter()
        .position(|l| *l == "  × ( T (not (ltb 0 (len s))) →"))
    .expect("the second");
    let marks = |lines: &[String]| lines.iter().filter(|l| l.contains('…')).count();
    assert!(
        marks(&lines[..second]) >= 3 && marks(&lines[second..]) >= 3,
        "{lines:#?}"
    );
}

/// A first branch that is a long chain does not hide the second: a part's distance is counted from its own product's first line, and not
/// through the lines of the parts before it.
#[test]
fn a_long_first_branch_leaves_the_second_in_sight() {
    // (so long that the whole text does not fit the room filled either)
    let mut first = "skip".to_string();
    for _ in 0..1_200 {
        first = format!("(seq (load zero) {first})");
    }
    let c = check(&format!(
        "g : Computes (test zero {first} (seq (load zero) (load zero)))\ng = ?\n"
    ));
    let lines = by_shape(&c, "g");
    assert!(
        lines.len() <= crate::report::BY_SHAPE.lines && balanced(lines),
        "{lines:#?}"
    );
    let at = |text: &str| lines.iter().position(|l| l.contains(text));
    let second = at("T (not (ltb 0 (len s))) →").unwrap_or_else(|| panic!("{lines:#?}"));
    assert!(
        second > 200 && second + 4 == lines.len(),
        "the second branch whole, after most of the room: {lines:#?}"
    );
    // (between them stand the first branch's closing brackets, on lines of their own)
    let mark = (lines[..second].iter()).rposition(|l| !l.bytes().all(|b| b == b')'));
    assert!(
        mark.is_some_and(|mark| lines[mark].trim_start().starts_with("× …")),
        "{lines:#?}"
    );
}

/// A chain of pairs that is too long for the room ends in `× …`, and its brackets are closed. No line passes the width: the closing brackets go on over
/// lines of their own.
#[test]
fn a_chain_that_is_too_long_ends_in_a_mark() {
    // (so long that the whole text does not fit the room filled either)
    let mut code = "skip".to_string();
    for _ in 0..1_200 {
        code = format!("(seq (load zero) {code})");
    }
    let c = check(&format!("h : Computes {code}\nh = ?\n"));
    let lines = by_shape(&c, "h");
    let room = crate::report::BY_SHAPE;
    assert!(
        lines.len() <= room.lines && lines.len() + 4 > room.lines,
        "{lines:#?}"
    );
    assert!(balanced(lines), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    // (the brackets that do not fit behind the mark stand on lines of their own)
    let mark = (lines
        .iter()
        .rposition(|l| l.trim_start().starts_with("× …")))
    .expect("a mark");
    assert!(
        mark + 1 < lines.len()
            && lines[mark + 1..]
                .iter()
                .all(|l| l.bytes().all(|b| b == b')')),
        "{:#?}",
        &lines[mark..]
    );
    assert_eq!(lines[1].trim_start(), "0 < len s");
}

/// A chain that the room holds whole closes more brackets than a line has room for. They stand on lines of their own, and the display pastes back.
#[test]
fn closing_brackets_on_lines_of_their_own_paste_back() {
    let src = format!(
        "abbrev Chain : ℕ → L ℕ → Type 0
Chain zero s = len s ≡ len s
Chain (suc n) s = (zero < len s) × Chain n s

h : (s : L ℕ) → Chain {}zero{} s
h = ?
",
        "(suc ".repeat(250),
        ")".repeat(250)
    );
    let c = check(&src);
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    assert!(is_whole(&c, "h") && balanced(lines), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    let last = lines.last().expect("lines");
    assert!(last.bytes().all(|b| b == b')'), "{last}");
    let pasted = format!("{src}\nh' :\n    {}\nh' = h\n", lines.join("\n    "));
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let d = decl(&c, "h'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// A type whose display would take more bytes than `antt check` shows of one text is shown equally far down each branch, as one with too many lines is. So a long first
/// branch leaves the second in sight in what the check prints.
#[test]
fn a_display_is_made_to_fit_what_a_check_shows() {
    let s = "s".repeat(60);
    let c = check(&format!(
        "abbrev Chain : ℕ → L ℕ → Type 0
Chain zero s = len s ≡ len s
Chain (suc n) s = (zero < len s) × Chain n s

h : ({s} : L ℕ) → Chain {}zero{} {s} × (ℕ → Chain (suc zero) {s})
h {s} = ?
",
        "(suc ".repeat(300),
        ")".repeat(300)
    ));
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    let bytes: usize = lines.iter().map(|l| l.len() + 5).sum();
    assert!(
        !is_whole(&c, "h") && balanced(lines) && lines.len() < room.lines,
        "{lines:#?}"
    );
    assert!(bytes <= room.bytes && bytes > room.bytes / 2, "{bytes}");
    assert!(
        lines.iter().any(|l| l.contains("× …")) && lines.iter().any(|l| l.contains("ℕ →")),
        "{lines:#?}"
    );
    let shown = goal(&c, "h");
    assert!(
        shown.contains(&lines.join("\n    ")) && !shown.contains("[cut"),
        "{shown}"
    );
}

/// A run of arrows stands in one column, as a chain of pairs does, and what follows its last arrow two columns further in. So a row of hypotheses takes
/// little more than on one line: a break and a margin for each. The display pastes back.
#[test]
fn a_run_of_arrows_stands_in_one_column() {
    let src = format!(
        "abbrev Arrows : ℕ → L ℕ → Type 0
Arrows zero s = len s ≡ len s
Arrows (suc n) s = (zero < len s) → Arrows n s

h : (s : L ℕ) → Arrows {}zero{} s
h = ?
",
        "(suc ".repeat(150),
        ")".repeat(150)
    );
    let c = check(&src);
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    assert!(is_whole(&c, "h") && lines.len() == 152, "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert_eq!(lines[0], "(s : L ℕ) →");
    assert!(
        lines[1..151].iter().all(|l| l == "0 < len s →"),
        "{lines:#?}"
    );
    assert_eq!(lines[151], "  len s ≡ len s");
    let on_one_line = decl(&c, "h").goals[0].computed.as_ref().expect("computed");
    // (the lines hold no more bytes than the one line: two blanks before the conclusion, and no blank behind an arrow)
    let bytes: usize = lines.iter().map(String::len).sum();
    assert!(bytes <= on_one_line.len(), "{bytes}");
    assert!(
        goal(&c, "h").starts_with(&lines.join("\n    ")),
        "{}",
        goal(&c, "h")
    );
    // (in a host's room too small for the lines, the form on one line stands in their place)
    let small = crate::report::TextRoom {
        whole: on_one_line.len(),
        ..Default::default()
    };
    let shown = crate::report::goal_type_text_in(&decl(&c, "h").goals[0], 4, &small);
    assert!(
        shown.starts_with(&format!("{on_one_line}\n    (computed from: ")),
        "{shown}"
    );
    let pasted = format!("{src}\nh' :\n    {}\nh' = h\n", lines.join("\n    "));
    let c = check(&pasted);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let d = decl(&c, "h'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// Arrows and products that nest in one another step in at each nesting, and a run of arrows inside a part stands in that part's column.
#[test]
fn a_run_of_arrows_inside_a_part_stands_in_the_parts_column() {
    let c = check(
        "abbrev Both : L ℕ → Type 0
Both s = ((zero < len s) → (suc zero < len s) → (suc (suc zero) < len s) → (len s ≡ len s) × (len s ≡ len s)) × ((zero < len s) → (suc zero < len s) → len s ≡ len s)

h : (s : L ℕ) → (t : L ℕ) → Both s
h = ?
",
    );
    assert!(is_whole(&c, "h"));
    assert_eq!(
        by_shape(&c, "h").join("\n"),
        "(s : L ℕ) →
L ℕ →
    ( 0 < len s →
      1 < len s →
      2 < len s →
          len s ≡ len s
        × len s ≡ len s )
  × ( 0 < len s →
      1 < len s →
        len s ≡ len s )"
    );
}

/// A display that would leave something out gives way to the whole computed form FILLED over lines, where that leaves nothing out and fits the display's room.
/// The stated type stands cut short under it. Where that form is too long, the
/// display by shape stays. (So it does where the form was not reached to its end, or the record cuts it: `a_long_condition_is_shown_as_far_as_the_steps_reach`,
/// `a_host_chooses_how_much_of_a_goal_is_shown`.)
#[test]
fn a_display_that_leaves_something_out_gives_way_to_the_whole_filled() {
    // (more hypotheses than the display has lines)
    let rows = |n: usize| "(zero < len s) → ".repeat(n);
    let src = |n: usize| {
        format!(
            "abbrev Wide : L ℕ → Type 0\nWide s = {}(len s ≡ len s)\n\ne : (s : L ℕ) → Wide s\ne = ?\n",
            rows(n)
        )
    };
    let c = check(&src(450));
    let g = &decl(&c, "e").goals[0];
    let line = g.computed.as_ref().expect("computed");
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    assert!(is_whole(&c, "e") && line.len() < crate::report::WHOLE_IN_TEXT);
    // (the words of the one line, on far fewer lines than there are hypotheses, none too wide)
    let words = |text: &str| {
        text.split_whitespace()
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    assert_eq!(words(&lines.join(" ")), words(line));
    assert!(
        lines.len() < 60 && lines.iter().all(|l| l.len() <= room.width),
        "{lines:#?}"
    );
    assert_eq!(
        goal(&c, "e"),
        format!(
            "{}\n    (computed from: (s : L ℕ) → Wide s)",
            lines.join("\n    ")
        )
    );
    let c = check(&format!(
        "{}\ne' :\n    {}\ne' = e\n",
        src(450),
        lines.join("\n    ")
    ));
    let d = decl(&c, "e'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    // (too long to be shown whole: the display, with what it leaves out marked)
    let c = check(&src(2_500));
    let line = decl(&c, "e").goals[0].computed.as_ref().expect("computed");
    assert!(!is_whole(&c, "e") && line.len() > crate::report::WHOLE_IN_TEXT);
    let shown = goal(&c, "e");
    assert!(
        shown.contains("→ …") && shown.contains("so a form that holds it does not paste back"),
        "{shown}"
    );
    // (a long stated type costs no more than under a display)
    let stated = format!("{}T (not false)", rows(450));
    let c = check(&format!("{}\nw : (s : L ℕ) → {stated}\nw = ?\n", src(1)));
    let line = decl(&c, "w").goals[0].computed.as_ref().expect("computed");
    assert!(is_whole(&c, "w") && stated.len() > 3_000);
    let shown = goal(&c, "w");
    // (six bytes more for each line but the first, and the stated type cut short)
    assert!(
        shown.starts_with(by_shape(&c, "w")[0].as_str())
            && shown.len() < line.len() + 300 + 6 * by_shape(&c, "w").len(),
        "{shown}"
    );
    // (what the line shows and cannot be written at the hole is said under it, once)
    let c = check(&format!(
        "{}\ndata Tag (s : L ℕ) : Type 0 where\n  tag : Tag s\n\nu : {{s : L ℕ}} → Tag s → Wide s\nu t = ?\n",
        src(450)
    ));
    let shown = goal(&c, "u");
    assert!(is_whole(&c, "u") && !shown.contains('…'), "{shown}");
    assert_eq!(
        shown
            .matches("is not in scope at this hole, so this text does not paste back")
            .count(),
        1,
        "{shown}"
    );
}

/// A chain of projections that is longer than a line is broken before a dot, so a goal that holds one has a display that leaves nothing out, and it pastes back
/// (Rattle's goals hold such chains, `c.before.before …`).
#[test]
fn a_chain_of_projections_longer_than_a_line_is_broken() {
    let (depth, room) = (40, crate::report::BY_SHAPE);
    let deep = format!("Deep {}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
    let src = format!(
        "record Box (A : Type 0) : Type 0 where
  before : A
  here : ℕ

abbrev Deep : ℕ → Type 0
Deep zero = ℕ
Deep (suc n) = Box (Deep n)

data Holds : ℕ → Type 0 where
  holds : (n : ℕ) → Holds n

h : (c : {deep}) → Holds (c{}).here
h c = ?
",
        ".before".repeat(depth - 1)
    );
    let c = check(&src);
    let lines = by_shape(&c, "h");
    assert!(is_whole(&c, "h"), "{lines:#?}");
    assert!(
        lines.len() > 1 && lines.iter().all(|l| l.len() <= room.width),
        "{lines:#?}"
    );
    assert!(
        lines.iter().any(|l| l.trim_start().starts_with(").")),
        "{lines:#?}"
    );
    let c = check(&format!(
        "{src}\nk : (c : {deep}) →\n    {}\nk = h\n",
        lines.join("\n    ")
    ));
    let d = decl(&c, "k");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// A normal form, a line's value and a face's value that are too wide for a line are filled over lines, and those lines paste back. A normal form that
/// fits a line, but not behind the stated type, has a line of its own; so have a line's type under its value, and each face.
#[test]
fn a_wide_normal_form_value_and_face_are_filled_over_lines() {
    let long = |n: usize| format!("{}nil{}", "(cons k ".repeat(n), ")".repeat(n));
    let pre = "data Of (s : L ℕ) : Type 0 where\n  of : Of s\n\n";
    let text = |name: &str, c: &Checked| crate::report::goal_text(&decl(c, name).goals[0]);
    let admitted = |src: String, name: &str| {
        let c = check(&format!("{pre}{src}"));
        let d = decl(&c, name);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    };
    let (wide, half) = (long(40), long(16));
    let c = check(&format!(
        "{pre}abbrev W : ℕ → Type 0\nW k = Of {wide}\n\nabbrev H : L ℕ → ℕ → Type 0\nH s k = Of {half}\n\n\
         p : (k : ℕ) → W k\np k = ?\n\nq : (k : ℕ) → H {half} k\nq k = ?\n\n\
         data At (k : ℕ) : L ℕ → Type 0 where\n  at : At k {wide}\n\n\
         v : (k : ℕ) (s : L ℕ) → At k s → ℕ\nv k s at = let t : Of {wide} = of in ?\n\n\
         f : (k : ℕ) (i : 𝕀) → L ℕ [ i = 0 ↦ {wide} | i = 1 ↦ nil ]\nf k i = ?\n"
    ));
    for name in ["p", "q", "v", "f"] {
        let text = text(name, &c);
        assert!(text.lines().all(|line| line.len() <= 190), "{text}");
    }
    // (of a longer one the text has the beginning, and a host's larger room all: its lines would push the next goals away)
    let longer = check(&format!(
        "{pre}abbrev W : ℕ → Type 0\nW k = Of {0}\n\ndata At (k : ℕ) : L ℕ → Type 0 where\n  at : At k {0}\n\n\
         p : (k : ℕ) (s : L ℕ) → At k s → W k\np k s at = ?\n",
        long(600)
    ));
    let g = &decl(&longer, "p").goals[0];
    assert!(g.unfolded_lines.is_none() && g.context[1].value_lines.is_none());
    let cut = text("p", &longer);
    assert!(cut.lines().all(|line| line.len() <= 190), "{cut}");
    assert_eq!(cut.matches("…[cut: the first 150 of ").count(), 2, "{cut}");
    let larger = crate::report::TextRoom {
        whole: crate::report::GOAL_CAP,
        elsewhere: None,
    };
    assert!(!crate::report::goal_text_in(g, &larger).contains("…[cut"));
    // (not where the stated type names what the text cannot: there the normal form may be the one that pastes back)
    let unnamed = check(&format!(
        "{pre}abbrev W : ℕ → Type 0\nW j = Of {}\n\np : {{k : ℕ}} → Of (cons k nil) → W k\np x = ?\n",
        long(600).replace('k', "zero")
    ));
    assert!(!text("p", &unnamed).contains("…[cut"));
    let lines = (decl(&c, "p").goals[0].unfolded_lines.as_ref()).expect("filled");
    let under = format!("W k\n    (unfolded:\n      {})", lines.join("\n      "));
    assert_eq!(goal(&c, "p"), under);
    let pasted = lines.join("\n    ");
    admitted(
        format!("p' : (k : ℕ) → Of {wide} →\n    {pasted}\np' k x = x\n"),
        "p'",
    );
    assert_eq!(
        goal(&c, "q"),
        format!("H {half} k\n    (unfolded: Of {half})")
    );
    let context = &decl(&c, "v").goals[0].context;
    let (value, ty) = (
        context[1].value_lines.as_ref().expect("filled"),
        context[2].ty_lines.as_ref().expect("filled"),
    );
    let shown = format!(
        "    s ≔ {}\n      : L ℕ\n    t ≔ of\n      : {}\n",
        value.join("\n    "),
        ty.join("\n      ")
    );
    assert!(text("v", &c).contains(&shown), "{}", text("v", &c));
    let pasted = value.join("\n    ");
    admitted(
        format!("v' : (k : ℕ) → Of {wide} → Of (\n    {pasted})\nv' k x = x\n"),
        "v'",
    );
    let face = (decl(&c, "f").goals[0].boundary[0].lines.as_ref()).expect("filled");
    let shown = format!(
        "    boundary i = 0 ↦ {}\n      | i = 1 ↦ nil\n",
        face.join("\n      ")
    );
    assert!(text("f", &c).contains(&shown), "{}", text("f", &c));
    let pasted = face.join("\n    ");
    admitted(
        format!("f' : (k : ℕ) → Of {wide} → Of (\n    {pasted})\nf' k x = x\n"),
        "f'",
    );
}

/// A `let`'s value that is too wide for a line is left out, since the source has it. Not one that a type of the goal names, nor one that shows a hole or an open level; and the record keeps it.
#[test]
fn a_wide_value_of_a_let_is_left_out() {
    let long = |end: &str| format!("{}{end}{}", "(cons k ".repeat(40), ")".repeat(40));
    let (wide, open, level) = (long("nil"), long("?"), long("(lv k)"));
    let pre = "data Of (s : L ℕ) : Type 0 where\n  of : Of s\n\nkeep : {A : Type 0} → A → L ℕ → A\nkeep a s = a\n\nlv {ℓ} : ℕ → L ℕ\nlv k = nil\n\n";
    let doubling: String = (1..=17)
        .map(|n| format!("let T{n} : Type 0 = T{0} × T{0} in ", n - 1))
        .collect();
    let c = check(&format!(
        "{pre}p : (k : ℕ) → ℕ\np k = let s : L ℕ = {wide} in let t : Of {wide} = of in let (a, b) : L ℕ × Of {wide} = ({wide}, keep of {wide}) in ?\n\n\
         q : (k : ℕ) → ℕ\nq k = let s : L ℕ = {open} in ?\n\n\
         h : (k : ℕ) → ℕ\nh k = let (a, b) : L ℕ × L ℕ = keep ({wide}, {wide}) (keep {wide} {wide}) in ?\n\n\
         l : (k : ℕ) → ℕ\nl k = let s : L ℕ = {level} in ?\n\n\
         r : (k : ℕ) → ℕ\nr k = let T0 : Type 0 = ℕ in {doubling}let U : Type 0 = T17 × Of {wide} in let u : U → ℕ = λ _. k in ?\n"
    ));
    let last = |name: &str| decl(&c, name).goals.last().expect("a goal");
    let text = |name: &str| crate::report::goal_text(last(name));
    let p = text("p");
    assert!(
        p.contains("    s ≔ … : L ℕ\n    t ≔ of\n      : Of "),
        "{p}"
    );
    assert!(p.contains("    a ≔ … : L ℕ\n    b ≔ …\n      : Of "), "{p}");
    let kept = last("p").context[1].value.as_ref().expect("a value");
    assert_eq!(format!("({})", kept.glued), wide);
    let larger = crate::report::TextRoom {
        whole: crate::report::GOAL_CAP,
        elsewhere: None,
    };
    assert!(!crate::report::goal_text_in(last("p"), &larger).contains('…'));
    // (the tuple has a line, since it is too large to be written out in the lines of its parts)
    assert!(
        text("h").contains("x ≔ … : L ℕ × L ℕ  (not in scope)"),
        "{}",
        text("h")
    );
    for name in ["q", "l", "r"] {
        assert!(!text(name).contains("≔ …"), "{}", text(name));
    }
    assert!(text("r").contains("k : U → ℕ"), "{}", text("r"));
}

/// A stated type that is too wide for a line is filled over lines under the computed form, whole, and those lines paste back. One that fits a
/// line stays on it.
#[test]
fn a_wide_stated_type_is_filled_over_lines_under_the_computed_form() {
    let list = |n: usize| format!("{}nil{}", "(cons zero ".repeat(n), ")".repeat(n));
    let src = |n: usize| {
        format!(
            "abbrev Pick : L ℕ → Type 0 → Type 0\nPick s X = X\n\np : Pick {} (zero < suc zero)\np = ?\n",
            list(n)
        )
    };
    let c = check(&src(100));
    let g = &decl(&c, "p").goals[0];
    let stated = &g.goal.as_ref().expect("a type").glued;
    let (computed, lines) = (
        g.computed.as_ref().expect("computed"),
        g.stated_lines.as_ref().expect("filled"),
    );
    let room = crate::report::UNDER_A_COMPUTED_FORM;
    assert!(
        stated.len() > 600 && lines.len() > 3 && lines.iter().all(|l| l.len() <= room.width),
        "{lines:#?}"
    );
    // (the same text, but for where its lines end: one may end between two closing brackets)
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    assert_eq!(
        goal(&c, "p"),
        format!(
            "{computed}\n    (computed from:\n      {})",
            lines.join("\n      ")
        )
    );
    let c = check(&format!(
        "{}\np' :\n    {}\np' = p\n",
        src(100),
        lines.join("\n    ")
    ));
    let d = decl(&c, "p'");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    // (under a display by shape it is cut short, as before)
    let c = check(&format!(
        "{}\nq : Pick {} (Computes (seq (load zero) (test (suc zero) skip (load zero))))\nq = ?\n",
        src(1),
        list(100)
    ));
    assert!(by_shape(&c, "q").len() > 2 && decl(&c, "q").goals[0].stated_lines.is_none());
    let last = goal(&c, "q");
    let last = last.lines().last().expect("a line");
    assert!(
        last.starts_with("    (computed from: Pick (") && last.contains('…') && last.len() < 200,
        "{last}"
    );
    // (one that fits a line is not filled)
    let c = check(&src(13));
    assert_eq!(decl(&c, "p").goals[0].stated_lines, None);
    assert_eq!(goal(&c, "p").lines().count(), 1, "{}", goal(&c, "p"));
}

/// Definitions for a row of 100 conditions, `Row s hundred`. Each is `Asked s b`, which stands for `asks`, and its `b` takes thousands of steps to compute. The computed form keeps
/// `Asked` and computes `b`, so the display's steps end within the row. The normal form opens `Asked`, never looks at `b`, and is whole.
fn a_row_that_is_not_reached(asks: &str) -> String {
    format!(
        "abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

abbrev times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus m (times n m)

abbrev hundred : ℕ
hundred = times (ten zero) (ten zero)

abbrev even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

data Boxed (A : Type 0) : Type 0 where
  boxed : A → Boxed A

abbrev Asked : L ℕ → Bool → Type 0
Asked s b = {asks}

-- (`none n` gives each row a call of its own: with `zero` the rows would share their sums)
abbrev none : ℕ → ℕ
none n = zero

abbrev Row : L ℕ → ℕ → Type 0
Row s zero = ⊥
Row s (suc n) = Asked s (even (times (suc n) (times (ten zero) (ten (ten (none n)))))) × Row s n

abbrev Pick : L ℕ → Type 0 → Type 0
Pick s X = X
"
    )
}

/// A computed form that is not shown whole does not paste back. So it takes the place of neither of the goal's other forms: the stated type stands whole under it, and
/// the normal form too, and both paste back.
#[test]
fn under_a_computed_form_that_is_not_whole_the_other_forms_stand_whole() {
    use crate::report::{GOAL_CAP, TextRoom, goal_type_text_in};
    let list = |n: usize| format!("{}nil{}", "(cons zero ".repeat(n), ")".repeat(n));
    let row = a_row_that_is_not_reached("zero < len s");
    let src = |n: usize| {
        let list = list(n);
        format!("{row}\np : (s : L ℕ) → Pick {list} (Row s hundred)\np s = ?\n")
    };
    let c = check(&src(30));
    let g = &decl(&c, "p").goals[0];
    let t = g.goal.as_ref().expect("a type");
    let (stated, normal) = (&t.glued, t.normal.as_ref().expect("a normal form"));
    let computed = g.computed.as_ref().expect("computed");
    assert!(computed.contains(antt_text::show::NOT_REACHED) && !is_whole(&c, "p"));
    let (display, lines) = (by_shape(&c, "p"), g.stated_lines.as_ref().expect("filled"));
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    let last = |whole: &str| {
        format!(
            "(`…` marks what is left out, so a form that holds it does not paste back. A hole further in shows more; `antt report` has the stated and the computed type, up to {GOAL_CAP} bytes each)
    (what follows {whole} leaves nothing out)"
        )
    };
    let display = display.join("\n    ");
    let stated_in_lines = format!("(computed from:\n      {})", lines.join("\n      "));
    let unfolded = g.unfolded_lines.as_ref().expect("filled").join("\n      ");
    assert_eq!(squeezed(&unfolded), squeezed(normal));
    assert_eq!(
        goal(&c, "p"),
        format!(
            "{display}\n    {stated_in_lines}\n    (unfolded:\n      {unfolded})\n    {}",
            last("`computed from:` and `unfolded:`")
        )
    );
    let pasted = check(&format!(
        "{}\np' : (s : L ℕ) →\n    {}\np' = p\n\np'' : (s : L ℕ) → {normal}\np'' = p\n",
        src(30),
        lines.join("\n    ")
    ));
    for name in ["p'", "p''"] {
        let d = decl(&pasted, name);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    }
    // (the two together take no more than one text may: the normal form is left out first)
    let both = stated.len() + normal.len();
    assert!(display.len() + 5 < both);
    let in_room = |whole: usize| {
        let room = TextRoom {
            whole,
            ..TextRoom::default()
        };
        goal_type_text_in(g, 4, &room)
    };
    assert_eq!(in_room(both), goal(&c, "p"));
    assert_eq!(
        in_room(both - 1),
        format!(
            "{display}\n    {stated_in_lines}\n    {}",
            last("`computed from:`")
        )
    );
    // (The display's marks are told of by name. One in a form under it is told of too.)
    let mut marked = g.clone();
    let laid = marked.by_shape.as_mut().expect("a display");
    laid.in_marks.push("‹private lib.M.f›".into());
    let told = |g: &crate::report::Goal| {
        crate::report::goal_type_text(g).contains(crate::report::AN_ITEM_IN_A_MARK)
    };
    assert!(!told(&marked));
    marked.goal.as_mut().expect("a type").normal = Some("‹private lib.M.g› 0".into());
    marked.unfolded_lines = None;
    assert!(told(&marked));
    // (a stated type that fits its line stands there as it did)
    let c = check(&src(5));
    let shown = goal(&c, "p");
    assert!(
        decl(&c, "p").goals[0].stated_lines.is_none()
            && shown.contains(" (cons 0 nil))))) (Row s hundred))\n    (unfolded:\n"),
