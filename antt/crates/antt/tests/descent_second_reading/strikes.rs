// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That the test bites. A strike is a small program that the reading must not justify, read as the
//! trees' texts are: it must find a way round, which is RED as soon as antt admits the function. Most
//! run for ever as they stand. Some hand the call to another definition, and end or not by what that
//! one does with it. A few end, and are marked as cautions. Beside them stand programs that antt
//! admits and simpler readings fail on, which must descend, and programs that this reading cannot see
//! through, which must be counted and not guessed.

use std::collections::BTreeMap;

use std::path::Path;

use antt_elab::session::NoModules;
use antt_elab::span::Span;

use crate::descent::search::{Found, search};
use crate::descent::{FunctionId, Verdict, Why, groups};
use crate::read::Reader;
use crate::{Candidate, Job, Tally};

/// Declarations the strikes share.
pub const DATA: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data C : Type 0 where
  c : ℕ → C
data Ord : Type 0 where
  oz : Ord
  olim : (ℕ → Ord) → Ord
data Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  squash : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]
data Unary : Type 0 where
  end : Unary
  mk : Unary → Unary
data Boxed : Type 0 where
  mk : ℕ → Boxed
mutual
  data Tree : Type 0 where
    tn : Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest
abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
abbrev app : (ℕ → ℕ) → ℕ → ℕ
app h x = h x
";

/// The reading's verdict on every function of `DATA` followed by `functions`, by name.
pub fn verdicts(functions: &str) -> BTreeMap<String, Verdict> {
    let mut reader = Reader::new();
    let (module, _) = reader.text("", format!("{DATA}{functions}"), &mut NoModules);
    assert!(
        module.stopped.is_none() && module.unscoped.is_empty(),
        "{functions}\n{:?} {:?}",
        module.stopped,
        module.unscoped
    );
    let mut all = BTreeMap::new();
    for group in groups(&reader.prog, &module.functions) {
        for (f, verdict) in group.decide(&module.functions, &group.calls) {
            all.insert(f.of(&module.functions).spelled().to_string(), verdict);
        }
    }
    all
}

fn loops(functions: &str) {
    let said = &verdicts(functions)["f"];
    assert!(matches!(said, Verdict::Loops(_)), "{functions}\n{said:?}");
}

fn descends(functions: &str) {
    let said = &verdicts(functions)["f"];
    assert_eq!(*said, Verdict::Descends, "{functions}");
}

fn undecided(functions: &str, why: Why) {
    let said = &verdicts(functions)["f"];
    assert_eq!(*said, Verdict::Undecided(why), "{functions}");
}

#[test]
fn a_call_that_ascends_or_stays() {
    // every clause of this text holds by refl of the function that forgets its argument, and of
    // another function too
    loops("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc (suc n))\n");
    loops("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc n)\n");
    // though the result of the call is thrown away
    loops(
        "abbrev kz : ℕ → ℕ → ℕ\nkz a b = a\nabbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = kz zero (f (suc n))\n",
    );
}

#[test]
fn two_calls_that_each_descend_somewhere_and_loop_together() {
    // f (c 1) 1 → f (c 2) 0 → f (c 1) 1
    loops(
        "abbrev f : C → ℕ → ℕ\nf (c zero) n = n\nf (c (suc a)) zero = f (c a) (suc zero)\nf (c (suc a)) (suc n) = f (c (suc (suc a))) n\n",
    );
    // the same at whole arguments; every clause of it holds by refl of a function that antt admits
    loops(
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = zero\nf (suc m) zero = f m (suc zero)\nf (suc m) (suc n) = f (suc (suc m)) n\n",
    );
    loops(
        "abbrev f : ℕ → ℕ → ℕ\nf zero b = zero\nf (suc a) zero = zero\nf (suc a) (suc b) = f (suc b) (suc a)\n",
    );
}

/// A list's element does not count toward the list's size, so a part of a value that is reached
/// through it is not bounded by the whole. (The text is ill-typed. The reading knows no types, and its
/// arcs have to hold of these values too: `f (cons E t)` with `E = cons e (cons d t)` calls itself.)
const THROUGH_A_FIELD_THAT_DOES_NOT_COUNT: &str = "abbrev mutual\n  f : List ℕ → ℕ\n  f x = g x\n  g : List ℕ → ℕ\n  g nil = zero\n  g (cons nil tl) = zero\n  g (cons (cons e nil) tl) = zero\n  g (cons (cons e (cons d t)) tl) = f (cons (cons e (cons d t)) t)\n";

/// The same by an `elim` expression: `f (cons E t)` with `E = cons d t` calls `g E`, which calls it again.
const THROUGH_SUCH_A_FIELD_OF_A_CASE: &str = "abbrev mutual\n  f : List ℕ → ℕ\n  f x = elim x [ nil ↦ zero | cons a tl ↦ g a ]\n  g : List ℕ → ℕ\n  g nil = zero\n  g (cons d t) = f (cons (cons d t) t)\n";

#[test]
fn a_part_reached_through_a_field_that_does_not_count() {
    loops(THROUGH_A_FIELD_THAT_DOES_NOT_COUNT);
    loops(THROUGH_SUCH_A_FIELD_OF_A_CASE);
}

#[test]
fn the_function_passed_on_bare_or_short_of_the_argument_that_descends() {
    loops(
        "abbrev ap2 : (ℕ → ℕ → ℕ) → ℕ → ℕ\nap2 h x = h x x\nabbrev f : ℕ → ℕ → ℕ\nf zero m = m\nf (suc n) m = ap2 f n\n",
    );
    loops("abbrev f : ℕ → ℕ → ℕ\nf m zero = m\nf m (suc n) = app (f m) n\n");
    descends("abbrev f : ℕ → ℕ → ℕ\nf zero m = m\nf (suc n) m = app (f n) m\n");
}

#[test]
fn what_one_decreasing_argument_or_an_order_on_whole_arguments_does_not_justify() {
    // Ackermann
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = suc n\nf (suc m) zero = f m (suc zero)\nf (suc m) (suc n) = f m (f (suc m) n)\n",
    );
    // the spine of argument 1 is kept while its element grows
    descends(
        "abbrev f : List ℕ → ℕ → ℕ\nf nil n = n\nf (cons a tl) zero = f tl (suc a)\nf (cons a tl) (suc n) = f (cons (suc a) tl) n\n",
    );
    // the order differs by branch
    descends(
        "abbrev f : Bool → ℕ → ℕ → ℕ\nf true zero b = b\nf true (suc a) zero = f true a (suc (suc a))\nf true (suc a) (suc b) = f true (suc a) b\nf false a zero = a\nf false zero (suc b) = f false (suc (suc b)) b\nf false (suc a) (suc b) = f false a (suc b)\n",
    );
    // descent inside a field that does not count toward its constructor's size
    descends("abbrev f : C → ℕ\nf (c zero) = zero\nf (c (suc a)) = suc (f (c a))\n");
    descends(
        "abbrev f : List ℕ → ℕ → ℕ\nf nil n = n\nf (cons a tl) zero = a\nf (cons zero tl) (suc n) = f (cons (suc (suc n)) tl) n\nf (cons (suc a) tl) (suc n) = f (cons a tl) (suc n)\n",
    );
    // two down, another argument up
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf zero b = b\nf (suc zero) b = b\nf (suc (suc a)) b = f a (suc (suc (suc b)))\n",
    );
    descends(
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc zero) = suc zero\nf (suc (suc n)) = plus (f (suc n)) (f n)\n",
    );
}

#[test]
fn what_antt_refuses_and_size_change_justifies() {
    descends("f : ℕ → ℕ → ℕ\nf zero b = b\nf (suc a) b = f b a\n");
}

#[test]
fn calls_in_elim_expressions_under_binders_and_through_let() {
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf zero = elim [ zero ↦ zero | suc m ↦ m ]\nf (suc n) = elim [ zero ↦ f n zero | suc m ↦ f n (suc (suc m)) ]\n",
    );
    descends("abbrev f : ℕ → ℕ → ℕ\nf m = elim [ zero ↦ m | suc n ↦ f (suc m) n ]\n");
    loops("abbrev f : ℕ → ℕ → ℕ\nf m = elim [ zero ↦ m | suc n ↦ f m (suc n) ]\n");
    descends(
        "abbrev f : List ℕ → ℕ → ℕ\nf nil n = n\nf (cons a tl) zero = a\nf (cons a tl) (suc n) = elim a [ zero ↦ f (cons a tl) n | suc b ↦ f (cons b tl) n ]\n",
    );
    descends("abbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ f m ]\n");
    loops("abbrev f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ f (suc m) ]\n");
    loops("abbrev f : List ℕ → ℕ\nf l = elim l [ nil ↦ zero | cons a tl ↦ f (cons a nil) ]\n");
    loops(
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = elim (suc n) [ zero ↦ zero | suc k ↦ f (suc k) ]\n",
    );
    descends("abbrev f : ℕ → ℕ → ℕ\nf n m = elim m [ zero ↦ n | suc k ↦ f k n ]\n");
    descends("abbrev f : Tr ℕ → ℕ\nf (inc n) = zero\nf (squash x y i) = f x\n");
    descends("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = let m : ℕ = n in f m\n");
    loops("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = let m : ℕ = suc n in f m\n");
    descends("abbrev f : Ord → ℕ → ℕ\nf oz m = m\nf (olim g) m = app (λ k. f (g k) (suc k)) m\n");
    loops("abbrev f : Ord → ℕ → ℕ\nf oz m = m\nf (olim g) m = app (λ k. f (olim g) k) m\n");
    loops("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = app (λ k. f k) n\n");
}

#[test]
fn arguments_by_name_left_out_and_left_open() {
    descends("abbrev f : {n : ℕ} → ℕ\nf {n = zero} = zero\nf {n = suc k} = f {n = k}\n");
    loops("abbrev f : {n : ℕ} → ℕ\nf {n = zero} = zero\nf {n = suc k} = f {n = suc k}\n");
    loops("abbrev f : {n : ℕ} → ℕ\nf {n = zero} = zero\nf {n = suc k} = f\n");
    // (an implicit argument left out where the written types show it or may decide it: [`an_implicit_argument_left_out_is_read_off_the_written_types`])
    // a section of the function: the hole left open is an argument left out
    let plus = |call: &str| {
        let text =
            format!("infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = {call}\n");
        verdicts(&text)["◌+◌"].clone()
    };
    assert_eq!(plus("app (n +◌) (suc m)"), Verdict::Descends);
    assert!(matches!(plus("app (◌+ m) n"), Verdict::Loops(_)));
    // fewer patterns than arguments
    descends("abbrev f : ℕ → ℕ → ℕ\nf zero = λ m. m\nf (suc n) = λ m. f n (suc m)\n");
    loops("abbrev f : ℕ → ℕ\nf = λ n. f n\n");
    loops("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = let g : ℕ → ℕ = f in g n\n");
}

/// An implicit argument that a call leaves out is what the written types show it to be (the header of main.rs). In each text the
/// function matches on `{n}` alone, so that the verdict hangs on what is read there.
#[test]
fn an_implicit_argument_left_out_is_read_off_the_written_types() {
    let pre = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n  pw : {n : ℕ} → Px n → Px (suc n)\n\
               abbrev down : (k : ℕ) → Px (suc k) → Px k\ndown k p = px k\n\
               abbrev same : {k : ℕ} → Px k → Px k\nsame p = p\n\
               abbrev T : ℕ → Type 0\nT k = Px k\n\
               abbrev f : {n : ℕ} → Px n → ℕ\nf {n = zero} p = zero\n";
    let with = |clause: &str| format!("{pre}{clause}\n");
    // off a constructor's declared result, at what the call writes for its field
    descends(&with("f {n = suc k} p = f (px k)"));
    loops(&with("f {n = suc k} p = f (px (suc k))"));
    loops(&with("f {n = suc k} p = f (px (suc (suc k)))"));
    // off the result type of a function's written signature, though what the function gives is not read
    descends(&with("f {n = suc k} p = f (down k p)"));
    // off the declared type of a pattern's variable: of an argument of the function (`p : Px n`, so `{n}` is the clause's own `suc k`); of a
    // constructor's field
    loops(&with("f {n = suc k} p = f p"));
    descends(&with("f {n = suc k} (pw {n = j} q) = f q"));
    // (that one descends at the explicit argument too. Here nothing does: `q` is a field of another data type's constructor, declared at
    // `Px j`, and `j` has nothing to do with `suc k`. Were the field's type not read, this would be undecided)
    let beside = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\ndata Wr : Type 0 where\n  wr : (j : ℕ) → Px j → Wr\n\
                  abbrev f : {n : ℕ} → Px n → Wr → ℕ\nf {n = zero} p x = zero\nf {n = suc k} p (wr j q) = f q (wr j q)\n";
    loops(beside);
    // Which of two constructors of one name is meant: in a term, by the data type at which the function called declares the argument; in a
    // pattern, by the data type matched. Read by the other one's declaration, each of these would descend.
    let two_of_one_name = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\ndata Qx : ℕ → Type 0 where\n  px : (n : ℕ) → Qx (suc n)\n";
    loops(&format!(
        "{two_of_one_name}abbrev f : {{n : ℕ}} → Qx n → ℕ\nf {{n = zero}} p = zero\nf {{n = suc k}} p = f (px k)\n"
    ));
    descends(&format!(
        "{two_of_one_name}abbrev f : {{n : ℕ}} → Px n → ℕ\nf {{n = zero}} p = zero\nf {{n = suc k}} p = f (px k)\n"
    ));
    let in_a_pattern = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\
                        data Hx : ℕ → Type 0 where\n  hw : (j : ℕ) → Px (suc j) → Hx (suc j)\n\
                        data Gx : ℕ → Type 0 where\n  hw : (j : ℕ) → Px j → Gx j\n\
                        abbrev f : {n : ℕ} → Px n → Hx n → ℕ\nf {n = zero} p x = zero\nf {n = suc k} p (hw j q) = f q (hw j q)\n";
    loops(in_a_pattern);
    // a function of a `where` block, by its own signature
    descends(&with(
        "f {n = suc k} p = f (g k)\n  where\n  g : (j : ℕ) → Px j\n  g j = px j",
    ));
    // an argument written `_` likewise
    let explicit = |clause: &str| {
        let taken = pre.replace(
            "abbrev f : {n : ℕ} → Px n → ℕ\nf {n = zero} p",
            "abbrev f : (n : ℕ) → Px n → ℕ\nf zero p",
        );
        format!("{taken}{clause}\n")
    };
    descends(&explicit("f (suc k) p = f _ (px k)"));
    loops(&explicit("f (suc k) p = f _ (px (suc k))"));
    undecided(&explicit("f (suc k) p = f _ (same p)"), Why::Blank);
    // NOT SHOWN, and so not read. The constructor's index hangs on an implicit field that the term leaves out;
    undecided(
        &with("f {n = suc k} (pw q) = f (pw q)"),
        Why::ImplicitLeftOut,
    );
    // the function's result type hangs on an implicit argument that the term leaves out;
    undecided(&with("f {n = suc k} p = f (same p)"), Why::Conversion);
    // the field's type hangs on an implicit field for which the pattern writes nothing
    // (the index equations make it `k`, and the field is smaller than the pattern besides: it descends by that)
    descends(&with("f {n = suc k} (pw q) = f q"));
    // the function called declares the argument at a definition applied, which is not unfolded
    let at_a_definition = pre.replace(
        "abbrev f : {n : ℕ} → Px n → ℕ",
        "abbrev f : {n : ℕ} → T n → ℕ",
    );
    undecided(
        &format!("{at_a_definition}f {{n = suc k}} p = f (px k)\n"),
        Why::ImplicitLeftOut,
    );
    // or at the data type with more than the bare name there
    let at_a_successor = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\
                          abbrev f : {n : ℕ} → Px (suc n) → ℕ\nf {n = zero} p = zero\nf {n = suc k} p = f (px (suc k))\n";
    undecided(at_a_successor, Why::ImplicitLeftOut);
    // The function's name alone. The explicit argument that it does not write stands in the type of the call itself, which so names `n`.
    let the_name_alone = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\
                          abbrev at : {k : ℕ} → (Px k → ℕ) → Px k → ℕ\nat g q = g q\n\
                          abbrev f : {n : ℕ} → Px n → ℕ\nf {n = zero} p = zero\nf {n = suc k} p = at f (px k)\n";
    undecided(the_name_alone, Why::ImplicitLeftOut);
}

#[test]
fn two_implicit_arguments_of_one_name() {
    // The call gives the first `n`, which stands before `ys`; the second is `suc b` again, as the type of `vcons {n = b} y ys` shows, and
    // the call is made for ever. The pattern `{n = suc b}` is at the second.
    let sig = "abbrev f : {n : ℕ} → Vec ℕ n → {n : ℕ} → Vec ℕ n → ℕ\n";
    loops(&format!(
        "{sig}f {{n = a}} v {{n = zero}} w = zero\nf {{n = a}} v {{n = suc b}} (vcons y ys) = f {{n = b}} ys (vcons {{n = b}} y ys)\n"
    ));
    loops(&format!(
        "{sig}f v {{n = zero}} w = zero\nf v {{n = suc b}} (vcons y ys) = f {{n = b}} ys (vcons {{n = b}} y ys)\n"
    ));
    // (where the term leaves `vcons`'s own implicit field out, the written types do not show the second `n`, and antt works it out)
    undecided(
        &format!(
            "{sig}f v {{n = zero}} w = zero\nf v {{n = suc b}} (vcons y ys) = f {{n = b}} ys (vcons y ys)\n"
        ),
        Why::ImplicitLeftOut,
    );
    // given where the second stands, it descends, and by that alone (antt refuses the signature, whose
    // implicits nothing determines)
    descends(
        "abbrev f : {n : ℕ} → ℕ → {n : ℕ} → ℕ → ℕ\nf v {n = zero} k = zero\nf v {n = suc b} k = f v {n = b} (suc k)\n",
    );
    // Between the same two explicit arguments, `{n = …}` alone is the first `n` and `{m = …} {n = …}` the
    // second: neither is laid against anything. The pattern at the first and the call at the second;
    let sig = "abbrev f : {n : ℕ} → {m : ℕ} → {n : ℕ} → ℕ → ℕ\n";
    let apart = Why::ImplicitNotToldApart;
    undecided(
        &format!(
            "{sig}f {{n = zero}} x = zero\nf {{n = suc b}} {{m = k}} x = f {{m = k}} {{n = b}} x\n"
        ),
        apart,
    );
    // a constructor at the first that would seem to clash with the pattern at the second;
    undecided(
        &format!(
            "{sig}f {{m = k}} {{n = zero}} x = f {{n = suc zero}} x\nf {{m = k}} {{n = suc b}} x = zero\n"
        ),
        apart,
    );
    // the same of a constructor's fields;
    undecided(
        "data D : Type 0 where\n  d : {n : ℕ} → {m : ℕ} → {n : ℕ} → ℕ → D\nabbrev f : D → ℕ\nf (d {m = k} {n = zero} x) = zero\nf (d {m = k} {n = suc b} x) = f (d {n = b} x)\n",
        apart,
    );
    // and one that ends, both being at the second.
    undecided(
        &format!(
            "{sig}f {{m = k}} {{n = zero}} x = zero\nf {{m = k}} {{n = suc b}} x = f {{m = k}} {{n = b}} x\n"
        ),
        apart,
    );
}

#[test]
fn a_blank_at_the_place_of_a_proof() {
    // A call may write `_` where the signature has `[φ]`, and a pattern never does: here the call's `y`
    // is the argument matched by `x`, and `suc y` the same again. From such a `_` on nothing is laid.
    undecided(
        "abbrev f : (φ : 𝔽) → [ φ ] → ℕ → ℕ → ℕ\nf φ x zero = zero\nf φ x (suc y) = f φ _ y (suc y)\n",
        Why::Blank,
    );
    // the same with the `_` in an operator's hole
    let operator = "infixl 6 ◌⊕◌\nabbrev ◌⊕◌ : (φ : 𝔽) → [ φ ] → ℕ → ℕ → ℕ\n(φ ⊕ x) zero = zero\n(φ ⊕ x) (suc y) = (φ ⊕ _) y (suc y)\n";
    assert_eq!(verdicts(operator)["◌⊕◌"], Verdict::Undecided(Why::Blank));
    // where no `[φ]` stands, a `_` is an argument like another
    descends("abbrev f : ℕ → ℕ → ℕ\nf x zero = zero\nf x (suc y) = f _ y\n");
}

#[test]
fn functions_as_fields_and_as_arguments() {
    // A caution: this one ends. An argument that is a function would bound what it is applied to as
    // a field that counts does; the reading says so of fields only.
    loops("abbrev f : (ℕ → Ord) → Ord → ℕ\nf g oz = zero\nf g (olim h) = f h (g zero)\n");
    loops("abbrev f : Ord → (Ord → Ord) → ℕ\nf oz h = zero\nf (olim g) h = f (h (g zero)) h\n");
    undecided(
        "abbrev f : Ord → ℕ\nf oz = zero\nf (olim g) = f (olim (λ k. g k))\n",
        Why::OtherTerm,
    );
}

#[test]
fn tuples() {
    descends(
        "abbrev f : ℕ × ℕ → ℕ\nf (zero , b) = b\nf (suc a , b) = let (p , q) = (a , suc b) in f (p , q)\n",
    );
    loops(
        "abbrev f : ℕ × ℕ → ℕ\nf (zero , b) = b\nf (suc a , b) = let (p , q) = (suc a , b) in f (p , q)\n",
    );
    loops(
        "abbrev f : ℕ × ℕ → ℕ\nf (zero , zero) = zero\nf (zero , suc b) = f (suc b , b)\nf (suc a , b) = f (a , suc b)\n",
    );
}

#[test]
fn a_hypothesis_of_an_elim_taken_apart_is_a_call() {
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf m = elim [ zero ↦ m | suc (n → h) ↦ plus h (f (suc m) n) ]\n",
    );
    // by the hypothesis to argument 2 one smaller, and from there back up
    loops("abbrev f : ℕ → ℕ → ℕ\nf m = elim [ zero ↦ f m (suc zero) | suc (n → h) ↦ h ]\n");
    // it keeps the arguments before the one matched: Ackermann by eliminators alone, and half by clauses
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf = elim [ zero ↦ λ m. suc m | suc (n → h) ↦ elim [ zero ↦ h (suc zero) | suc (m → k) ↦ h k ] ]\n",
    );
    descends(
        "abbrev f : ℕ → ℕ → ℕ\nf zero = λ m. m\nf (suc n) = elim [ zero ↦ f n (suc zero) | suc (m → h) ↦ suc h ]\n",
    );
    // At an indexed data type an earlier argument may be the index, which the hypothesis does not
    // keep. Here the index rises: f (suc n) d0 calls f n (ds d0), whose hypothesis is f (suc n) d0.
    undecided(
        "data D : ℕ → Type 0 where\n  d0 : {n : ℕ} → D n\n  ds : {n : ℕ} → D (suc n) → D n\nabbrev f : (n : ℕ) → D n → ℕ\nf zero = elim [ d0 ↦ zero | ds (x → h) ↦ h ]\nf (suc n) = elim [ d0 ↦ f n (ds d0) | ds (x → h) ↦ h ]\n",
        Why::HypothesisAtAnIndexedType,
    );
    // … and so where the constructor's name is shared and only one of the data types is indexed
    undecided(
