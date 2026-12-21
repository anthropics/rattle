// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a match on an indexed data type makes equal: that the reading sees it, and sees no more than is
//! there. Three kinds of program that descend by it alone: by two places made EQUAL; by a place made equal
//! to a constructor form that holds another, which is then BELOW it; by two places made equal to forms that
//! are built ALIKE. Beside them a red team: programs that do not descend, each of which some careless
//! version of the notion would pass. In most of them a function `g` that makes a value of the family at any
//! indices is handed in, so that the call can enter its own clause again: what `g` gives is any value.

use antt_elab::session::NoModules;

use crate::descent::search::{Found, search};
use crate::descent::{FunctionId, Verdict, Why, groups, groups_as_written};
use crate::read::Reader;
use crate::strikes::DATA;

/// The families, after [`crate::strikes`]'s declarations.
const FAMILIES: &str = "
data R : ℕ → ℕ → Type 0 where
  r : {n : ℕ} → R (suc n) (suc n)
  r2 : {n m : ℕ} → R n m
data E : ℕ → ℕ → Type 0 where
  e : {n : ℕ} → E n n
data Q (a : ℕ) : ℕ → Type 0 where
  q : Q a a
  qs : Q a (suc a)
data Up : ℕ → ℕ → Type 0 where
  up : {n : ℕ} → Up n (suc n)
  up2 : {n : ℕ} → Up (suc n) (suc (suc n))
data Two : ℕ → ℕ → Type 0 where
  two : {n m : ℕ} → Two (suc n) (suc m)
data ByValue : ℕ → ℕ → Type 0 where
  same : (n m : ℕ) → ByValue (plus n m) (plus n m)
  turned : (n m : ℕ) → ByValue (suc (plus n m)) (suc (plus m n))
  grown : (n m : ℕ) → ByValue (plus n m) (plus n (suc m))
data T : ℕ × ℕ → Type 0 where
  t : {n : ℕ} → T (suc n , suc n)
data EO : Ord → Ord → Type 0 where
  eo : {a : Ord} → EO a a
data EK : Ord → (ℕ → Ord) → Type 0 where
  ek : {h : ℕ → Ord} → EK (olim h) h
data EL : List ℕ → List ℕ → Type 0 where
  el : {a : ℕ} → {l : List ℕ} → EL (cons a l) (cons (suc a) l)
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data A : Type 0 where
  oo : A
  ss : A → A
data B : Type 0 where
  oo : B
  ss : B → B
data RA : A → A → Type 0 where
  ra : {n : A} → RA (ss n) (ss n)
  ra2 : {n m : A} → RA n m
data OnTr : Tr ℕ → Tr ℕ → Type 0 where
  ot : {s : Tr ℕ} → OnTr s s
data Bin : Type 0 where
  leaf : Bin
  node : Bin → Bin → Bin
data EB : Bin → Bin → Type 0 where
  eb : {a b d : Bin} → EB (node a b) (node a d)
data EM : Boxed → Boxed → Type 0 where
  em : {n : ℕ} → EM (mk n) (mk n)
mod _ (m : ℕ) where
  data InBlock : ℕ → Type 0 where
    ib : InBlock m
  data InBlock2 : ℕ → ℕ → Type 0 where
    ib2 : {n : ℕ} → InBlock2 n n
abbrev Rel : ℕ → ℕ → Type 0
Rel a b = R a b
abbrev Turned : ℕ → ℕ → Type 0
Turned a b = Up b a
abbrev ByCases : ℕ → ℕ → Type 0
ByCases zero b = R zero b
ByCases (suc a) b = R (suc a) b
";

/// The verdict on the function `name` of `functions`; `refined`: with what the index equations give.
fn read(functions: &str, name: &str, refined: bool) -> Verdict {
    let mut reader = Reader::new();
    let text = format!("{DATA}{FAMILIES}{functions}");
    let (module, _) = reader.text("", text, &mut NoModules);
    assert!(
        module.stopped.is_none() && module.unscoped.is_empty(),
        "{functions}\n{:?} {:?}",
        module.stopped,
        module.unscoped
    );
    let groups = match refined {
        true => groups(&reader.prog, &module.functions),
        false => groups_as_written(&reader.prog, &module.functions),
    };
    let mut all = groups.iter().flat_map(|group| {
        let verdicts = group.decide(&module.functions, &group.calls);
        // where the reading says that all of a group descends, no small values may lead back to themselves
        let fine = |v: &Verdict| matches!(v, Verdict::Descends | Verdict::NoCalls);
        if refined
            && verdicts.values().all(fine)
            && let Found::WayRound(way) = search(group, &group.calls)
        {
            panic!(
                "the reading says that this descends, and the search found a way round\n{functions}\n{way}"
            );
        }
        verdicts
    });
    let said = all.find(|(f, _)| f.of(&module.functions).spelled() == name);
    said.expect("the function is read").1
}

fn said(functions: &str, name: &str) -> Verdict {
    read(functions, name, true)
}

/// It descends, and by what the index equations give alone: without them there is a way round.
fn descends(functions: &str) {
    assert_eq!(said(functions, "f"), Verdict::Descends, "{functions}");
    let without = read(functions, "f", false);
    assert!(
        matches!(without, Verdict::Loops(_)),
        "without the index equations this should loop, and the reading says {without:?}\n{functions}"
    );
}

/// A control: it descends without them too.
fn descends_anyway(functions: &str) {
    assert_eq!(said(functions, "f"), Verdict::Descends, "{functions}");
    assert_eq!(
        read(functions, "f", false),
        Verdict::Descends,
        "{functions}"
    );
}

fn loops(functions: &str) {
    let said = said(functions, "f");
    assert!(matches!(said, Verdict::Loops(_)), "{functions}\n{said:?}");
}

/// No value reaches the clause that calls, so either verdict would be sound. What is held is the header's
/// word that such a point is read as it is written: it loops with the equations as it does without them.
fn loops_as_written(functions: &str) {
    let both = (said(functions, "f"), read(functions, "f", false));
    assert!(
        matches!(both, (Verdict::Loops(_), Verdict::Loops(_))),
        "with the index equations, then without them: {both:?}\n{functions}"
    );
}

fn undecided(functions: &str) {
    let expected = Verdict::Undecided(Why::IndicesNotRead);
    assert_eq!(said(functions, "f"), expected, "{functions}");
}

/// `f g v w x` over the family `family`, with two clauses that make no call and then `last`.
fn over(family: &str, last: &str) -> String {
    // (R's other constructor wants a clause, unless `last` has one for it)
    let other = match family == "R" && !["r2", ") x =", "elim"].iter().any(|w| last.contains(w)) {
        true => "f g (suc u) (suc w) r2 = zero\n",
        false => "",
    };
    format!(
        "abbrev f : ((a b : ℕ) → {family} a b) → (v w : ℕ) → {family} v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\n{last}\n{other}"
    )
}

// ------------------------------------------------------------------------------ equal

#[test]
fn two_names_for_one_thing() {
    // a known fault, with a call that can enter its own clause again
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g u (suc w) (g u (suc w))",
    ));
    descends(&over(
        "R",
        "f g (suc u) (suc w) r = f g w (suc w) (g w (suc w))",
    ));
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g w (suc u) (g w (suc u))",
    ));
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g u (suc u) (g u (suc u))",
    ));
    descends(&over(
        "E",
        "f g (suc u) (suc w) e = f g w (suc w) (g w (suc w))",
    ));
    // the constructor's own field, named
    descends(&over(
        "R",
        "f g (suc u) (suc w) (r {n = k}) = f g k (suc w) (g k (suc w))",
    ));
    descends(&over(
        "E",
        "f g (suc u) (suc w) (e {n = suc k}) = f g k (suc w) (g k (suc w))",
    ));
    // the other way about: argument 2 descends, by argument 1's name
    descends(&over(
        "R",
        "f g (suc u) (suc w) r = f g (suc u) u (g (suc u) u)",
    ));
}

#[test]
fn a_parameter_is_put_in_and_an_index_is_equated() {
    descends(
        "abbrev f : ((a b : ℕ) → Id ℕ a b) → (v w : ℕ) → Id ℕ v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) refl = f g w (suc w) (g w (suc w))\n",
    );
    descends(
        "abbrev f : ((a b : ℕ) → Q a b) → (v w : ℕ) → Q v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) q = f g w (suc w) (g w (suc w))\nf g (suc u) (suc w) qs = zero\n",
    );
}

#[test]
fn arguments_by_name_and_left_out() {
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → {v : ℕ} → (w : ℕ) → R v w → ℕ\nf g zero x = zero\nf g {v = zero} (suc w) x = zero\nf g {v = suc u} (suc w) r = f g {v = w} (suc w) (g w (suc w))\nf g {v = suc u} (suc w) r2 = zero\n",
    );
    // the index that joins the two is an argument for which no pattern is written
    descends(
        "abbrev f : ((a b : ℕ) → E a b) → {i : ℕ} → (v w : ℕ) → E v i → E w i → ℕ\nf g zero w x y = zero\nf g (suc u) zero x y = zero\nf g (suc u) (suc w) e e = f g w (suc w) (g w (suc w)) (g (suc w) (suc w))\n",
    );
}

#[test]
fn patterns_beneath_patterns() {
    // the length of the tail is a field that does not count; the equations make it argument 1's part
    descends(
        "abbrev f : ((a : ℕ) → Vec ℕ a) → (v : ℕ) → Vec ℕ v → ℕ\nf g zero xs = zero\nf g (suc u) (vcons {n = k} x xs) = f g k (g k)\n",
    );
    descends(
        "abbrev f : ((a : ℕ) → Vec ℕ a) → (v : ℕ) → Vec ℕ v → ℕ\nf g zero xs = zero\nf g (suc zero) xs = zero\nf g (suc (suc u)) (vcons x (vcons {n = k} y ys)) = f g (suc k) (g (suc k))\n",
    );
}

#[test]
fn the_cases_of_a_body_elim_are_points() {
    descends(&over(
        "R",
        "f g (suc u) (suc w) = elim [ r ↦ f g w (suc w) (g w (suc w)) | r2 ↦ zero ]",
    ));
    // the equation is the case's own
    loops(&over(
        "R",
        "f g (suc u) (suc w) = elim [ r ↦ zero | r2 ↦ f g w (suc w) (g w (suc w)) ]",
    ));
}

#[test]
fn tuples() {
    descends(
        "abbrev f : ((p : ℕ × ℕ) → T p) → (p : ℕ × ℕ) → T p → ℕ\nf g (v , zero) x = zero\nf g (zero , suc w) x = zero\nf g (suc u , suc w) t = f g (w , suc w) (g (w , suc w))\n",
    );
    // a component's type speaks of the components before it
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → (v : ℕ) × (w : ℕ) × R v w → ℕ\nf g (v , zero , x) = zero\nf g (zero , suc w , x) = zero\nf g (suc u , suc w , r2) = zero\nf g (suc u , suc w , r) = f g (w , suc w , g w (suc w))\n",
    );
}

#[test]
fn functions_declared_together_and_in_a_where_block() {
    let block = |first: &str, second: &str| {
        format!(
            "abbrev mutual\n  f : ((a b : ℕ) → R a b) → (v w : ℕ) → R v w → ℕ\n  f g v zero x = zero\n  f g zero (suc w) x = zero\n  f g (suc u) (suc w) r2 = zero\n  f g (suc u) (suc w) r = {first}\n  k : ((a b : ℕ) → R a b) → (v w : ℕ) → R v w → ℕ\n  k g v zero x = zero\n  k g zero (suc w) x = zero\n  k g (suc u) (suc w) {second}\n"
        )
    };
    descends(&block(
        "k g (suc w) (suc w) (g (suc w) (suc w))",
        "r = f g w (suc w) (g w (suc w))\n  k g (suc u) (suc w) r2 = zero",
    ));
    // (the second function needs no equation of its own here: the first hands it one value twice)
    descends(&block(
        "k g (suc w) (suc w) (g (suc w) (suc w))",
        "x = f g w (suc w) (g w (suc w))",
    ));
    // What the one's match makes equal is not so in the other: f (suc n) (suc n) calls k (suc n) (suc (suc n)),
    // which calls f (suc n) (suc n).
    loops(&block(
        "k g (suc u) (suc (suc w)) (g (suc u) (suc (suc w)))",
        "x = f g w w (g w w)",
    ));
    let inside = |call: &str| {
        let text = format!(
            "abbrev top : ((a b : ℕ) → R a b) → ℕ → ℕ\ntop g n = f n n (g n n)\n  where\n  f : (v w : ℕ) → R v w → ℕ\n  f v zero x = zero\n  f zero (suc w) x = zero\n  f (suc u) (suc w) r2 = zero\n  f (suc u) (suc w) r = {call}\n"
        );
        said(&text, "f")
    };
    assert_eq!(inside("f w (suc w) (g w (suc w))"), Verdict::Descends);
    assert!(matches!(
        inside("f (suc w) (suc w) (g (suc w) (suc w))"),
        Verdict::Loops(_)
    ));
}

#[test]
fn fields_that_are_functions() {
