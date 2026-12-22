








                    Verdict::Descends => Expect::Descends,
                    Verdict::Loops(_) => Expect::Loops,
                    Verdict::NoCalls => Expect::NoCalls,
                    Verdict::Undecided(why) => Expect::Undecided(why),
                let verdict = match verdict {
                said.push((f.of(&module.functions).spelled().to_string(), verdict));
                };
            .collect();
            .map(|(name, ..)| (name.clone(), Expect::NotScoped))
            assert_eq!(found, Some(*expected), "{}: {name}", t.name);
            for (f, verdict) in group.decide(&module.functions, &group.calls) {
            let found = said.iter().find(|(n, _)| n == name).map(|(_, v)| *v);
            }
        assert!(module.stopped.is_none(), "{}: {:?}", t.name, module.stopped);
        expect: &[("a", Expect::Descends), ("b", Expect::Descends)],
        expect: &[("a", Expect::NotScoped)],
        expect: &[("f", Expect::Descends), ("g", Expect::Loops)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Descends)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::Loops)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::NotScoped)],
        expect: &[("f", Expect::Undecided(Why::Conversion))],
        expect: &[("f", Expect::Undecided(Why::Conversion))],
        expect: &[("f", Expect::Undecided(Why::OtherTerm))],
        expect: &[("g", Expect::Descends)],
        expect: &[("g", Expect::Descends)],
        expect: &[("g", Expect::Loops)],
        expect: &[("g", Expect::NotScoped)],
        expect: &[("len", Expect::NotScoped)],
        expect: &[("size", Expect::NotScoped)],
        for (name, expected) in t.expect {
        for group in groups(&reader.prog, &module.functions) {
        let (module, _) = reader.text("", format!("{PRELUDE}{lists}{}", t.text), &mut NoModules);
        let lists = if t.lists { LISTS } else { "" };
        let mut reader = Reader::new();
        let mut said: Vec<(String, Expect)> = (module.unscoped.iter())
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: false,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        lists: true,
        name: "a30-trivial-helper-loop",
        name: "a31-helper-larger-arg",
        name: "a32-helper-param-call",
        name: "a33-helper-returns-f",
        name: "a34-helper-f-under-lambda",
        name: "a35-helper-f-as-value",
        name: "a36-helper-second-arg-decreases",
        name: "a37-mutual-helpers-pingpong",
        name: "a38-mutual-same-size",
        name: "c01-helper-shadows-field-name",
        name: "c02-helper-var-shadows",
        name: "c03-lambda-shadows",
        name: "c04-let-shadows",
        name: "c05-let-alias-ok",
        name: "c06-helper-let-shadow",
        name: "c07-elim-case-shadows",
        name: "c08-helper-elim-case-shadows",
        name: "c09-call-on-defined-equal",
        name: "c10-call-whole-pattern-via-pred",
        name: "c11-helper-own-rec-and-f",
        name: "c12-nested-helper-shadow-two-deep",
        name: "c13-tree-swap-names",
        name: "c14-helper-implicit-shadow",
        name: "v01-swap-two-deep",
        name: "v02-vary-one-deep",
        name: "v03-vary-whole-size",
        name: "v04-elim-bound-subterm",
        name: "v05-vary-in-helper",
        name: "v06-vary-helper-own-var-whole",
        name: "v07-one-deep-vary-same-level",
        name: "v08-one-deep-vary-same-level-helper",
        name: "v09-nat-pair-lex",
        name: "v10-nat-pair-lex-helper",
        name: "v11-lex-both-ways",
        name: "v12-lex-cycle",
        name: "v13-vec-vary",
        name: "v14-tree-rotate",
        name: "v15-tree-rebuild-smaller",
        name: "v20-tuple-lex-cycle",
        name: "v21-tuple-whole-variable",
        name: "v22-tuple-swap",
        name: "v23-tuple-swap-descending-sum",
        name: "v24-projection-call",
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        text: "\
        }
        }
    /// (expected of none: every function named below calls itself or another)
    /// whether [`LISTS`] stands between [`PRELUDE`] and the text
    Descends,
    expect: &'static [(&'static str, Expect)],
    for t in TEXTS {
    ga : Bool → ℕ
    ga false = zero
    ga true = b (suc n)
    gb : Bool → ℕ
    gb false = zero
    gb true = a (suc n)
    lists: bool,
    Loops,
    name: &'static str,
    NoCalls,
    NotScoped,
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    Text {
    text: &'static str,
    Undecided(Why),
    }
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
  a (suc n) = b (suc n)
  a (suc n) = ga true where
  a : ℕ → ℕ
  a : ℕ → ℕ
  a zero = zero
  a zero = zero
  b (suc n) = a n
  b (suc n) = gb true where
  b : ℕ → ℕ
  b : ℕ → ℕ
  b zero = zero
  b zero = zero
  cons : ℕ → L → L
  go (suc j) = suc (f n (go j))
  go (suc k) = f (cons k (cons a m))
  go (suc k) = f (cons k m)
  go (suc k) = suc (f (cons k m))
  go (suc m) = f m
  go (suc m) = f m
  go (suc n) = f (suc n)
  go (suc n) = f n
  go (vcons y xs) = suc (len xs)
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ → ℕ
  go : T → T → ℕ
  go : {k : ℕ} → Vec ℕ (suc k) → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go false = f n (suc (suc m))
  go false = g n (suc (suc m))
  go false = zero
  go false = zero
  go false = zero
  go false = zero
  go false = λ x. x
  go l r = plus (size l) (size r)
  go m = f (suc n)
  go n = f n
  go true = app (λ x. f x) (suc n)
  go true = app f (suc n)
  go true = elim (suc (suc n)) [ zero ↦ zero | suc n ↦ f n ]
  go true = f
  go true = f (suc (suc n)) m
  go true = g (suc n) m
  go true = let n = suc n in f n
  go zero = f m
  go zero = f n (suc zero)
  go zero = zero
  go zero = zero
  go zero = zero
  go zero = zero
  go zero = zero
  go zero = zero
  leaf : T
  leaf : T
  leaf : T
  nil : L
  node : T → T → T
  node : T → T → T
  node : T → T → T
  suc : ℕ → ℕ
  true false : Bool
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  vnil : Vec A zero
  where
  where
  where
  where
  zero : ℕ
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
",
";
";
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[test]
-- f recurses on its first argument in clause 2's own body, the helper calls on the second
-- the helper recurses on its own argument and calls f on the clause's field; then on its own
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! checked by hand to end on every argument; of the others the test asks only that the reading does
//! not justify them. In the texts marked `NotScoped` a function of a `where` block calls the function
//! reach this reading.
//! Texts on descent (less a closed term at the end of some). Beside each function stands what this reading must say of it. Each `Descends` was
//! that the block belongs to, or one declared with it, which the scope checker refuses: they never
];
abbrev app : (ℕ → ℕ) → ℕ → ℕ
abbrev app : (ℕ → ℕ) → ℕ → ℕ
abbrev app : (ℕ → ℕ) → ℕ → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : L → ℕ
abbrev f : T → ℕ
abbrev f : T → ℕ
abbrev f : {l : ℕ} → Vec ℕ l → ℕ
abbrev f : ℕ × ℕ → ℕ
abbrev f : ℕ × ℕ → ℕ
abbrev f : ℕ × ℕ → ℕ
abbrev f : ℕ × ℕ → ℕ
abbrev f : ℕ × ℕ → ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev f : ℕ → ℕ → ℕ
abbrev f : ℕ → ℕ → ℕ
abbrev g : (ℕ × ℕ) × ℕ → ℕ
abbrev g : ℕ → ℕ → ℕ
abbrev g : ℕ → ℕ → ℕ
abbrev g : ℕ → ℕ → ℕ
abbrev g : ℕ → ℕ → ℕ
abbrev idn : ℕ → ℕ
abbrev isZero : ℕ → Bool
abbrev len : {n : ℕ} → Vec ℕ n → ℕ
abbrev mutual
abbrev mutual
abbrev plus : ℕ → ℕ → ℕ
abbrev pred : ℕ → ℕ
abbrev size : T → ℕ
app g x = g x
app g x = g x
app g x = g x
const LISTS: &str = "\
const PRELUDE: &str = "\
const TEXTS: &[Text] = &[
data Bool : Type 0 where
data L : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
data ⊥ : Type 0 where
enum Expect {
f (cons a m) = elim m [ nil ↦ a | cons d y ↦ f y ]
f (cons a m) = f (cons zero m)
f (cons a m) = go a
f (cons a nil) = a
f (cons a nil) = a
f (cons a nil) = a
f (cons a nil) = a
f (cons a nil) = a
f (cons c (cons a m)) = f (cons a (cons c m))
f (cons c (cons a m)) = f (cons zero (cons zero m))
f (cons c (cons a m)) = go (plus c a)
f (cons c (cons a m)) = go c
f (cons c (cons a m)) = suc (f (cons (plus c a) m))
f (node (node a b) r) = f (node a (node b r))
f (node (node a b) r) = plus (f (node a b)) (f (node b a))
f (node leaf r) = suc (f r)
f (node leaf r) = suc (f r)
f (suc (suc n)) = go (suc (suc (suc n))) where
f (suc a , b) = f ((a , b).0 , b)
f (suc a , b) = f (a , suc b)
f (suc a , suc b) = f (b , suc a)
f (suc a , suc b) = f (suc b , suc a)
f (suc a , zero) = a
f (suc a , zero) = a
f (suc n) (suc m) = go true where
f (suc n) = app (λ n. f n) (suc n)
f (suc n) = elim (suc (suc n)) [ zero ↦ zero | suc n ↦ f n ]
f (suc n) = f (pred (suc (suc n)))
f (suc n) = go (suc (suc n)) where
f (suc n) = go (suc n) where
f (suc n) = go n where
f (suc n) = go n where
f (suc n) = go true (suc n) where
f (suc n) = go true where
f (suc n) = go true where
f (suc n) = go true where
f (suc n) = go true where
f (suc n) = let m = n in suc (f m)
f (suc n) = let n = suc n in f n
f (suc n) = suc (f (idn n))
f (suc n) k = go k where
f (suc n) zero = f n (suc zero)
f (suc zero) = zero
f (vcons a vnil) = a
f (vcons c (vcons a m)) = suc (f (vcons (plus c a) m))
f (zero , b) = b
f (zero , b) = b
f (zero , b) = b
f (zero , suc b) = f (suc b , b)
f (zero , zero) = zero
f leaf = zero
f leaf = zero
f n = go n where
f nil = zero
f nil = zero
f nil = zero
f nil = zero
f nil = zero
f nil = zero
f nil = zero
f nil = zero
f p (suc n) = f p n
f p zero = zero
f vnil = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero = zero
f zero k = k
f zero m = m
fn the_red_teams_texts() {
g (p , suc n) = g (p , suc n)
g (p , zero) = zero
g (suc n) (suc m) = g (suc n) m
g (suc n) (suc m) = go true
g (suc n) (suc m) = plus (g (suc (suc n)) m) (g n (suc (suc m)))
g (suc n) (suc m) = plus (g (suc n) m) (g n (suc (suc m)))
g (suc n) zero = g n (suc zero)
g (suc n) zero = g n (suc zero)
g (suc n) zero = n
g (suc n) zero = n
g zero m = m
g zero m = m
g zero m = m
g zero m = m
idn x = x
isZero (suc n) = false
isZero zero = true
len (vcons x xs) = go (vcons x (vcons x xs)) where
len vnil = zero
plus (suc n) m = suc (plus n m)
plus zero m = m
pred (suc x) = x
pred zero = zero
size (node l r) = go (node l r) r where
size leaf = suc zero
struct Text {
use antt_elab::session::NoModules;
use crate::descent::{Verdict, Why, groups};
use crate::read::Reader;
}
}
}
