// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grw L t` (spec §4.13, "Rewriting by a relation"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (s, _, m) = verdict(c, n);
        assert_eq!(s, Status::Admitted, "{n}: {m}");
    }
}

/// A small logic of assertions, abstract: a preorder `⊢`, a star that is monotone in both arguments, a modality, a wand that is
/// contravariant on the left, and a quantifier.
const PRE: &str = r#"mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (upd : Pr → Pr) (wand : Pr → Pr → Pr)
    (ex : (A : Type 0) → (A → Pr) → Pr)
    (id⊢ : (P : Pr) → ent P P)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (mono∗ : (P P' Q Q' : Pr) → ent P P' → ent Q Q' → ent (sep P Q) (sep P' Q'))
    (upd-mono : (P Q : Pr) → ent P Q → ent (upd P) (upd Q))
    (wand-mono : (P P' Q Q' : Pr) → ent P' P → ent Q Q' → ent (wand P Q) (wand P' Q'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (assoc : (P Q R : Pr) → ent (sep (sep P Q) R) (sep P (sep Q R)))
    (a b c d : Pr) (ab : ent a b) (bc : ent b c) where

  infix 26 ◌⊢◌
  infixr 35 ◌∗◌
  abbrev ◌⊢◌ : Pr → Pr → Type 0
  P ⊢ Q = ent P Q

  abbrev ◌∗◌ : Pr → Pr → Pr
  P ∗ Q = sep P Q
"#;

/// A rule is applied at the root, under one congruence, under several, on either side of a star, and several rules in turn.
#[test]
fn rewrites_the_left_side() {
    let src = format!(
        "{PRE}
  root : a ⊢ b
  root = grw (via, ab) (id⊢ b)

  left : a ∗ d ⊢ b ∗ d
  left = grw (via, monoL, monoR, ab) (id⊢ (b ∗ d))

  right : d ∗ a ⊢ d ∗ b
  right = grw (via, monoL, monoR, ab) (id⊢ (d ∗ b))

  deep : d ∗ upd (a ∗ d) ⊢ d ∗ upd (b ∗ d)
  deep = grw (via, monoL, monoR, upd-mono, ab) (id⊢ (d ∗ upd (b ∗ d)))

  twice : d ∗ a ⊢ d ∗ c
  twice = grw (via, monoL, monoR, ab, bc) (id⊢ (d ∗ c))

  bare : (a ∗ d) ∗ c ⊢ b ∗ (d ∗ c)
  bare = grw (via, monoL, monoR, assoc, ab) (id⊢ (b ∗ (d ∗ c)))
"
    );
    with(&src, |c| {
        admitted(c, &["root", "left", "right", "deep", "twice", "bare"])
    });
}

/// With `mono∗` alone the part that stays gets the listed reflexivity.
#[test]
fn a_part_that_stays_gets_reflexivity() {
    let src = format!(
        "{PRE}
  both : a ∗ d ⊢ b ∗ d
  both = grw (via, id⊢, mono∗, ab) (id⊢ (b ∗ d))

  none : a ∗ d ⊢ b ∗ d
  none = grw (via, mono∗, ab) (id⊢ (b ∗ d))
"
    );
    with(&src, |c| {
        admitted(c, &["both"]);
        let (s, k, m) = verdict(c, "none");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// The mark gives the direction, and the variance says where it is sound.
#[test]
fn directions_and_variance() {
    let src = format!(
        "{PRE}
  on-the-right : d ⊢ b → d ⊢ c
  on-the-right h = grw (via, ← bc) h

  contra : wand b d ⊢ wand a d
  contra = grw (via, id⊢, wand-mono, ← ab) (id⊢ (wand a d))

  contra-right : wand b d ⊢ wand a d
  contra-right = grw (via, id⊢, wand-mono, ab) (id⊢ (wand b d))

  unsound : b ∗ d ⊢ a ∗ d
  unsound = grw (via, monoL, monoR, ← ab) (id⊢ (a ∗ d))
"
    );
    with(&src, |c| {
        admitted(c, &["on-the-right", "contra", "contra-right"]);
        let (s, k, m) = verdict(c, "unsound");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// Under a binder the instance may mention the bound variable.
#[test]
fn under_a_binder() {
    let src = format!(
        "{PRE}
  under : (A : Type 0) (F G : A → Pr) → ((x : A) → F x ⊢ G x) → ex A (λ x. F x ∗ d) ⊢ ex A (λ x. G x ∗ d)
  under A F G h = grw (via, monoL, monoR, ex-mono, h) (id⊢ (ex A (λ x. G x ∗ d)))
"
    );
    with(&src, |c| admitted(c, &["under"]));
}

/// What is refused, and what it is told.
#[test]
fn refusals() {
    for (body, kind, why) in [
        (
            "grw (via, monoL, monoR) (id⊢ (a ∗ d))",
            EK::TacticRefused,
            "needs a rule in its list",
        ),
        (
            "grw (monoL, monoR, ab) (id⊢ (a ∗ d))",
            EK::TacticRefused,
            "no transitivity of the list fits the goal",
        ),
        (
            "grw (via, ab) (id⊢ (a ∗ d))",
            EK::RewriteNoOccurrence,
            "No listed congruence goes into",
        ),
        (
            "grw (via, monoL, monoR, bc) (id⊢ (a ∗ d))",
            EK::RewriteNoOccurrence,
            "this rule rewrites nothing",
        ),
        (
            "grw (via, monoL, monoR, ← via, ab) (id⊢ (a ∗ d))",
            EK::TacticRefused,
            "is no rule: drop the",
        ),
        (
            "grw (via, monoL, monoR, a) (id⊢ (a ∗ d))",
            EK::TacticRefused,
            "ends in no relation",
        ),
    ] {
        let src = format!("{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = {body}\n");
        let why = why.to_string();
        with(&src, move |c| {
            let (s, k, m) = verdict(c, "x");
            assert_eq!((s, k), (Status::Rejected, Some(kind)), "{m}");
            assert!(m.contains(&why), "{why:?} in {m:?}");
        });
    }
}

/// The same as data, as a caller of antt's library reads it: whose call, what sort of failure, and the typed enum through the view over antt's own tactics.
#[test]
fn refusals_as_data() {
    use crate::elab::forms::grw::{Finding, NoKind, NoRule};
    use crate::elab::forms::{Failure, failure};
    use crate::matter::{Class, Matter};
    let read = |body: &str, look: fn(Class, &Finding)| {
        let src = format!("{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = {body}\n");
        with(&src, move |c| {
            let d = (c.decls.iter().find(|d| d.name == "x")).expect("a report");
            let by = (d.errors[0].message.matter())
                .and_then(Matter::by_a_tactic)
                .expect("a tactic's own finding");
            assert_eq!(by.tactic().map(|t| t.spelled()), Some("grw"));
            let Some(Failure::Grw(finding)) = failure(by) else {
                panic!("{by:?}")
            };
            look(by.class(), finding);
        });
    };
    read(
        "grw (via, monoL, monoR) (id⊢ (a ∗ d))",
        |class, finding| {
            assert_eq!(class, Class::CallIllFormed);
            assert!(matches!(finding, Finding::ListHasNoRule), "{finding:?}");
        },
    );
    read(
        "grw (via, monoL, monoR, a) (id⊢ (a ∗ d))",
        |class, finding| {
            assert_eq!(class, Class::EntryUnusable);
            let Finding::EntryIsOfNoKind { entry, why } = finding else {
                panic!("{finding:?}")
            };
            assert_eq!((entry.text(), why), (Some("a"), &NoKind::EndsInNoRelation));
        },
    );
    for (marked, what) in [
        ("via", NoRule::Transitivity),
        ("monoL", NoRule::Congruence),
        ("id⊢", NoRule::Reflexivity),
    ] {
        let src = format!(
            "{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = grw (via, id⊢, monoL, monoR, ← {marked}, ab) (id⊢ (a ∗ d))\n"
        );
        with(&src, move |c| {
            let d = (c.decls.iter().find(|d| d.name == "x")).expect("a report");
            let by = (d.errors[0].message.matter())
                .and_then(Matter::by_a_tactic)
                .expect("a tactic's own finding");
            let Some(Finding::MarkOnNoRule { entry, is }) = by.as_a() else {
                panic!("{by:?}")
            };
            // (an entry is quoted as it is written, with its mark)
            assert_eq!((entry.text(), is), (Some(&*format!("← {marked}")), &what));
        });
    }
    read("grw (via, ab) (id⊢ (a ∗ d))", |class, finding| {
        assert_eq!(class, Class::NothingFound);
        let Finding::RuleRewritesNothing {
            goal,
            rule,
            back,
            stopped_at,
            ..
        } = finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*goal.print(), rule.text(), *back),
            ("a ∗ d ⊢ a ∗ d", Some("ab"), false)
        );
        assert!(!stopped_at.is_empty());
    });
}

/// An argument's type may itself be something applied to two of the lemma's arguments, as `Pr M u` is. That is no premise, since
/// what follows depends on the argument, so it makes no congruence of a rule.
#[test]
fn a_type_applied_to_two_arguments_is_no_premise() {
    let src = "mod _ (Pr : (M : Type 0) → M → Type 0) (ent : (M : Type 0) (u : M) → Pr M u → Pr M u → Type 0)
    (sep : (M : Type 0) (u : M) → Pr M u → Pr M u → Pr M u)
    (via : (M : Type 0) (u : M) (P R Q : Pr M u) → ent M u P Q → ent M u Q R → ent M u P R)
    (assoc : (M : Type 0) (u : M) (P Q R : Pr M u) → ent M u (sep M u (sep M u P Q) R) (sep M u P (sep M u Q R)))
    (M : Type 0) (u : M) (a b c d : Pr M u) where

  x : ent M u (sep M u a (sep M u b c)) d → ent M u (sep M u (sep M u a b) c) d
  x h = grw (via, assoc) h
";
    with(src, |c| admitted(c, &["x"]));
}

/// A type that only stands for a relation applied is read as that, where the relation has a transitivity in the list. And a side
/// that is the place only once both have computed is found, if the rule has nothing left to be found.
#[test]
fn definitions_are_looked_through() {
    let src = format!(
        "{PRE}
  abbrev Leads : Pr → Pr → Pr → Type 0
  Leads P Q R = P ⊢ Q

  stands-for : Leads a b d → a ∗ d ⊢ b ∗ d
  stands-for h = grw (via, monoL, monoR, h) (id⊢ (b ∗ d))

  goal-too : a ⊢ b → Leads (a ∗ d) (b ∗ d) c
  goal-too h = grw (via, monoL, monoR, h) (id⊢ (b ∗ d))

  abbrev twice : Pr → Pr
  twice P = P ∗ P

  computes : twice a ⊢ c → d ∗ (a ∗ a) ⊢ d ∗ c
  computes h = grw (via, monoL, monoR, h) (id⊢ (d ∗ c))
"
    );
    with(&src, |c| {
        admitted(c, &["stands-for", "goal-too", "computes"])
    });
}

const CLASS: &str = "record Ord (A : Type 0) : Type 1 where
  le : A → A → Type 0

axiom B : Type 0
axiom le_b : B → B → Type 0
axiom other : B → B → Type 0
axiom f : {A : Type 0} → A → A
axiom g : {A : Type 0} → A → A
axiom Lawful : (A : Type 0) → Ord A → Type 0

instance abbrev ord_b : Ord B
ord_b = record { le = le_b }

instance axiom lawful_b : Lawful B ord_b
";

/// Lemmas of [`CLASS`], with `le` for their relation.
fn of_the_class(le: &str) -> String {
    let over = "{A : Type 0} ⦃o : Ord A⦄ ⦃l : Lawful A o⦄";
    format!(
        "{CLASS}
abbrev Le : {{A : Type 0}} ⦃o : Ord A⦄ → A → A → Type 0
Le ⦃o⦄ = o.le

axiom via : {over} (x y z : A) → {le} x y → {le} y z → {le} x z
axiom same : {over} (x : A) → {le} x x
axiom mono : {over} (x y : A) → {le} x y → {le} (g x) (g y)
axiom below : {over} (x : A) → {le} (f x) x
"
    )
}

/// An argument in `⦃ ⦄` that neither the place nor the statement wanted shows is looked up.
#[test]
fn an_instance_argument_is_looked_up() {
    let src = of_the_class("Le")
        + "
declared : (x : B) → Le (g (f x)) (g x)
declared x = grw (via, same, mono, below)

bound : (A : Type 0) ⦃o : Ord A⦄ ⦃l : Lawful A o⦄ (x : A) → Le (g (f x)) (g x)
bound A x = grw (via, same, mono, below)

none : (A : Type 0) ⦃o : Ord A⦄ (x : A) → Le (f x) x
none A x = grw (via, same, below)

written : (A : Type 0) ⦃o : Ord A⦄ (l : Lawful A o) (x : A) → Le (f x) x
written A l x = grw (via ⦃l = l⦄, same ⦃l = l⦄, below ⦃l = l⦄)
";
    with(&src, |c| {
        admitted(c, &["declared", "bound", "written"]);
        let none = c.decls.iter().find(|d| d.name == "none").expect("none");
        let said = none.errors[0].message.to_string();
        assert!(said.contains("write it in the list"), "{said}");
    });
}

/// The relation may be a field of the lemma's own argument. If that is in `⦃ ⦄` and has unfolded, the type of the sides tells it.
#[test]
fn a_relation_that_is_a_field_of_an_argument() {
    let src = of_the_class("o.le")
        + "
unfolded : (x : B) → le_b (g (f x)) (g x)
unfolded x = grw (via, same, mono, below)

another : ⦃o : Ord B⦄ (p : Ord B) ⦃l : Lawful B p⦄ (x : B) → p.le (g (f x)) (g x)
another p x = grw (via, same, mono, below)

axiom via_any : (A : Type 0) (o : Ord A) (x y z : A) → o.le x y → o.le y z → o.le x z

plain : (o : Ord B) (x y z : B) → o.le x y → o.le y z → o.le x z
plain o x y z h t = grw (via_any, h) t

no_field : (x y : B) → other x y → other (f x) y
no_field x y t = grw (via, below) t
";
    with(&src, |c| {
        admitted(c, &["unfolded", "another", "plain"]);
        let said = verdict(c, "no_field").2;
        assert!(said.contains("no transitivity of the list fits"), "{said}");
    });
}

/// The table may come from a named set, and a rule too: a set is its list.
#[test]
fn the_table_in_a_set() {
    let pre = "data Pr : Type 0 where
  atom : Pr
  sep : Pr → Pr → Pr

data ent : Pr → Pr → Type 0 where
  same : (P : Pr) → ent P P
  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R
  onL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q)

via : (P Q R : Pr) → ent P Q → ent Q R → ent P R
via P Q R h k = then P Q R h k

monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q)
monoL P P' Q h = onL P P' Q h

id⊢ : (P : Pr) → ent P P
id⊢ P = same P

ruleset table = (via, id⊢, monoL)
";
    let src = format!(
        "{pre}
x : (a b d : Pr) → ent a b → ent (sep a d) (sep b d)
x a b d h = grw (table, h) (id⊢ (sep b d))

drop : (P Q : Pr) → ent (sep P Q) (sep P Q)
drop P Q = same (sep P Q)

ruleset wrong = (via, drop)

y : (a b d : Pr) → ent a b → ent (sep a d) (sep b d)
y a b d h = grw (wrong, h) (id⊢ (sep b d))
"
    );
    let written = src.replace("grw (wrong, h)", "grw (via, drop, h)");
    assert_ne!(src, written);
    let of_the_list = with(&written, |c| verdict(c, "y"));
    with(&src, move |c| {
        admitted(c, &["x", "wrong"]);
        // (`drop` is a rule, which rewrites nothing here: so says the call, of the set as of the list)
        let (s, k, m) = verdict(c, "y");
        assert_eq!(
            (s, k.clone()),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert_eq!((s, k, m), of_the_list);
    });
}

/// While a side of the goal holds an unknown the call gives no term, and the refusal tells of the unknown.
#[test]
fn a_side_that_is_not_yet_determined() {
    let src = format!(
        "{PRE}
  ignore : {{Q : Pr}} → a ∗ d ⊢ Q → Pr
  ignore h = a

  open-right : Pr
  open-right = ignore (grw (via, monoL, monoR, ab) (id⊢ (b ∗ d)))

  nothing-there : Pr
  nothing-there = ignore (grw (via, monoL, monoR, bc) (id⊢ (b ∗ d)))
"
    );
    with(&src, |c| {
        for name in ["open-right", "nothing-there"] {
            let (s, k, m) = verdict(c, name);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{m}"
            );
        }
    });
}

/// Two congruences may reach one part, as `monoR` and `mono∗` do.
/// On a chain of 40 stars the refusal must still come within bounded steps, not some 2⁴⁰ of them.
#[test]
fn a_part_is_walked_once() {
    let chain = "d ∗ ".repeat(40) + "d";
    let src = format!(
        "{PRE}
  long : {chain} ⊢ {chain}
  long = grw (via, id⊢, monoL, monoR, mono∗, ab) (id⊢ d)
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "long");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// Equal parts are paid for once: in `x40 = sep x39 x39` the two `x39` are equal.
/// The steps must not double with each definition.
#[test]
fn equal_parts_in_nodes_of_their_own_are_walked_once() {
    let chain: String = (1..=40)
        .map(|n| {
            let m = n - 1;
            format!("  abbrev x{n} : Pr\n  x{n} = sep x{m} x{m}\n\n")
        })
        .collect();
    let src = format!(
        "{PRE}
  abbrev x0 : Pr
  x0 = d

{chain}  nothing : x40 ⊢ x40
  nothing = grw (via, id⊢, monoL, monoR, ab)
"
    );
    with(&src, |c| {
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// A value that shares its parts costs what it holds, not what it would print. The two halves of `t (suc n)` are shared, and
/// the steps must not double with each level.
/// So too with the connective behind a definition. And of equal parts the first is rewritten.
#[test]
fn a_value_that_shares_its_parts_is_not_read_back() {
    let src = format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

{PRE}
  abbrev t : ℕ → Pr
  t zero = d
  t (suc n) = sep (t n) (t n)

  abbrev u : ℕ → Pr
  u zero = d
  u (suc n) = u n ∗ u n

  abbrev w : ℕ → Pr
  w zero = a
  w (suc n) = sep (w n) (w n)

  nothing : t 40 ⊢ t 40
  nothing = grw (via, id⊢, monoL, monoR, ab)

  nothing-behind-a-definition : u 40 ⊢ u 40
  nothing-behind-a-definition = grw (via, id⊢, monoL, monoR, ab)

  the-first : w 2 ⊢ (b ∗ a) ∗ (a ∗ a)
  the-first = grw (via, id⊢, monoL, monoR, ab)
"
    );
    with(&src, |c| {
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(
            c,
            "nothing-behind-a-definition",
            EK::RewriteNoOccurrence,
            "rewrites nothing",
        );
        admitted(c, &["the-first"]);
    });
}

/// So too where the shared parts are constructors.
/// One that is not of the argument's type is still refused: `box u` is no `Box Tr`.
#[test]
fn constructors_that_share_their_parts_are_not_read_back() {
    let src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  lf : Tr
  lf2 : Tr
  nd : Tr → Tr → Tr

data U : Type 0 where
  u : U

data Box (A : Type 0) : Type 0 where
  box : A → Box A

mod _ (le : Tr → Tr → Type 0)
    (le-refl : (x : Tr) → le x x)
    (le-tr : (x y z : Tr) → le x y → le y z → le x z)
    (ndL : (x x' y : Tr) → le x x' → le (nd x y) (nd x' y))
    (ndR : (x y y' : Tr) → le y y' → le (nd x y) (nd x y'))
    (up : le lf lf2) (down : le lf2 lf) where

  abbrev tr : ℕ → Tr
  tr zero = lf
  tr (suc n) = nd (tr n) (tr n)

  the-first : le (tr 2) (nd (nd lf2 lf) (nd lf lf))
  the-first = grw (le-tr, le-refl, ndL, ndR, up)

  nothing : le (tr 40) (tr 40)
  nothing = grw (le-tr, le-refl, ndL, ndR, down)

mod _ (R : (A : Type 0) → A → A → Type 0)
    (r-refl : (A : Type 0) (x : A) → R A x x)
    (r-tr : (A : Type 0) (x y z : A) → R A x y → R A y z → R A x z)
    (only-trees : (x y : Box Tr) → R (Box Tr) x y → R (Box (Box Tr)) (box x) (box y))
    (h : R (Box U) (box u) (box u)) where

  of-another-type : R (Box (Box U)) (box (box u)) (box (box u))
  of-another-type = grw (r-tr, r-refl, only-trees, h)
";
    with(src, |c| {
        admitted(c, &["the-first"]);
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(
            c,
            "of-another-type",
            EK::RewriteNoOccurrence,
            "is not of the argument's type",
        );
    });
}

/// With no last argument, what is left of the goal is closed by a listed reflexivity, or the call is refused.
#[test]
fn with_no_last_argument() {
    let src = format!(
        "{PRE}
  closes : d ∗ a ⊢ d ∗ c
  closes = grw (via, id⊢, monoL, monoR, ab, bc)

  among-others : Pr → d ∗ a ⊢ d ∗ b
  among-others x = (grw (via, id⊢, monoL, monoR, ab))

  stops-short : d ∗ a ⊢ d ∗ c
  stops-short = grw (via, id⊢, monoL, monoR, ab)

  no-reflexivity : d ∗ a ⊢ d ∗ b
  no-reflexivity = grw (via, monoL, monoR, ab)
"
    );
    with(&src, |c| {
        admitted(c, &["closes", "among-others"]);
        for n in ["stops-short", "no-reflexivity"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!((s, k), (Status::Rejected, Some(EK::TacticRefused)), "{m}");
            assert!(m.contains("which no reflexivity of the list proves"), "{m}");
        }
    });
}

/// A premise counts as a part only if both its sides are arguments of the lemma's own.
/// One whose side is built from an argument that the match leaves open is a side condition, and is not walked.
#[test]
fn a_premise_over_an_open_argument_is_no_part() {
    let src = format!(
        "{PRE}
  odd : ((P Q X : Pr) → ent P Q → ent (sep X X) Q → ent (upd P) (upd Q)) → upd a ⊢ upd b
  odd strange = grw (via, id⊢, strange, ab)
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "odd");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

fn refused(c: &Checked, n: &str, kind: EK, says: &str) {
    let (s, k, m) = verdict(c, n);
    assert_eq!((s, k), (Status::Rejected, Some(kind)), "{n}: {m}");
    assert!(m.contains(says), "{n}: {says:?} in {m:?}");
}

/// An argument may be proposed a value of another type, as with two function types or a λ.
/// Such a value is refused, and antt does not panic.
#[test]
fn what_the_matcher_proposes_is_held_to_its_type() {
    let src = "data A : Type 0 where
  a0 : A

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (pk : (T : Type 0) → T → Pr)
    (h : (f : A → Pr) → ent (pk (A → Pr) f) (f a0))
    (c d : Pr) (k : ent d c) where

  x : ent (pk ((Pr → Pr) → Pr) (λ g. g d)) c
  x = grw (via, h) k
";
    with(src, |c| {
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// A congruence with an argument that the match leaves open, and that is no premise, does not fit: no part is walked under a
/// binder whose type holds it. One that the place shows under a binder is found.
#[test]
fn no_part_is_walked_under_an_open_argument() {
    let src = "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (A₀ B : Type 0) (a0 : A₀)
    (ex : (X : Type 0) → (X → Pr) → Pr)
    (exfun-mono : (A : Type 0) (K K' : (A → B) → Pr) → ((f : A → B) → ent (K f) (K' f))
        → ent (ex (A → B) K) (ex (A → B) K'))
    (Q : B → Pr) (later : Pr → Pr)
    (h : (P : Pr) → ent (later P) P)
    (c : Pr) where

  x : ent (ex (A₀ → B) (λ f. Q (f a0))) c → ent (ex (A₀ → B) (λ f. later (Q (f a0)))) c
  x k = grw (via, exfun-mono, h) k

  y : ((A : Type 0) (g : (A → B) → A₀ → B) (K K' : (A → B) → Pr) → ((f : A → B) → ent (K f) (K' f))
        → ent (ex (A₀ → B) (λ f. K (λ _. f a0))) (ex (A₀ → B) (λ f. K' (λ _. f a0))))
    → ent (ex (A₀ → B) (λ f. Q (f a0))) c → ent (ex (A₀ → B) (λ f. later (Q (f a0)))) c
  y mono k = grw (via, mono, h) k
";
    with(src, |c| {
        assert_eq!(verdict(c, "x").0, Status::Admitted);
        refused(c, "y", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// Lemmas declared in the call's own `mod _` block and named bare, over a relation and connectives that are abstract; one of
/// them is used under a binder.
#[test]
fn declared_lemmas_of_the_calls_own_block() {
    let src = "mod _ (Pr : Type 0) (le : Pr → Pr → Type 0) (star : Pr → Pr → Pr) (some : (A : Type 0) → (A → Pr) → Pr)
    (le-refl : (P : Pr) → le P P) (le-trans : (P Q R : Pr) → le P Q → le Q R → le P R)
    (star-l : (P P' Q : Pr) → le P P' → le (star P Q) (star P' Q))
    (some-le : (A : Type 0) (K K' : A → Pr) → ((x : A) → le (K x) (K' x)) → le (some A K) (some A K')) where

  infix 26 ◌⊢◌
  infixr 35 ◌∗◌
  ◌⊢◌ : Pr → Pr → Type 0
  P ⊢ Q = le P Q

  ◌∗◌ : Pr → Pr → Pr
  P ∗ Q = star P Q

  ex : (A : Type 0) → (A → Pr) → Pr
  ex A K = some A K

  id⊢ : (P : Pr) → P ⊢ P
  unfolding ◌⊢◌
  id⊢ P = le-refl P

  via : (P Q R : Pr) → P ⊢ Q → Q ⊢ R → P ⊢ R
  unfolding ◌⊢◌
  via P Q R h k = le-trans P Q R h k

  monoL : (P P' Q : Pr) → P ⊢ P' → P ∗ Q ⊢ P' ∗ Q
  unfolding ◌⊢◌ ◌∗◌
  monoL P P' Q h = star-l P P' Q h

  ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → K x ⊢ K' x) → ex A K ⊢ ex A K'
  unfolding ◌⊢◌ ex
  ex-mono A K K' h = some-le A K K' h

  ruleset table = (via, id⊢, monoL, ex-mono)

  sealed : (a b d : Pr) → a ⊢ b → a ∗ d ⊢ b ∗ d
  sealed a b d h = grw (table, h)

  sealed-under : (A : Type 0) (F G : A → Pr) (d : Pr) → ((x : A) → F x ⊢ G x) → ex A (λ x. F x ∗ d) ⊢ ex A (λ x. G x ∗ d)
  sealed-under A F G d h = grw (table, h)
";
    with(src, |c| admitted(c, &["sealed", "sealed-under"]));
}

/// Under a binder too a part is walked once. And a congruence whose side unfolds to its bare argument has the place itself for a
/// part, which is not entered.
#[test]
fn the_walk_ends() {
    let chain = "x ∗ ".repeat(40) + "x";
    let src = format!(
        "{PRE}
  long-under : ex Pr (λ x. {chain}) ⊢ ex Pr (λ x. {chain})
  long-under = grw (via, id⊢, monoL, monoR, mono∗, ex-mono, ab)

  abbrev wrap : Pr → Pr
  wrap P = P

  loops : ((P Q : Pr) → P ⊢ Q → wrap P ⊢ wrap Q) → a ∗ d ⊢ b ∗ d
  loops wrap-mono = grw (via, id⊢, wrap-mono, monoL, ab)
"
    );
    with(&src, |c| {
        refused(c, "long-under", EK::RewriteNoOccurrence, "rewrites nothing");
        admitted(c, &["loops"]);
    });
}

/// Variance under a binder, and turned round twice. Which of two instances is taken goes by the list's order of congruences.
#[test]
fn more_of_variance_and_order() {
    let src = format!(
        "{PRE}
  contra-under : ex Pr (λ x. wand b x) ⊢ ex Pr (λ x. wand a x)
  contra-under = grw (via, id⊢, wand-mono, ex-mono, ← ab)

  twice-round : wand (wand a d) d ⊢ wand (wand b d) d
  twice-round = grw (via, id⊢, wand-mono, ab)

  left-first : a ∗ a ⊢ b ∗ a
  left-first = grw (via, id⊢, monoL, monoR, ab)

  right-first : a ∗ a ⊢ a ∗ b
  right-first = grw (via, id⊢, monoR, monoL, ab)
"
    );
    with(&src, |c| {
        admitted(
            c,
            &["contra-under", "twice-round", "left-first", "right-first"],
        );
    });
}

/// What more is refused, and what it is told.
#[test]
fn more_refusals() {
    let src = format!(
        "{PRE}
  ignore : {{Q : Pr}} → a ∗ d ⊢ Q → Pr
  ignore h = a

  closes-open : Pr
  closes-open = ignore (grw (via, id⊢, monoL, monoR, ab))

  other-way : b ∗ d ⊢ a ∗ d
  other-way = grw (via, id⊢, monoL, monoR, ← ab)

  left-open : ((X : Pr) → a ⊢ X ∗ a) → a ⊢ d ∗ a
  left-open h = grw (via, id⊢, h)

  no-relation : Pr → Pr
  no-relation = grw (via, ab) (id⊢ a)

  under-its-own : ((G : Pr → Pr) (P Q : Pr) → P ⊢ Q → G P ⊢ G Q) → upd a ⊢ upd b
  under-its-own any = grw (via, id⊢, any, ab)

  another-relation : (bi : Pr → Pr → Type 0) → bi a b → a ⊢ b
  another-relation bi h = grw (via, id⊢, h)
"
    );
    with(&src, |c| {
        refused(
            c,
            "closes-open",
            EK::RewriteUndetermined,
            "what is left of the goal after the last rule",
        );
        refused(
            c,
            "other-way",
            EK::RewriteNoOccurrence,
            "only a lemma that runs the other way would be sound",
        );
        refused(
            c,
            "left-open",
            EK::RewriteNoOccurrence,
            "does not show all of the rule's arguments",
        );
        refused(
            c,
            "no-relation",
            EK::TacticRefused,
            "no transitivity of the list fits the goal",
        );
        refused(
            c,
            "under-its-own",
            EK::TacticRefused,
            "an argument applied or eliminated fits no place",
        );
        refused(
            c,
            "another-relation",
            EK::RewriteNoOccurrence,
            "rewrites nothing",
        );
    });
}

/// At a whole side of the goal a rule that takes no argument is used when it equals the side by computation.
#[test]
fn a_whole_side_by_conversion() {
    let src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (emp : Pr)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R) (a c : Pr) where

  abbrev copies : ℕ → Pr
  copies zero = emp
  copies (suc n) = sep a (copies n)

  abbrev pick : ℕ → Pr → Pr → Pr
  pick zero P Q = P
  pick (suc n) P Q = Q

  x : ent (pick (suc zero) c (copies (suc zero))) c → ent (sep a emp) c
  x h = grw (via, h) (via c c c (via c c c ?p ?q) ?r)
";
    // (only that the rule is found: what is left is holes)
    with(src, |c| {
        let (_, k, m) = verdict(c, "x");
        assert_ne!(k, Some(EK::RewriteNoOccurrence), "{m}");
    });
}

/// A congruence may carry a proof under an operation that is a field of an argument of its own.
#[test]
fn under_a_field_of_a_law_record() {
    let src = "record Mag (A : Type 0) : Type 0 where
  op : A → A → A

mod _ (A : Type 0) (le : A → A → Type 0) (M : Mag A)
    (le-refl : (x : A) → le x x) (le-trans : (x y z : A) → le x y → le y z → le x z)
    (op-le : (N : Mag A) (x y z : A) → le x y → le (N.op x z) (N.op y z))
    (a b c : A) (ab : le a b) where

  x : le (M.op a c) (M.op b c)
  x = grw (le-trans, le-refl, op-le, ab)
";
    with(src, |c| admitted(c, &["x"]));
}

/// An entry stands at the head of an application: a constructor by itself is refused.
#[test]
fn a_constructor_is_no_entry() {
    let src = "data Pr : Type 0 where
  atom : Pr

data ent : Pr → Pr → Type 0 where
  same : (P : Pr) → ent P P
  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R

x : (a b : Pr) → ent a b → ent a b
x a b h = grw (then, h) (same b)
";
    with(src, |c| {
        refused(c, "x", EK::TacticRefused, "Declare a lemma for it")
    });
}

/// A written entry may have implicit arguments, which its own elaboration settles.
#[test]
fn an_entry_with_implicit_arguments() {
    let src = format!(
        "{PRE}
  pass : {{P Q : Pr}} → P ⊢ Q → P ⊢ Q
  pass h = h

  solved : d ∗ a ⊢ d ∗ c
  solved = grw (via, id⊢, monoL, monoR, pass ab, pass bc)
"
    );
    with(&src, |c| admitted(c, &["solved"]));
}

/// A relation may have sides of two types. What a place becomes must be of the place's type:
/// here `d0.fst` would be a projection from no record.
#[test]
fn what_a_place_becomes_is_held_to_its_type() {
    let src = "record Two (A : Type 0) : Type 0 where
  fst : A
  snd : A

data D : Type 0 where
  d0 : D

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (le : Two Pr → Two Pr → Type 0) (het : Two Pr → D → Type 0)
    (fst-mono : (p q : Two Pr) → le p q → ent p.fst q.fst)
    (t0 : Two Pr) (h : het t0 d0) (c : Pr) (k : ent t0.fst c) where

  x : ent t0.fst c
  x = grw (via, fst-mono, h) k
";
    with(src, |c| {
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// A side that is a constructor applied is rewritten like any other.
#[test]
fn a_side_that_is_a_constructor_applied() {
    let src = "data N : Type 0 where
  z : N
  s : N → N

mod _ (le : N → N → Type 0) (tr : (a b c : N) → le a b → le b c → le a c)
    (s-le : (a b : N) → le a b → le (s a) (s b))
    (h : le (s z) z) (k : le z z) (k' : le (s z) z) where

  x : le (s z) z
  x = grw (tr, h) k

  y : le (s (s z)) z
  y = grw (tr, s-le, h) k'
";
    with(src, |c| admitted(c, &["x", "y"]));
}

/// Guards against a panic. `P'' : F P'` has a type that depends on what the first part becomes.
/// The congruence is not used there, and antt does not panic.
#[test]
fn an_argument_whose_type_depends_on_what_a_part_becomes() {
    let src = "data N : Type 0 where
  n0 : N

data Pr : Type 0 where
  pa : Pr
  pb : Pr
  wrapL : Pr → Pr

data ent : Pr → Pr → Type 0 where
  ax : (x y : Pr) → ent x y

abbrev F : Pr → Type 0
F pa = Pr
F pb = N → Pr
F (wrapL p) = Pr

abbrev g : (X : Pr) → F X → Pr
g pa y = y
g pb y = y n0
g (wrapL p) y = y

abbrev R2 : (X : Pr) → F X → Type 0
R2 pa y = ent y y
R2 pb y = ent (y n0) (y n0)
R2 (wrapL p) y = ent y y

via : (P Q R : Pr) → ent P Q → ent Q R → ent P R
via P Q R p q = ax P R

C : (P P' : Pr) (P'' : F P') → ent P P' → R2 P' P'' → ent (wrapL P) (g P' P'')
C P P' P'' p q = ax (wrapL P) (g P' P'')

h : ent pa pb
h = ax pa pb

x : ent (wrapL pa) pa
x = grw (via, C, h) (ax pa pa)
";
    with(src, |c| {
        refused(
            c,
            "x",
            EK::RewriteNoOccurrence,
            "does not show its argument `P''`",
        )
    });
}

/// Two congruences may go under one binder. The steps must not double with each level.
#[test]
fn two_congruences_under_one_binder() {
    let nested = (0..24).fold("d".to_string(), |body, n| format!("ex Pr (λ x{n}. {body})"));
    let src = format!(
        "{PRE}
  deep : ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {nested} ⊢ {nested}
  deep ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)
"
    );
    with(&src, |c| {
        refused(c, "deep", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// So too where the innermost body holds a Π type or a record value.
#[test]
fn two_congruences_under_one_binder_over_what_is_told_by_its_node() {
    let nested = |core: &str| {
        (0..20).fold(core.to_string(), |body, n| {
            format!("ex Pr (λ x{n}. {body})")
        })
    };
    let (pi, rec) = (
        nested("g ((y : Pr) → Pr)"),
        nested("gr (record { fst = x0; snd = d })"),
    );
    let src = format!(
        "record Tw (A : Type 0) : Type 0 where
  fst : A
  snd : A

{PRE}
  over-a-type : (g : Type 0 → Pr)
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {pi} ⊢ {pi}
  over-a-type g ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)

  over-a-record : (gr : Tw Pr → Pr)
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {rec} ⊢ {rec}
  over-a-record gr ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)
"
    );
    with(&src, |c| {
        refused(
            c,
            "over-a-type",
            EK::RewriteNoOccurrence,
            "rewrites nothing",
        );
        refused(
            c,
            "over-a-record",
            EK::RewriteNoOccurrence,
            "rewrites nothing",
        );
    });
}

/// `box u0` does not show the `A` of `box-mono`. It is found in the statement wanted there, `Rel (Box U) …`,
/// against the conclusion's `Rel (Box A) …`; so are a level, and a rule's parameter.
#[test]
fn a_parameter_that_only_the_relation_shows() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U

data Rel {ℓ} (A : Type ℓ) : A → A → Type ℓ where
  rax : (x y : A) → Rel A x y

data Box {ℓ} (A : Type ℓ) : Type ℓ where
  box : A → Box A

tr {ℓ} : (A : Type ℓ) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr A x y z p q = rax x z

rf {ℓ} : (A : Type ℓ) (x : A) → Rel A x x
rf A x = rax x x

box-mono {ℓ} : (A : Type ℓ) (x y : A) → Rel A x y → Rel (Box A) (box x) (box y)
box-mono A x y p = rax (box x) (box y)

h : Rel U u0 u1
h = rax u0 u1

a-constructor : Rel (Box U) (box u0) (box u1)
a-constructor = grw (tr, rf, box-mono, h)

two-deep : (w : U) → Rel U w u1 → Rel (Box (Box U)) (box (box w)) (box (box u1))
two-deep w hw = grw (tr, rf, box-mono, hw)

deep-constructor : Rel (Box (Box U)) (box (box u0)) (box (box u1))
deep-constructor = grw (tr, rf, box-mono, h)

data Fn {ℓ} (A : Type ℓ) : Type ℓ where
  fn : (U → A) → Fn A

fn-mono {ℓ} : (A : Type ℓ) (f g : U → A) → ((z : U) → Rel A (f z) (g z)) → Rel (Fn A) (fn f) (fn g)
fn-mono A f g p = rax (fn f) (fn g)

under-binders : Rel (Fn (Box U)) (fn (λ z. box u0)) (fn (λ z. box u1))
under-binders = grw (tr, rf, fn-mono, box-mono, h)

a-function : Rel (Box (U → U)) (box (λ z. u0)) (box (λ z. u0))
a-function = grw (tr, rf, box-mono, h)

swap {ℓ} : (A : Type ℓ) (x : A) → Rel (Box (Box A)) (box (box x)) (box (box x))
swap A x = rax (box (box x)) (box (box x))

a-rule : Rel (Box (Box U)) (box (box u0)) (box (box u0))
a-rule = grw (tr, rf, swap)
";
    with(src, |c| {
        admitted(
            c,
            &[
                "a-constructor",
                "two-deep",
                "deep-constructor",
                "under-binders",
                "a-rule",
            ],
        );
        // (nothing to rewrite under the λ: but the congruence is used, and goes into the place)
        refused(c, "a-function", EK::RewriteNoOccurrence, "rewrites nothing");
        assert!(!verdict(c, "a-function").2.contains("does not show"));
    });
}

/// The statement wanted shows such a parameter also where a projection stands before the two sides, `(ord (Box A)).le …`;
/// a level also where it stands only among the level arguments of the relation's own name;
/// and either also where only a later stage of unfolding shows it (`W T p q` stands for `Rel (T u0) p q`);
/// or where no stage shows it but under a λ (`W2` is declared, and unfolds to nothing).
#[test]
fn a_parameter_that_the_relation_shows_less_plainly() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U
  s : U → U

data Box (A : Type 0) : Type 0 where
  box : A → Box A

record Preorder (A : Type 0) : Type 1 where
  le : A → A → Type 0

mod _ (ord : (A : Type 0) → Preorder A)
    (tr : (A : Type 0) (x y z : A) → (ord A).le x y → (ord A).le y z → (ord A).le x z)
    (rf : (A : Type 0) (x : A) → (ord A).le x x)
    (box-mono : (A : Type 0) (x y : A) → (ord A).le x y → (ord (Box A)).le (box x) (box y))
    (h : (ord U).le u0 u1) where

  under-a-projection : (ord (Box U)).le (box u0) (box u1)
  under-a-projection = grw (tr, rf, box-mono, h)

data R {κ} : U → U → Type κ where
  rr : (x y : U) → R x y

r-tr {κ} : (x y z : U) → R {κ} x y → R {κ} y z → R {κ} x z
r-tr x y z p q = rr x z

r-rf {κ} : (x : U) → R {κ} x x
r-rf x = rr x x

s-mono {κ} : (x y : U) → R {κ} x y → R {κ} (s x) (s y)
s-mono x y p = rr (s x) (s y)

a-level : R {0} u0 u1 → R {0} (s u0) (s u1)
a-level h = grw (r-tr, r-rf, s-mono, h)

data Rel (A : Type 0) : A → A → Type 0 where
  rax : (x y : A) → Rel A x y

abbrev W : (T : U → Type 0) → T u0 → T u0 → Type 0
W T p q = Rel (T u0) p q

w-tr : (T : U → Type 0) (x y z : T u0) → W T x y → W T y z → W T x z
w-tr T x y z p q = rax x z

w-rf : (T : U → Type 0) (x : T u0) → W T x x
w-rf T x = rax x x

w-mono : (A : Type 0) (x y : A) → Rel A x y → W (λ z. Box A) (box x) (box y)
w-mono A x y p = rax (box x) (box y)

at-a-later-stage : Rel U u0 u1 → W (λ z. Box U) (box u0) (box u1)
at-a-later-stage h = grw (w-tr, w-rf, w-mono, h)

data W2 (T : U → Type 0) : T u0 → T u0 → Type 0 where
  wax : (p q : T u0) → W2 T p q

w2-tr : (T : U → Type 0) (x y z : T u0) → W2 T x y → W2 T y z → W2 T x z
w2-tr T x y z p q = wax x z

w2-rf : (T : U → Type 0) (x : T u0) → W2 T x x
w2-rf T x = wax x x

w2-mono : (A : Type 0) (x y : A) → Rel A x y → W2 (λ z. Box A) (box x) (box y)
w2-mono A x y p = wax (box x) (box y)

only-under-a-binder : Rel U u0 u1 → W2 (λ z. Box U) (box u0) (box u1)
only-under-a-binder h = grw (w2-tr, w2-rf, w2-mono, h)
";
    with(src, |c| {
        admitted(
            c,
            &[
                "under-a-projection",
                "a-level",
                "at-a-later-stage",
                "only-under-a-binder",
            ],
        )
    });
}

/// A congruence whose side fits, and that has an argument which neither the side nor the relation shows, is named as that, and the
/// place is not said to be one that no congruence goes into.
#[test]
fn a_parameter_that_nothing_shows() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U

data Rel (A : Type 0) : A → A → Type 0 where
  rax : (x y : A) → Rel A x y

data Box (A : Type 0) : Type 0 where
  box : A → Box A

tr : (A : Type 0) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr A x y z p q = rax x z

rf : (A : Type 0) (x : A) → Rel A x x
rf A x = rax x x

odd-mono : (B : Type 0) (f : B → B) (x y : U) → Rel U x y → Rel (Box U) (box x) (box y)
odd-mono B f x y p = rax (box x) (box y)

h : Rel U u0 u1
h = rax u0 u1

bare : Rel (Box U) (box u0) (box u1)
bare = grw (tr, rf, odd-mono, h)

written : Rel (Box U) (box u0) (box u1)
written = grw (tr, rf, odd-mono U (λ z. z), h)
";
    with(src, |c| {
        refused(
            c,
            "bare",
            EK::RewriteNoOccurrence,
            "fits `box u0`, but does not show its argument `B`, so `grw` did not look inside",
        );
        assert!(
            !verdict(c, "bare")
                .2
                .contains("No listed congruence goes into")
        );
        admitted(c, &["written"]);
    });
}

/// A goal that is only an unknown has no sides to speak of.
#[test]
fn a_goal_that_is_only_an_unknown() {
    let src = format!(
        "{PRE}
  ignore-all : {{T : Type 0}} → T → Pr
  ignore-all x = a

  no-goal : Pr
  no-goal = ignore-all (grw (via, ab) (id⊢ b))
"
    );
    with(&src, |c| {
        refused(
            c,
            "no-goal",
            EK::RewriteUndetermined,
            "none fits the goal as far as it is determined",
        )
    });
}

/// The first congruence may find an instance and then be unable to use it, its premise being of another relation. The second reaches
/// the same part, and the steps must not double with each level, under binders or not.
#[test]
fn a_part_that_the_first_congruence_cannot_use() {
    let nested = |core: &str| (0..20).fold(core.to_string(), |b, n| format!("ex Pr (λ x{n}. {b})"));
    let lefts = |core: &str| (0..20).fold(core.to_string(), |b, _| format!("sep ({b}) d"));
    let src = format!(
        "{PRE}
  deep-eqv : (eqv : Pr → Pr → Type 0)
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → eqv (K x) (K' x)) → ent (ex A K) (ex A K'))
    → {} ⊢ {}
  deep-eqv eqv ex-eqv = grw (via, id⊢, ex-eqv, ex-mono, ab)

  left-eqv : (eqv : Pr → Pr → Type 0) → ((P P' Q : Pr) → eqv P P' → ent (sep P Q) (sep P' Q))
    → {} ⊢ {}
  left-eqv eqv monoL-eqv = grw (via, id⊢, monoL-eqv, monoL, ab)
",
        nested("a"),
        nested("b"),
        lefts("a"),
        lefts("b")
    );
    with(&src, |c| admitted(c, &["deep-eqv", "left-eqv"]));
}

/// Two congruences reach one part, and each has a premise `q` that nothing proves, which the part's type names and drops.
/// The part is paid for once.
#[test]
fn a_part_whose_type_names_a_premise_that_is_still_open() {
    let src = format!(
        "{PRE}
  abbrev Keep : (T : Type 0) → T → Type 0 → Type 0
  Keep T q X = X

  twice : (T : Type 0)
    → ((q : T) (P P' : Keep T q Pr) (Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    → ((q : T) (P P' : Keep T q Pr) (Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    → a ∗ d ⊢ b ∗ d
  twice T first second = grw (via, id⊢, first, second, monoL, ab)
"
    );
    with(&src, |c| admitted(c, &["twice"]));
}

/// One place may stand at two types in one context, as a constructor with no field in a data type with a parameter does.
/// A place in which nothing was found at the first type is walked at the second.
#[test]
fn one_node_at_two_types() {
    let src = "data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A

data Two (X Y : Type 0) : Type 0 where
  two : X → Y → Two X Y

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

mod _ (A B : Type 0) (p : A ≡ B) (b0 : B)
    (R : (X : Type 0) → X → X → Type 0)
    (tr : (X : Type 0) (x y z : X) → R X x y → R X y z → R X x z)
    (rf : (X : Type 0) (x : X) → R X x x)
    (two-mono1 : (x x' : Maybe A) (y : Maybe B) → R (Maybe A) x x' → R (Two (Maybe A) (Maybe B)) (two x y) (two x' y))
    (two-mono2 : (x : Maybe A) (y y' : Maybe B) → R (Maybe B) y y' → R (Two (Maybe A) (Maybe B)) (two x y) (two x y'))
    (h : R (Maybe B) nothing (just b0)) where

  abbrev dup : Maybe A → Two (Maybe A) (Maybe B)
  dup x = two x (coe 0 1 (i. Maybe (p i)) x)

  at-the-second : R (Two (Maybe A) (Maybe B)) (dup nothing) (two nothing (just b0))
  at-the-second = grw (tr, rf, two-mono1, two-mono2, h)
";
    with(src, |c| admitted(c, &["at-the-second"]));
}

/// `A × A` may fit two different types, so that a rule's variable is met again at a value of another type.
/// This text must not make antt panic, through `rw` and `simp` as well.
#[test]
fn a_variable_met_again_at_another_type() {
    let src = "data D : Type 0 where
  d0 : D

record Rr : Type 0 where
  fld : D

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (two : (S : Type 0) → S → (T : Type 0) → T → Pr)
    (h : (A : Type 0) (x : A × A) → ent (two (A × A) x (A × A) x) (two (A × A) x (A × A) x))
    (c : Pr) (p : Rr × Rr) (k : ent (two (Rr × Rr) p (Rr × Rr) p) c) where

  x : ent (two (Rr × Rr) p (D × D) (d0 , d0)) c
  x = grw (via, h) k
";
    with(src, |c| {
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
    });
}

/// `flip-mono` gives a place back as its own part with the direction turned. What was not found in
/// `conj d a` on a way that led back to it says nothing of another way: where `sep-conj` asks for it forward, it is rewritten.
#[test]
fn an_answer_that_leans_on_the_way_is_not_remembered() {
    let src = format!(
        "{PRE}
  abbrev flip : Pr → Pr
  flip P = P

  lost : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → conj d (d ∗ b) ⊢ d → d ∗ conj d a ⊢ d
  lost flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k

  moved : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → conj d (d ∗ b) ⊢ a → d ∗ conj d a ⊢ a
  moved flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k

  moved-as-it-was : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → d ∗ conj d a ⊢ b → d ∗ conj d a ⊢ a
  moved-as-it-was flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k

  round : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (a ∗ d) ∗ (a ∗ d) ⊢ (b ∗ d) ∗ (a ∗ d)
  round flip-mono = grw (via, id⊢, flip-mono, monoL, monoR, ab)

  round-nothing : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (d ∗ d) ∗ (d ∗ d) ⊢ (d ∗ d) ∗ (d ∗ d)
  round-nothing flip-mono = grw (via, id⊢, flip-mono, monoL, monoR, ab)
"
    );
    with(&src, |c| {
        admitted(c, &["lost", "moved", "round"]);
        // (a last argument written for the right side's rewriting, which was accepted until then)
        assert_eq!(verdict(c, "moved-as-it-was").1, Some(EK::TypeMismatch));
        refused(
            c,
            "round-nothing",
            EK::RewriteNoOccurrence,
            "rewrites nothing",
        );
    });
}

/// The same where the relation is a parameter of the module, and the congruence a hypothesis.
#[test]
fn a_parameter_that_only_a_relation_variable_shows() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U

data Box (A : Type 0) : Type 0 where
  box : A → Box A

mod _ (R : (X : Type 0) → X → X → Type 0)
    (tr : (X : Type 0) (x y z : X) → R X x y → R X y z → R X x z)
    (rf : (X : Type 0) (x : X) → R X x x)
    (bm : (X : Type 0) (x y : X) → R X x y → R (Box X) (box x) (box y))
    (h : R U u0 u1) where

  x : R (Box U) (box u0) (box u1)
  x = grw (tr, rf, bm, h)
";
    with(src, |c| admitted(c, &["x"]));
}

/// One place may be reached under two relations. `two-by-s`
/// reaches `box u0` wanting `S (Box U) …`, where `box-mono`, which is for `R`, reads that and does not fit: nothing is found. `two-by-r` then
/// reaches the same place wanting `R (Box U) …`: it is walked again, and rewritten.
#[test]
fn an_answer_that_read_what_was_wanted_serves_only_there() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U

data R {ℓ} (A : Type ℓ) : A → A → Type ℓ where
  rax : (x y : A) → R A x y

data S {ℓ} (A : Type ℓ) : A → A → Type ℓ where
  sax : (x y : A) → S A x y

data Box {ℓ} (A : Type ℓ) : Type ℓ where
  box : A → Box A

data Two : Type 0 where
  two : Box U → Box U → Two

tr {ℓ} : (A : Type ℓ) (x y z : A) → R A x y → R A y z → R A x z
tr A x y z p q = rax x z

rf {ℓ} : (A : Type ℓ) (x : A) → R A x x
rf A x = rax x x

box-mono {ℓ} : (A : Type ℓ) (x y : A) → R A x y → R (Box A) (box x) (box y)
box-mono A x y p = rax (box x) (box y)

two-by-s : (a a' b : Box U) → S (Box U) a a' → R Two (two a b) (two a' b)
two-by-s a a' b p = rax (two a b) (two a' b)

two-by-r : (a a' b : Box U) → R (Box U) a a' → R Two (two a b) (two a' b)
two-by-r a a' b p = rax (two a b) (two a' b)

h : R U u0 u1
h = rax u0 u1

flag : R Two (two (box u0) (box u0)) (two (box u1) (box u0))
flag = grw (tr, rf, box-mono, two-by-s, two-by-r, h)
";
    with(src, |c| admitted(c, &["flag"]));
}

/// A side is not walked while the statement wanted of it holds an unknown in an argument of the relation's.
#[test]
fn an_unknown_among_the_relations_arguments() {
    let src = "data U : Type 0 where
  u0 : U
  u1 : U

data N : Type 0 where
  n0 : N

data R2 (n : N) (A : Type 0) : A → A → Type 0 where
  r2 : (x y : A) → R2 n A x y

data Box (A : Type 0) : Type 0 where
  box : A → Box A

tr2 : (n : N) (A : Type 0) (x y z : A) → R2 n A x y → R2 n A y z → R2 n A x z
tr2 n A x y z p q = r2 x z

box-mono2 : (n : N) (A : Type 0) (x y : A) → R2 n A x y → R2 n (Box A) (box x) (box y)
box-mono2 n A x y p = r2 (box x) (box y)

h2 : (n : N) → R2 n U u0 u1
h2 n = r2 u0 u1

drop : {n : N} → R2 n (Box U) (box u0) (box u1) → U
drop p = u0

t : U
t = drop (grw (tr2, box-mono2, h2) (r2 (box u1) (box u1)))
";
    with(src, |c| {
        assert_eq!(
            verdict(c, "t").1,
            Some(EK::RewriteUndetermined),
            "{}",
            verdict(c, "t").2
        )
    });
}

/// Where the last argument is refused, a note shows what `grw` has left of the goal.
#[test]
fn a_refusal_of_the_last_argument_comes_with_the_goal_that_is_left() {
    let src = format!(
        "{PRE}
  wrong-end : a ∗ d ⊢ b ∗ d
  wrong-end = grw (via, monoL, monoR, ab) (id⊢ (a ∗ d))
"
    );
    with(&src, |c| {
        assert_eq!(verdict(c, "wrong-end").0, Status::Rejected);
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "wrong-end")
            .expect("a report");
        let left = "`grw` rewrote the goal; its last argument is checked against what is left: `";
        assert!(
            d.notes.iter().any(|(_, m)| m.starts_with(left)),
            "{:?}",
            d.notes
        );
    });
}

/// `sep leaf leaf` doubled `n` times by `let`s: some `n` nodes in memory, and a tree of 2 ^ (n + 1) leaves.
fn doubled(n: usize, leaf: &str) -> String {
    let lets: String = (1..=n)
        .map(|i| {
            let half = match i {
                1 => leaf.to_string(),
                _ => format!("z{}", i - 1),
            };
            format!("let z{i} : Pr = sep {half} {half} in ")
        })
        .collect();
    format!("{lets}sep z{n} z{n}")
}

/// A place too large to write out is told as such, and the rule's refusal stays a refusal.
/// No congruence is listed, so the walk stops at the goal's left side.
#[test]
fn a_place_too_large_to_write_out_is_told_as_such() {
    use crate::elab::forms::grw::Finding;
    use crate::matter::{Matter, NotWritten, ShownTerm};
    let src = format!(
        "data D : Type 0 where
  d : D

Pr : Type 0
Pr = D

mod _ (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (a b c : Pr) (bc : ent b c) (kk : (P : Pr) → ent P c) where

  nothing : ent ({}) c
  nothing = grw (via, bc) (kk _)
",
        doubled(30, "a"),
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "nothing");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        // (the words that stand for such a place are whole)
        assert!(m.contains(crate::elab::NOT_SHOWN), "{m}");
        let d = (c.decls.iter().find(|d| d.name == "nothing")).expect("a report");
        let by = (d.errors[0].message.matter())
            .and_then(Matter::by_a_tactic)
            .expect("a tactic's own finding");
        let Some(Finding::RuleRewritesNothing { stopped_at, .. }) = by.as_a() else {
            panic!("{by:?}")
        };
        assert!(
            stopped_at.contains(&ShownTerm::NotWritten(NotWritten::TooManySteps)),
            "{stopped_at:?}"
        );
    });
}

/// Three refusals that no other text here draws: an entry whose type cannot be inferred; an entry whose two sides are bare variables;
/// a congruence whose RIGHT side fitted a place.
#[test]
fn an_entry_with_no_type_one_that_fits_all_and_a_congruence_tried_from_the_right() {
    use crate::elab::forms::grw::{Finding, NoKind, WhereItFell};
    use crate::matter::Matter;
    fn found<'c>(c: &'c Checked, name: &str) -> &'c Finding {
        let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
        (d.errors[0].message.matter())
            .and_then(Matter::by_a_tactic)
            .and_then(|by| by.as_a())
            .expect("a finding of grw's")
    }
    let src = format!(
        "data Bit : Type 0 where\n  zero : Bit\n\n{PRE}
  no-type : a ∗ d ⊢ a ∗ d
