// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The look-up of an omitted `⦃x⦄` (spec §4.11a): the words of its refusals, what `use` brings, and what the cache goes by.
//! (What is admitted and refused in one file: `fixtures/surface/*/core/AnOmittedInstance*.antt`.)

use super::matter_term::{check, short};
use crate::records::ReadKind;
use crate::session::{
    Cache, CheckOptions, MemoryModules, NotUsed, RecordUse, Status, check_modules,
};

const CLASS: &str = "\
pub data N : Type 0 where
  z : N
  s : N → N

pub record C (A : Type 0) : Type 0 where
  pub tag : N

abbrev pub tag : (A : Type 0) ⦃c : C A⦄ → N
tag A ⦃c⦄ = c.tag

";

const UP: &str = "instance abbrev pub up : C N\nup = record { tag = z }\n\n";
const DOWN: &str = "instance abbrev pub down : C N\ndown = record { tag = s z }\n\n";

/// Of fits that convert the same one is taken, wherever the line stands that brings them. The file's own come last. Of one instance at two lines' terms it is the upper line's.
#[test]
fn a_late_line_brings_instances_by_their_whole_names() {
    let two = "abbrev pub keep : N → N → N\nkeep a _ = a\n\naxiom pub ax : N\n\ninstance abbrev pub a : C N\na = record { tag = z }\n\n\
        instance abbrev pub b : C N\nb = record { tag = keep z ax }\n\npub instances S = (b, a)\n";
    let two = format!(
        "{two}\npub mod P (n : N) where\n  instance abbrev pub i : C N\n  i = record {{ tag = n }}\n"
    );
    let (plain, with_ax) = ("Up.P z use i as", "Up.P (keep z ax) use i as");
    let [v, w] = ["v", "w"].map(|name| [format!("{plain} {name}"), format!("{with_ax} {name}")]);
    let own = "mod O where\n  instance abbrev pub o : Up.C N\n  o = record { tag = Up.keep Up.z Up.ax }\n";
    for (header, block, lines) in [
        ("S", "_", ["Up use"; 2]),
        ("z", "_", ["Up use S", "Up use"]),
        ("z", "X", ["Up use S", "Up use"]),
        ("b", "_", ["Up use a", "Up use"]),
        ("a", "_", ["O use o", "Up use"]),
        ("z, keep, ax", "_", [&*v[0], &*w[1]]),
        ("z, keep, ax", "_", [&*w[0], &*v[1]]),
        ("z, keep, ax\nfrom F use i", "_", [&*v[1], "Up use"]),
    ] {
        let [one, other] = lines;
        let top = format!(
            "from Up use N, tag, {header}\n\n{own}\nmod {block} where\n  from {one}\n  from {other}\n  t : N\n  t = tag N\n"
        );
        let (up, facade) = (format!("{CLASS}{two}"), "pub from Up.P Up.z use i\n".into());
        let c = run(&[("Up", up), ("F", facade), ("Top", top.clone())], None);
        let decls = &c.module("Top").expect("reported").decls;
        let t = decls.last().expect("declared");
        assert!(
            t.errors.is_empty() && t.depends_on_axioms.is_empty(),
            "{top}{t:?}"
        );
    }
}

/// Two that fit beneath the binders of a type are shown without those binders' variables, and a variable that no clause binds is told of.
#[test]
fn two_that_fit_are_shown_as_the_text_can_write_them() {
    let text = "set : (A : Type 0) ⦃s : IsSet A⦄ → N\nset A = z\n\nt : (A : Type 0) ⦃a b : IsSet A⦄ → N\nt A = set A\n";
    let c = check(format!("{CLASS}{text}"));
    let said = c.decls.last().expect("t").errors[0].message.to_string();
    assert!(
        said.contains("fit `IsSet A` and are not equal: `b` and `a`"),
        "{said}"
    );
    assert!(said.contains("name there first: `⦃name = …⦄`"), "{said}");
    // (an instance's implicit arguments stay)
    let other = "mod _ (B : Type 0) (w : IsSet B) where\n  instance e : {x y : B} → IsProp (Path B x y)\n  e {x} {y} = w x y\n\n  u : ⦃a : IsSet B⦄ → N\n  u = set B\n";
    let c = check(format!("{CLASS}{text}\n{other}"));
    let said = c.decls.last().expect("u").errors[0].message.to_string();
    assert!(said.contains("`a x y` and `e {x = x} {y = y}`"), "{said}");
}

/// Each row: a text after [`CLASS`], which ends in `t`; the form of the reason; the words between "is left out, and" and the advice.
#[test]
fn each_reason_has_its_words() {
    for (text, form, words) in [
        (
            "t : N\nt = tag N\n",
            "none-fits",
            "no instance in scope fits",
        ),
        (
            "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\nt : N\nt = tag (N × N)\n",
            "none-fits",
            "no instance in scope fits: one of them needs `C N`, and nothing fits that",
        ),
        (
            "record D (A : Type 0) : Type 0 where\n  d : N\n\nrecord E (A : Type 0) : Type 0 where\n  e : N\n\n\
             instance p : {A : Type 0} ⦃d : D A⦄ → C A\np = record { tag = z }\n\ninstance q : {A : Type 0} ⦃e : E A⦄ → D A\nq = record { d = z }\n\nt : N\nt = tag N\n",
            "none-fits",
            "no instance in scope fits: one of them needs `D N`, and nothing fits that",
        ),
        (
            "t : ⦃a : C N⦄ ⦃b : C N⦄ → N\nt = tag N\n",
            "two-fit",
            "two instances fit `C N` and are not equal: `b` and `a`",
        ),
        (
            "t : ⦃a : N → C N⦄ → N\nt = tag N\n",
            "argument-left-open",
            "the instance `a` may fit `C N`, but that type does not show what each of its arguments is",
        ),
        (
            "data D : Type 0 where\n  a b : D\n\nf : ⦃d : D⦄ → N\nf = z\n\nt : ⦃c : D⦄ ⦃e : D⦄ → N\nt ⦃c⦄ = elim c [ a ↦ f | b ↦ z ]\n",
            "is-taken-apart",
            "the instance `c` fits `D`, but in the cases of an `elim` on it with no motive a look-up takes neither it nor an instance that differs from it",
        ),
        (
            "instance p : {A : Type 0} ⦃c : C (A × A)⦄ → C A\np = record { tag = z }\n\nt : N\nt = tag N\n",
            "premise-not-followed",
            "the instance `p` needs `C ((N × N) × (N × N))`, which is not looked up, because `p` would fill a premise of `p` that can lead back to itself through the instances in scope, and need not get smaller on the way",
        ),
        (
            "record P (n : N) : Type 0 where\n  p : N\n\nshut : C N → N\nshut c = z\n\ninstance p : ⦃c : C N⦄ → P (shut c)\np = record { p = z }\n\nf : (n : N) ⦃p : P n⦄ → N\nf n = z\n\nt : C N → N\nt c = f (shut c)\n",
            "goal-names-another",
            "the instance `p` needs `C N`, for which that type names something that is not the instance in scope",
        ),
        (
            "t : ⦃a : (i : 𝕀) → C N⦄ → N\nt = tag N\n",
            "binds-a-dimension",
            "`C N`, or an instance that may fit it, binds a dimension or a cofibration, which the look-up does not enter",
        ),
        (
            "f : ⦃c : N → C N⦄ → N\nf = z\n\nt : ⦃a : (X : Type 0) → X⦄ → N\nt = f\n",
            "ends-in-an-argument",
            "the result type of the instance `a` is one of its arguments or is computed from one, so it may fit the whole function type `N → C N` or only what that returns",
        ),
        (
            "instance p : C N\np = record { tag = z }\n\npub t : Id N (tag N) (tag N)\nt = refl\n",
            "is-private",
            "what fits holds the instance `p`, which is not marked `pub`, while other modules read this text",
        ),
        (
            "instance p : C N\np = record { tag = z }\n\nabbrev pub t : N\nt = tag N\n",
            "is-private",
            "what fits holds the instance `p`",
        ),
        (
            "p : N\np = z\n\ninstance abbrev q : C N\nq = record { tag = p }\n\nabbrev pub t : N\nt = tag N\n",
            "is-private",
            "what fits holds the instance `q`, an `abbrev` whose body leads to `p`, which is private, while other modules read this text",
        ),
        (
            "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nf : {A : Type 0} ⦃c : C A⦄ → At A\nf = at\n\nt : ⦃a : C N⦄ (b : C N) → At N ⦃c = b⦄\nt b = f\n",
            "differs-from-the-types",
            "the instance that fits, `a`, is not the one that the types here speak of",
        ),
    ] {
        let src = format!("{CLASS}{text}");
        let c = check(src.clone());
        let e = &c.decls.last().expect("t").errors[0];
        let (matter, said) = (short(e, &src), e.message.to_string());
        assert_eq!(matter["code"], "instance-is-not-filled", "{said}");
        assert_eq!(matter["why"]["form"], form, "{said}");
        let private = form == "is-private";
        assert_eq!(
            said.contains("mark `p` `pub`, or `abbrev`"),
            private,
            "{said}"
        );
        let forced = form == "differs-from-the-types";
        assert_eq!(said.contains("` or `⦃c = _⦄`"), forced, "{said}");
        assert!(
            said.contains(&format!("is left out, and {words}")),
            "{said}"
        );
    }
}

/// A refusal for a ring names the ring, and a variable that fits.
#[test]
fn beside_a_ring_what_fits_is_offered() {
    let text = "record D (A : Type 0) : Type 0 where\n  d : N\n\ninstance p : {A : Type 0} ⦃d : D A⦄ → C A\np = record { tag = z }\n\n\
                instance q : {A : Type 0} ⦃c : C A⦄ → D A\nq = record { d = z }\n\nt : ⦃h : C N⦄ → N\nt ⦃h⦄ = tag N\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    for words in ["write one that fits, `⦃c = h⦄`", "(through `p`, `q`)"] {
        assert!(said.contains(words), "{said}");
    }
}

/// Where a premise grows, the refusal names a shortest way back.
#[test]
fn a_way_back_is_named() {
    let text = "record D (A : Type 0) : Type 0 where\n  d : N\n\nrecord E (A : Type 0) : Type 0 where\n  e : N\n\n\
                record F (A : Type 0) : Type 0 where\n  f : N\n\ninstance p : {A : Type 0} ⦃d : D (A × A)⦄ → C A\np = record { tag = z }\n\n\
                instance q : {A : Type 0} ⦃e : E A⦄ → D A\nq = record { d = z }\n\ninstance long : {A : Type 0} ⦃f : F A⦄ → E A\nlong = record { e = z }\n\n\
                instance r : {A : Type 0} ⦃c : C A⦄ → F A\nr = record { f = z }\n\ninstance short : {A : Type 0} ⦃c : C A⦄ → E A\nshort = record { e = z }\n\nt : N\nt = tag N\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    assert!(said.contains("on the way (through `short`)"), "{said}");
}

/// The way is sought for the premise that is told alone, not for those of candidates that end apart.
#[test]
fn a_way_back_is_sought_once() {
    let each = |k| {
        format!(
            "data W{k} (A : Type 0) : Type 0 where\n\ninstance axiom i{k} : {{A : Type 0}} ⦃p : K (W{k} A)⦄ ⦃q : No⦄ → C A\n\n\
             instance axiom j{k} : {{A : Type 0}} ⦃p : K (W{k} A)⦄ ⦃q : No⦄ → K A\n\n"
        )
    };
    let text = format!(
        "{CLASS}record No : Type 0 where\n  c : N\n\nrecord K (A : Type 0) : Type 0 where\n  k : N\n\n{}instance axiom e : {{A : Type 0}} ⦃p : C A⦄ ⦃q : No⦄ → K A\n\n\
         instance axiom n : C N\n\n\
         t : N → N\nt = tag N\n",
        String::from_iter((0..30).map(each))
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Rejected);
    assert!(t.steps.elaboration < 19_000, "{}", t.steps.elaboration);
}

/// Two matches on different variables are apart before their cases are written out.
#[test]
fn matches_on_other_variables_cost_little() {
    let all = |n, it: &dyn Fn(u32) -> String| String::from_iter((0..n).map(it));
    let text = format!(
        "{CLASS}data K : Type 0 where\n{}\ndata B : Type 0 where\n  b : B\n\nrecord Q (x : K) (X Y : Type 0) : Type 0 where\n\n\
         abbrev El : K → Type 0 → Type 0\nEl x T = elim x [ k0 ↦ T | _ ↦ Q k0 T T ]\n\n\
         abbrev If : B → Type 0\nIf y = elim y [ b ↦ B ]\n\nrecord D (S T : Type 0) : Type 0 where\n  d : N\n\n\
         instance axiom n : C N\n\n\
         instance axiom c : {{x : K}} {{X Y : Type 0}} ⦃d : D (El x N) (El x B)⦄ ⦃c : C Y⦄ → C (Q x X Y)\n\n\
         instance axiom d : {{x : K}} {{X S T : Type 0}} ⦃c : C S⦄ → D (Q x X S) T\n\n\
         t : (x : K) ⦃h : D (El x N) (El x B)⦄ ({}: B) → N\nt x {}= tag {}N{}\n",
        all(200, &|k| format!("  k{k} : K\n")),
        all(30, &|k| format!("y{k} ")),
        all(30, &|k| format!("y{k} ")),
        all(30, &|k| format!("(Q x (If y{k}) ")),
        ")".repeat(30)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 20_000, "{}", t.steps.elaboration);
}

/// Two roads to one goal behind a binder meet: the binder has one variable.
#[test]
fn goals_behind_a_binder_do_not_double() {
    let each = |own, class| {
        format!(
            "record {class} (n w x : N) : Type 0 where\n  c : N\n\ninstance axiom {own}0 : {{w x : N}} → {class} z w x\n\n"
        )
    };
    let step = |own, class| {
        format!(
            "instance axiom {own} : {{n w x : N}} ⦃a : (y : N) → G n x y⦄ ⦃b : (y : N) → H n x y⦄ → {class} (s n) w x\n\n"
        )
    };
    let text = format!(
        "{CLASS}{}{}{}{}abbrev want : (X : Type 0) ⦃c : X⦄ → X\nwant X ⦃c⦄ = c\n\nt : G {}z{} z z\nt = want _\n",
        each("g", "G"),
        each("h", "H"),
        step("g", "G"),
        step("h", "H"),
        "(s ".repeat(14),
        ")".repeat(14)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 20_000, "{}", t.steps.elaboration);
}

/// A goal that comes again after much other work in the same look-up is not sought again.
#[test]
fn a_long_look_up_meets_its_goals_again() {
    let number = |n| format!("{}z{}", "(s ".repeat(n), ")".repeat(n));
    let class = |head| format!("record {head} : Type 0 where\n  c : N\n\n");
    let text = format!(
        "{CLASS}data P : Type 0 where\n  o : N → P\n  l : P → P\n  r : P → P\n  node : P → P → P\n\n\
         abbrev f : N → P → P\nf z x = x\nf (s n) x = node (f n (l x)) (f n (r x))\n\n\
         abbrev g : N → P → P\ng z x = x\ng (s z) x = node (l x) (r x)\n\
         g (s (s n)) x = node (node (g n (l (l x))) (g n (r (l x)))) (node (g n (l (r x))) (g n (r (r x))))\n\n{}{}{}\
         instance axiom same : {{a : P}} → Same a a\n\ninstance axiom g0 : {{A : Type 0}} → G z A\n\n\
         instance axiom h : {{n : N}} {{A : Type 0}} ⦃p : Same (f {deep} (o n)) (g {deep} (o n))⦄ ⦃a : G n A⦄ → H (s n) A\n\n\
         instance axiom gs : {{n : N}} {{A : Type 0}} ⦃a : G n A⦄ ⦃b : H (s n) A⦄ → G (s (s n)) A\n\n\
         abbrev want : (X : Type 0) ⦃c : X⦄ → X\nwant X ⦃c⦄ = c\n\nt : G {} N\nt = want _\n",
        class("Same (a b : P)"),
        class("G (n : N) (A : Type 0)"),
        class("H (n : N) (A : Type 0)"),
        number(10),
        deep = number(14)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 1_100_000, "{}", t.steps.elaboration);
}

/// An `open` line over a name leaves out no `⦃x⦄`: each use reads the name again, and could find another instance.
#[test]
fn an_open_line_over_a_name_writes_its_instance() {
    let pick = "abbrev pick : ⦃n : N⦄ → C N\npick ⦃n⦄ = record { tag = n }\n\nrecord W : Type 0 where\n  p : ⦃n : N⦄ → C N\n\n";
    for (value, written) in [
        ("pick", false),
        ("w.p", false),
        ("pick ⦃n = d⦄", true),
        ("w.p ⦃n = d⦄", true),
    ] {
        let line = format!("open {value} use tag as x");
        for text in [
            format!("t : ⦃d : N⦄ → W → N\nt ⦃d⦄ w = x\n  where\n    {line}\n"),
            format!("mod _ ⦃d : N⦄ (w : W) where\n  {line}\n\n  t : N\n  t = x\n"),
        ] {
            let src = format!("{CLASS}{pick}{text}");
            let c = check(src.clone());
            let first = c.decls.iter().find_map(|d| d.errors.first());
            let code = first.map(|e| short(e, &src)["code"].clone());
            let wanted = (!written).then(|| "instance-of-an-opened-name".into());
            assert_eq!(code, wanted, "{text}");
        }
    }
    // (what a block passes to its own members is not looked up)
    let own = "mod _ ⦃d : N⦄ where\n  abbrev c : C N\n  c = record { tag = d }\n\n  open c use tag as x\n\n  t : N\n  t = x\n";
    let c = check(format!("{CLASS}{own}"));
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
}

/// An instance that fits and does not unfold is told so, and the line that opens it is tried.
#[test]
fn an_instance_that_is_shut_is_told_its_line() {
    let text = "record Op (A : Type 0) : Type 0 where\n  op : A → A\n  one : A\n\ndata At {A : Type 0} (a : A) : Type 0 where\n  at : At a\n\ninstance p : Op N\np = record { op = s; one = z }\n\nf : {A : Type 0} ⦃c : Op A⦄ (n : A) → At (c.op n)\nf n = at\n\nt : (n : N) → At (s n)\n";
    let c = check(format!("{CLASS}{text}t = f\n"));
    let said = c.decls.last().expect("t").errors[0].message.to_string();
    assert!(said.contains("write the line `unfolding p`"), "{said}");
    assert!(said.contains("`p` does not unfold here"), "{said}");
    let c = check(format!("{CLASS}{text}unfolding p\nt = f\n"));
    assert!(c.decls.iter().all(|d| d.errors.is_empty()));
}

/// The instance of a monad transformer: what each refusal advises is admitted, and neither sends the writer back to the other.
#[test]
fn the_advice_at_a_transformers_instance_leads_out() {
    let said = |former: &str, binders: &str, bound: &str| {
        let class = "record M (F : Type 0 → Type 0) : Type 0 where\n  m : N\n";
        let instance = format!(
            "instance t : {binders} ⦃m : M F⦄ → M (T S F)\nt {bound}= record {{ m = z }}\n"
        );
        let c = check(format!("{CLASS}{class}\n{former}\n{instance}"));
        let t = c.decls.last().expect("t");
        t.errors.first().map(|e| e.message.to_string())
    };
    let shut = "T : Type 0 → (Type 0 → Type 0) → Type 0 → Type 0\nT S F A = S → F (A × S)\n";
    let record = "record T (S : Type 0) (F : Type 0 → Type 0) (A : Type 0) : Type 0 where\n  run : S → F (A × S)\n";
    let implicit = "{S : Type 0} {F : Type 0 → Type 0}";
    let open = said(&format!("abbrev {shut}"), implicit, "").expect("refused");
    assert!(open.contains("make that a `record`"), "{open}");
    assert!(open.contains("arguments under it explicit"), "{open}");
    assert_eq!(said(record, implicit, ""), None);
    let explicit = "(S : Type 0) (F : Type 0 → Type 0)";
    assert_eq!(said(shut, explicit, "S F "), None);
    assert_eq!(said(shut, implicit, ""), None);
}

/// `rw`, `simp`, `search` and `cc` look a lemma's `⦃x⦄` up where their match leaves it.
#[test]
fn a_tactic_looks_an_instance_up() {
    let c = check(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

record Monoid (A : Type 0) : Type 0 where
  one : A
  mul : A → A → A

data Nice (A : Type 0) : Type 0 where

data Above (n : ℕ) : Type 0 where

data Boxed (A : Type 0) : Type 0 where
  boxed : ⦃n : Nice A⦄ → A → Boxed A

axiom Lawful : (A : Type 0) → Monoid A → Type 0
axiom Good : {A : Type 0} → A → Type 0
axiom P : {A : Type 0} → A → Type 0
axiom plus : ℕ → ℕ → ℕ
axiom times : ℕ → ℕ → ℕ
axiom f : {A : Type 0} → A → A
axiom h : ℕ → ℕ

instance abbrev sum : Monoid ℕ
sum = record { one = zero; mul = plus }

abbrev product : Monoid ℕ
product = record { one = suc zero; mul = times }

instance axiom sum_lawful : Lawful ℕ sum
instance axiom nat_nice : Nice ℕ
instance axiom list_nice : {A : Type 0} ⦃n : Nice A⦄ → Nice (List A)
instance axiom lists_set : IsSet (List ℕ)
instance axiom above : {n : ℕ} → Above n

axiom f_id : {A : Type 0} ⦃n : Nice A⦄ (x : A) → Path A (f x) x
axiom f_id_last : {A : Type 0} (x : A) ⦃n : Nice A⦄ → Path A (f x) x
axiom good : {A : Type 0} ⦃n : Nice A⦄ (x : A) → Good x
axiom good_in_a_set : {A : Type 0} ⦃s : IsSet A⦄ (x : A) → Good x
axiom mul_one : {A : Type 0} ⦃m : Monoid A⦄ ⦃l : Lawful A m⦄ (x : A) → Path A (m.mul x m.one) x
axiom f_mul : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Path A (f x) (m.mul x m.one)
axiom h_id : (n : ℕ) ⦃a : Above n⦄ → Path ℕ (h n) n

mod _ (a : ℕ) (xs : List ℕ) where
  a_premise_by_simp : P xs → P (f xs)
  a_premise_by_simp p = simp f_id p

  a_premise_by_search : Good xs
  a_premise_by_search = search good

  the_last_argument_by_rw : P a → P (f a)
  the_last_argument_by_rw p = rw f_id_last p

  a_level : Good xs
  a_level = search good_in_a_set

  -- the instance has unfolded, and the type of the place tells which is wanted
  unfolded_by_rw : P a → P (plus a zero)
  unfolded_by_rw p = rw mul_one p

  unfolded_by_simp : P a → P (plus a zero)
  unfolded_by_simp p = simp mul_one p

  unfolded_by_search : Path ℕ (plus a zero) a
  unfolded_by_search = search mul_one

  -- the other side alone shows it: a listed term goes before the look-up
  the_one_in_scope : P (plus a zero) → P (f a)
  the_one_in_scope p = simp f_mul p

  the_one_listed : P (times a (suc zero)) → P (f a)
  the_one_listed p = simp (f_mul, product) p

-- a later premise names it: what closes that premise goes before the look-up
axiom by_laws : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Lawful A m → P (m.mul x x) → Good x

another_instance : (a : ℕ) → Lawful ℕ product → P (times a a) → Good a
another_instance a l p = search by_laws

record Laws : Type 1 where
  law : {A : Type 0} (x : A) ⦃n : Nice A⦄ → Path A (f x) x

a_field : (L : Laws) (a : ℕ) → P a → P (f a)
a_field L a p = simp L.law p

where_bound : (a : ℕ) → P a → P (f a)
where_bound a p = simp mine p
  where
    mine : (x : ℕ) ⦃n : Nice ℕ⦄ → Path ℕ (f x) x
    mine x ⦃n⦄ = f_id ⦃n = n⦄ x

-- what the goal shows goes first, further on or under a binder
axiom pair : ℕ → ℕ → ℕ
axiom one_r : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Path A (m.mul x m.one) x
axiom all : (ℕ → List ℕ) → ℕ
axiom under : {A : Type 0} → Nice A → ℕ → List ℕ
axiom all_under : ⦃n : Nice ℕ⦄ → Path ℕ (all (λ x. under n x)) zero

a_later_match : (q : Monoid ℕ) (a b : ℕ) → P (pair (plus a zero) b) → P (pair (plus a zero) (q.mul b q.one))
a_later_match q a b p = rw one_r p

shown_under_a_binder : (n : Nice ℕ) (g : ℕ → ℕ) → P zero → P (all (λ x. under n x))
shown_under_a_binder n g p = simp all_under p

-- the look-up is no work of the call
within_few_steps : (xs : List ℕ) → Good xs
within_few_steps xs = search good_in_a_set steps 1000

axiom f_is : {A : Type 0} ⦃n : Nice A⦄ {x : A} → Path A (f x) x
axiom two : ℕ → List ℕ → ℕ

at_two_types_by_cc : (a : ℕ) (xs : List ℕ) → Path ℕ (two (f a) (f xs)) (two a xs)
at_two_types_by_cc a xs = cc f_is

a_constructor : (a : ℕ) → Boxed ℕ
a_constructor a = search boxed

with_a_blank : (a : ℕ) → P a → P (f a)
with_a_blank a p = simp (f_id _) p

with_a_blank_before : (a : ℕ) → P a → P (h a)
with_a_blank_before a p = simp (h_id _) p

under_a_binder : Path (ℕ → ℕ) (λ n. h n) (λ n. n)
under_a_binder = simp h_id

from_a_variable : (A : Type 0) ⦃n : Nice A⦄ (xs : List A) → Good xs
from_a_variable A xs = search good

-- a variable of that type which the tactic binds may be a candidate, so nothing is looked up
abbrev entered : (a : ℕ) → ⦃n : Nice ℕ⦄ → Good a
entered = search good

takes_the_variable : (a : ℕ) (n : Nice ℕ) → Path (Good a) (entered a ⦃n = n⦄) (good ⦃n = n⦄ a)
takes_the_variable a n = λ _. good ⦃n = n⦄ a

-- no type of the place tells it, but that of a term in sight
record Ord (A : Type 0) : Type 1 where
  le : A → A → Type 0
  size : A → ℕ

axiom So : ℕ → Type 0
axiom weigh : List ℕ → ℕ

instance abbrev nat_ord : Ord ℕ
nat_ord = record { le = λ a b. So (times a b); size = h }

instance abbrev list_ord : Ord (List ℕ)
list_ord = record { le = λ a b. Above (two zero a); size = weigh }

axiom le_refl : {A : Type 0} ⦃o : Ord A⦄ (x : A) → o.le x x
axiom le_trans : {A : Type 0} ⦃o : Ord A⦄ (x y z : A) → o.le x y → o.le y z → o.le x z
axiom size_zero : {A : Type 0} ⦃o : Ord A⦄ (x : A) → Path ℕ (o.size x) zero
axiom sizes
  : {A B : Type 0} ⦃o : Ord A⦄ ⦃p : Ord B⦄ (x : A) (y : B) → So (plus (o.size x) (p.size y))

mod _ (a b c : ℕ) (xs : List ℕ) where
  in_sight_by_search : So (times a a)
  in_sight_by_search = search le_refl

  at_a_data_type : Above (two zero xs)
  at_a_data_type = search le_refl

  with_premises : So (times a b) → So (times b c) → So (times a c)
  with_premises p q = search le_trans

  of_two_types : So (plus (weigh xs) (h a))
  of_two_types = search sizes

  in_sight_by_simp : P zero → P (weigh xs)
  in_sight_by_simp p = simp size_zero p

  in_sight_by_rw : P zero → P (weigh xs)
  in_sight_by_rw p = rw size_zero p

  in_sight_by_cc : Path ℕ (suc (weigh xs)) (suc zero)
  in_sight_by_cc = cc (size_zero _)

  rewritten_by_search : Path ℕ (h (plus a zero)) (h a)
  rewritten_by_search = search mul_one

-- beside an occurrence in the cases
abbrev add : ℕ → ℕ → ℕ
add n zero = n
add n (suc m) = suc (add n m)

axiom three : ℕ → ℕ → ℕ → ℕ

in_the_cases_too
  : (B : Type 0) (o : Ord B) (y : B) (xs : List ℕ) (m : ℕ)
    → P (three zero zero (suc (add zero m)))
    → P (three (weigh xs) (o.size y) (add (o.size y) (suc m)))
in_the_cases_too B o y xs m q = rw (size_zero ⦃o = _⦄ y, size_zero) q

rw_in_the_cases_too
  : (B : Type 0) (o : Ord B) (y : B) (xs : List ℕ) (m : ℕ)
    → Path ℕ (pair (weigh xs) (add (o.size y) (suc m))) (pair (weigh xs) (suc (add zero m)))
rw_in_the_cases_too B o y xs m = rw (size_zero, size_zero)

-- an entry of `cc` that fits somewhere is looked for at no instance
record Three (A B C : Type 0) : Type 0 where
  rel : A → B → C → ℕ

instance abbrev three_nats : Three ℕ ℕ ℕ
three_nats = record { rel = three }

axiom law : {A B C : Type 0} ⦃c : Three A B C⦄ (x : A) (y : B) (z : C) → Path ℕ (c.rel x y z) zero
axiom comm : (a b : ℕ) → Path ℕ (pair a b) (pair b a)
axiom F : ℕ → Type 0
axiom mix : F 0 → F 1 → F 2 → F 3 → F 4 → F 5 → F 6 → F 7 → F 8 → F 9 → ℕ

the_next_call_is_made
  : (a : F 0) (b : F 1) (c : F 2) (d : F 3) (e : F 4) (g : F 5) (i : F 6) (j : F 7) (k : F 8) (l : F 9)
    (t : Three (F 0) (F 1) (F 2))
    → Path ℕ (pair (mix a b c d e g i j k l) (t.rel a b c)) (pair (t.rel a b c) (mix a b c d e g i j k l))
the_next_call_is_made a b c d e g i j k l t = first_of (cc (law _ _ _), rw comm)

-- what is not filled is a premise like any other
from_a_hypothesis : (A : Type 0) → Nice A → (x : A) → Good x
from_a_hypothesis = search good
"#
        .to_string(),
    );
    for d in &c.decls {
        let said = d.errors.first().map(|e| e.message.to_string());
        let stands = matches!(d.status, Status::Admitted | Status::Axiom);
        assert!(stands, "{}: {said:?}", d.name);
    }
}

/// `IsProp` and `IsSet` are looked up like any type. A refusal there names the tactic that may serve.
#[test]
fn a_refusal_at_an_h_level_names_hlevel() {
    for (wanted, named) in [("(x : N) → IsSet N", true), ("C N", false)] {
        let c = check(format!(
            "{CLASS}f : ⦃p : {wanted}⦄ → N\nf = z\n\nt : N\nt = f\n"
        ));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(said.contains("no instance in scope fits"), "{said}");
        assert_eq!(said.contains("(`hlevel` may prove it)"), named, "{said}");
    }
}

/// Where the types speak of another instance than the one that was looked up, the advice is to leave it to them.
#[test]
fn a_disagreement_offers_the_blank() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nf : {A : Type 0} ⦃c : C A⦄ → A → At A → At A\nf a x = x\n\n";
    for (body, admitted) in [("f z x", false), ("f ⦃c = _⦄ z x", true)] {
        let c = check(format!(
            "{CLASS}{UP}{at}t : (b : C N) → At N ⦃c = b⦄ → At N ⦃c = b⦄\nt b x = {body}\n"
        ));
        let t = c.decls.last().expect("t");
        assert_eq!(t.status == Status::Admitted, admitted);
        let said = t.errors.first().map(|e| e.message.to_string());
        assert!(said.is_none_or(|said| said.contains("write `⦃c = _⦄`")));
    }
}

/// The advice is given where the types differ in instances alone, one of which the text in hand left out.
#[test]
fn the_blank_is_offered_only_where_the_instances_differ() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\ndata To (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  to : To A\n\n\
              data Is (n : N) : Type 0 where\n  is : Is n\n\ndata By ⦃e : (n : N) → Is n⦄ : Type 0 where\n  by : By\n\n\
              instance both : {A B : Type 0} ⦃a : C A⦄ ⦃b : C B⦄ → C (A × B)\nboth = record { tag = z }\n\n";
    for (text, advice) in [
        ("t : At N → To N\nt x = x\n", None),
        ("t : At N × N → At N × At N\nt x = x\n", None),
        ("t : At (N × N) → At (N × (N × N))\nt x = x\n", None),
        ("t : (d : C N) → At N ⦃c = d⦄ → At N\nt d x = x\n", None),
        (
            "t : (d : C N) → At N ⦃c = d⦄ × (Type 0 → N) → N\nt d x = let y : At N × (Type 1 → N) = x in z\n",
            None,
        ),
        (
            "t : ⦃e : (n : N) → Is n⦄ → Id (Is z) (e z) (e z) → By → Id (Is (s z)) (e (s z)) (e (s z))\nt x y = x\n",
            None,
        ),
        (
            "instance axiom e : (n : N) → Is n\n\nt : (d : (n : N) → Is n) → By ⦃e = d⦄ → N\nt d x = let y : By = x in z\n",
            Some("`⦃e⦄` of `By` was looked up"),
        ),
        (
            "data Any {ℓ} (A : Type ℓ) ⦃c : C N⦄ : Type ℓ where\n\nt : (d : C N) → Any N ⦃c = d⦄ → N\nt d x = let y : Any N = x in z\n",
            Some("`⦃c⦄` of `Any` was looked up"),
        ),
        (
            "t : (d : C N) → At (N × N) ⦃c = both ⦃a = d⦄⦄ → N\nt d x = let y : At (N × N) = x in z\n",
            Some("`⦃c⦄` of `At` was looked up"),
        ),
    ] {
        let c = check(format!("{CLASS}{UP}{at}{text}"));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert_eq!(said.contains("was looked up"), advice.is_some(), "{said}");
        assert!(advice.is_none_or(|it| said.contains(it)), "{said}");
    }
}

/// A goal leaves out what the look-up finds again, and is read back. It writes an instance for which another candidate fits too, and what is no candidate.
#[test]
fn a_print_leaves_out_what_is_found_again() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nrecord Of (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  it : A\n\n\
              data In (A : Type 0) ⦃p : IsSet A⦄ : Type 0 where\n  in' : In A\n\nf : {A : Type 0} ⦃c : C A⦄ → A → Type 0\nf a = N\n\nabbrev M : Type 0\nM = N\n\n\
              data P (A : Type 0) : Type 0 where\n  bare : ⦃c : C A⦄ → P A\n  ◌+◌ : A → ⦃c : C A⦄ → A → P A\n  loop : ⦃c : C A⦄ (i : 𝕀) → P A [ i = 0 ↦ bare ⦃c = c⦄ | i = 1 ↦ bare ⦃c = c⦄ ]\ninfixl 5 ◌+◌\n\n\
              both : ⦃c : C N⦄ → ⦃c : C N⦄ → Type 0\nboth = N\n\ndata Two : Type 0 where\n  two : ⦃c : C N⦄ → ⦃c : C N⦄ → Two\n\n\
              past : (i : 𝕀) ⦃c : C N⦄ → [ i = 0 ] → ⦃c : C N⦄ → Type 0\npast i = N\n\n\
              on : {A : Type 0} (φ : 𝔽) (d : C A) ⦃c : C A [ φ ↦ d ]⦄ → Type 0\non φ d = N\n\n";
    for (signature, left, goal, pastes) in [
        (
            "(d : C N) → both ⦃c = up⦄ ⦃c = d⦄",
            "t d =",
            "both ⦃c = up⦄ ⦃c = d⦄",
            true,
        ),
        (
            "(d : C N) → past 0 ⦃c = up⦄ ⦃c = d⦄",
            "t d =",
            "past 0 ⦃c = up⦄ ⦃c = d⦄",
            true,
        ),
        (
            "(d : C N) → Id Two (two ⦃c = up⦄ ⦃c = d⦄) (two ⦃c = d⦄)",
            "t d =",
            "Id Two (two ⦃c = up⦄ ⦃c = d⦄) (two ⦃c = d⦄)",
            true,
        ),
        ("(A : Type 0) ⦃c : C A⦄ → At A", "t A =", "At A", true),
        ("(A : Type 0) ⦃c : C A⦄ → Of A", "t A =", "Of A", true),
        ("{A : Type 0} ⦃c : C A⦄ (a : A) → f a", "t a =", "f a", true),
        (
            "(A : Type 0) ⦃c : C A⦄ (a : A) → Id (P A) bare (a + a)",
            "t A a =",
            "Id (P A) bare (a + a)",
            true,
        ),
        (
            "(A : Type 0) ⦃c : C A⦄ (i : 𝕀) → Id (P A) (loop i) bare",
            "t A i =",
            "Id (P A) (loop i) bare",
            true,
        ),
        (
            "(A : Type 0) ⦃c : C A⦄ → N → At A",
            "t A ⦃c⦄ = λ c.",
            "At A",
            true,
        ),
        ("(A : Type 0) ⦃c : C A⦄ → At A", "t A ⦃c⦄ =", "At A", true),
        ("At N", "t =", "At N", true),
        ("(A : Type 0) ⦃c : C A⦄ → At N", "t A =", "At N", true),
        ("⦃c : C N⦄ → At N ⦃c = up⦄", "t =", "At N ⦃c = up⦄", true),
        (
            "(p : P N) → Id N (elim p as (λ _. N) [ bare ↦ tag N ⦃c = up⦄ | a + b ↦ z | loop i ↦ tag N ⦃c = up⦄ ]) z",
            "t p =",
            "Id N (elim p as (λ x. N) [ bare ⦃c = c⦄ ↦ tag N ⦃c = up⦄ | ◌+◌ a ⦃c = c⦄ b ↦ 0 | loop ⦃c = c⦄ i ↦ tag N ⦃c = up⦄ ]) 0",
            true,
        ),
        (
            "(A : Type 0) ⦃a b : C A⦄ → At A ⦃c = a⦄",
            "t A =",
            "At A ⦃c = a⦄",
            false,
        ),
        ("(c : C N) → At N ⦃c = c⦄", "t _ =", "At N ⦃c = c⦄", false),
        ("(A : Type 0) ⦃p : IsSet A⦄ → In A", "t A =", "In A", true),
        ("⦃c : C N⦄ → At N ⦃c = c⦄", "t =", "At N ⦃c = c⦄", false),
        (
            "⦃a : C (M × M)⦄ ⦃b : C (N × N)⦄ → At (N × N) ⦃c = a⦄",
            "t =",
            "At (N × N) ⦃c = a⦄",
            false,
        ),
        (
            "(A B : Type 0) ⦃a : C (A × B)⦄ ⦃b : C (B × A)⦄ → At (B × A)",
            "t A B =",
            "At (B × A)",
            true,
        ),
        (
            "(A : Type 0) (φ : 𝔽) (d : C A) ⦃c : C A [ φ ↦ d ]⦄ → At A × on φ d",
            "t A φ d =",
            "At A × on φ d",
            true,
        ),
        ("(φ : 𝔽) → on φ up", "t φ =", "on φ up", true),
        (
            "(φ : 𝔽) ⦃c : C N [ φ ↦ up ]⦄ → At N ⦃c = c⦄ × At N ⦃c = up⦄",
            "t φ ⦃c⦄ =",
            "At N ⦃c = c⦄ × At N ⦃c = up⦄",
            true,
        ),
    ] {
        let last = |body: &str| {
            let mut c = check(format!("{CLASS}{UP}{at}t : {signature}\n{left} {body}\n"));
            c.decls.pop().expect("t")
        };
        let shown = last("?").goals.first().map(|it| it.goal_text());
        let stated = shown.as_deref().and_then(|it| it.split("(unfolded").next());
        assert_eq!(stated.map(str::trim_end), Some(goal), "{signature}");
        let pasted = last(&format!("let g : {goal} = ? in g"));
        assert_eq!(pasted.errors.is_empty(), pastes, "{goal}");
    }
}

/// A goal leaves out an instance with arguments for which the look-up finds an equal one. It writes one if another instance fits too, or fits alone.
#[test]
fn a_goal_leaves_out_a_parent_that_is_found_again() {
    let classes = "data N : Type 0 where\n  z : N\n\nrecord S {ℓ} (A : Type ℓ) : Type ℓ where\n  op : A → A → A\n\nrecord M {ℓ} (A : Type ℓ) : Type ℓ where\n  s : S A\n  e : A\n\n\
                   record G {ℓ} (A : Type ℓ) : Type ℓ where\n  m : M A\n\nrecord K {ℓ} (A : Type ℓ) : Type ℓ where\n  m : M A\n\n\
                   instance abbrev m_s {ℓ} : {A : Type ℓ} ⦃m : M A⦄ → S A\nm_s ⦃m⦄ = m.s\n\ninstance abbrev g_m {ℓ} : {A : Type ℓ} ⦃g : G A⦄ → M A\ng_m ⦃g⦄ = g.m\n\n\
                   instance abbrev k_m {ℓ} : {A : Type ℓ} ⦃k : K A⦄ → M A\nk_m ⦃k⦄ = k.m\n\ninfixl 6 ◌·◌\n◌·◌ {ℓ} : {A : Type ℓ} ⦃s : S A⦄ → A → A → A\n◌·◌ ⦃s⦄ = s.op\n\n\
                   instance g_l {ℓ} : {A : Type ℓ} ⦃g : G A⦄ → M (A × A)\ng_l ⦃g⦄ = record { s = record { op = λ a b. a }; e = (g.m.e, g.m.e) }\n\n\
                   instance pair {ℓ} : {A : Type ℓ} ⦃s : S A⦄ → S (A × A)\npair = record { op = λ a b. a }\n\n\
                   instance n_g : G N\nn_g = record { m = record { s = record { op = λ a b. a }; e = z } }\n\n\
                   instance abbrev n_s : S N\nn_s = n_g.m.s\n\n#? : N → N\n#? a = a\n\n";
    for (signature, left, goal) in [
        (
            "(A : Type 0) ⦃m : M A⦄ (a : A) → Id A (a · a) a",
            "t A a =",
            "Id A (a · a) a",
        ),
        (
            "(A : Type 0) ⦃g : G A⦄ (a : A) → Id A (a · a) a",
            "t A a =",
            "Id A (a · a) a",
        ),
        ("(a : N) → Id N (a · a) a", "t a =", "Id N (a · a) a"),
        (
            "(A : Type 0) ⦃g : G A⦄ ⦃k : K A⦄ (a : A) → Id A (◌·◌ ⦃s = m_s ⦃m = g_m⦄⦄ a a) a",
            "t A a =",
            "Id A (◌·◌ ⦃s = m_s ⦃m = g_m⦄⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃g : G A⦄ ⦃s : S (A × A)⦄ (a : A × A) → Id (A × A) (◌·◌ ⦃s = m_s ⦃m = g_l⦄⦄ a a) a",
            "t A a =",
            "Id (A × A) (◌·◌ ⦃s = m_s⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃m : M A⦄ ⦃s : S A⦄ (a : A) → Id A (◌·◌ ⦃s = m_s⦄ a a) a",
            "t A a =",
            "Id A (◌·◌ ⦃s = m_s⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃s : S A⦄ (a : A × A) → Id (A × A) (a · a) a",
            "t A a =",
            "Id (A × A) (a · a) a",
        ),
        (
            "(a : N) → Id N (◌·◌ ⦃s = n_s⦄ a a) (#? a)",
            "t a =",
            "Id N (a · a) (#? a)",
        ),
        (
            "(A : Type 0) ⦃s : S A⦄ (d : S N) (a : A) (n : N) → Id A (a · a) a × Id N (◌·◌ ⦃s = d⦄ n n) n",
            "t A d a n =",
            "Id A (a · a) a × Id N (◌·◌ ⦃s = d⦄ n n) n",
        ),
    ] {
        let last = |body: &str| {
            let mut c = check(format!("{classes}t : {signature}\n{left} {body}\n"));
            c.decls.pop().expect("t")
        };
        let shown = last("?").goals.first().map(|it| it.goal_text());
        let stated = shown.as_deref().and_then(|it| it.split("  (").next());
        assert_eq!(stated.map(str::trim_end), Some(goal), "{signature}");
        assert!(last(&format!("let g : {goal} = ? in g")).errors.is_empty());
    }
}

/// So do the two types of a mismatch.
#[test]
fn a_mismatch_leaves_out_what_is_found_again() {
    let text = "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\nt : Id N (tag (N × N)) z → N\nt e = e\n";
    let t = check(format!("{CLASS}{UP}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    assert!(said.contains("`Id N (tag (N × N)) 0`"), "{said}");
}

/// An instance from a block with parameters is found at those parameters.
#[test]
fn a_blocks_own_instance_is_found_again() {
    let text = "record M (A : Type 0) : Type 0 where\n  e : N\n\nmod _ (x : M N) where\n  instance abbrev d : ⦃m : M N⦄ → C N\n  d = record { tag = x.e }\n\n\
                \x20 t : ⦃m : M N⦄ → Id N (tag N) z\n  t = ?\n";
    let shown = check(format!("{CLASS}{text}"))
        .decls
        .pop()
        .expect("t")
        .goals[0]
        .goal_text();
    assert!(shown.starts_with("Id N (tag N) 0"), "{shown}");
}

/// `by`'s binder hides the `N` that tells `o` from `k`. The look-up computes it, so the goal leaves `o` out and reads back.
#[test]
fn a_goal_leaves_out_what_another_spelling_finds_too() {
    let text = "abbrev up : N → N\nup z = z\nup (s n) = s (up n)\n\ndata To (n : N) : Type 0 where\n  to : To n\n\n\
                record At (n : N) (u : To n) (A : Type 0) : Type 0 where\n  at : N\n\n\
                abbrev By : N → Type 0\nBy z = N\nBy (s n) = To z\n\nby : (n : N) ⦃o : At 1 to (By n)⦄ → N\nby n = z\n\n\
                t : ⦃k : (n : N) → At (up n) to (To z)⦄ ⦃o : At 1 to N⦄ → Id N (by 0 ⦃o = o⦄) z\nt ⦃k⦄ ⦃o⦄ = ?\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let shown = t.goals[0].goal_text();
    assert!(shown.starts_with("Id N (by 0) 0"), "{shown}");
    let back = "back : ⦃k : (n : N) → At (up n) to (To z)⦄ ⦃o : At 1 to N⦄ → Id N (by 0 ⦃o = o⦄) z → N\nback ⦃k⦄ ⦃o⦄ e = let x : Id N (by 0) 0 = e in z\n";
    let back = check(format!("{CLASS}{text}\n{back}"))
        .decls
        .pop()
        .expect("back");
    assert_eq!(back.status, Status::Admitted, "{:?}", back.errors);
}

/// [`check`], with no print read back.
fn check_by_the_rule(text: String) -> crate::session::Checked {
    antt_terms::with_large_stack(move |stack| {
        crate::elab::read_again::BY_THE_RULE.set(true);
        crate::session::check_file(&text, stack)
    })
}

/// The rule asks no look-up. It leaves out a candidate whose type is apart from the others' by its heads, and what it shows is read back.
#[test]
fn a_message_leaves_out_what_is_apart_from_the_rest() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nabbrev M : Type 0\nM = N\n\nF : Type 0 → Type 0\nF A = A\n\n";
    let pairs = "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\n";
    let any = "instance q : {A : Type 0} ⦃s : IsSet A⦄ → C A\nq = record { tag = z }\n\n";
    let field = "record D : Type 0 where\n  g : ⦃d : C (N × N)⦄ → N\n\ndata Dr (r : D) : Type 0 where\n  at : Dr r\n\n";
    let level = "record L {ℓ} (A : Type ℓ) : Type 0 where\n  it : N\n\ninstance lv {ℓ} : L (Unit {ℓ})\nlv = record { it = z }\n\n\
                 data Lt ⦃l : L (Unit {0})⦄ : Type 0 where\n  at : Lt\n\n";
    for (more, signature, left, wanted) in [
        ("", "At N", "t", "At N"),
        (
            field,
            "Dr (record { g = λ ⦃d⦄. tag N ⦃c = up⦄ })",
            "t",
            "Dr record {g = λ ⦃d⦄. tag N ⦃c = up⦄}",
        ),
        (level, "Lt", "t", "Lt ⦃l = lv {0}⦄"),
        ("", "(A : Type 0) ⦃c : C A⦄ → At A", "t A ⦃c⦄", "At A"),
        ("", "(A : Type 0) ⦃c : C A⦄ → At N", "t A ⦃c⦄", "At N"),
        (
            "",
            "(A B : Type 0) ⦃a : C A⦄ ⦃b : C B⦄ ⦃s : IsSet A⦄ → At B",
            "t A B ⦃a⦄ ⦃b⦄ ⦃s⦄",
            "At B",
        ),
        ("", "⦃c : C M⦄ → At N ⦃c = up⦄", "t ⦃c⦄", "At N ⦃c = up⦄"),
        ("", "⦃c : C M⦄ → At M ⦃c = c⦄", "t ⦃c⦄", "At M ⦃c = c⦄"),
        ("", "⦃c : C (F N)⦄ → At N", "t ⦃c⦄", "At N ⦃c = up⦄"),
        ("", "(c : C N) → At N ⦃c = c⦄", "t c", "At N ⦃c = c⦄"),
        (
            "",
            "⦃p : (i : 𝕀) → C (N × N)⦄ → At N ⦃c = up⦄",
            "t ⦃p⦄",
            "At N ⦃c = up⦄",
        ),
        (DOWN, "At N ⦃c = up⦄", "t", "At N ⦃c = up⦄"),
        (any, "At N", "t", "At N ⦃c = up⦄"),
        (
            pairs,
            "At (N × N)",
            "t",
            "At (N × N) ⦃c = p {A = N} ⦃c = up⦄⦄",
        ),
    ] {
        let last = |body: &str| {
            let text = format!("{CLASS}{UP}{at}{more}t : {signature}\n{left} = {body}\n");
            check_by_the_rule(text).decls.pop().expect("t")
        };
        let said = last("N").errors[0].message.to_string();
        assert!(said.contains(&format!("type `{wanted}`")), "{said}");
        let pasted = last(&format!("let g : {wanted} = at in g"));
        assert_eq!(pasted.status, Status::Admitted, "{wanted}");
    }
}

/// A variable that no clause binds is written, and told of, where a marked definition has its type too: left out, the text is refused.
#[test]
fn a_message_writes_an_unbound_variable_that_a_definition_rivals() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nrecord I (n : N) : Type 0 where\n  it : N\n\n\
              instance at_z : I z\nat_z = record { it = z }\n\ndata On (n : N) ⦃i : I n⦄ : Type 0 where\n  on : On n\n\n";
    let more = "data L {ℓ} (A : Type 0) : Type ℓ where\n  nil : L A\n\nrecord K {ℓ} (A : Type ℓ) : Type 0 where\n  it : N\n\n\
                instance high : K (L {1} N)\nhigh = record { it = z }\n\ndata In {ℓ} (A : Type ℓ) ⦃c : K A⦄ : Type 0 where\n  in' : In A\n\n\
                record U : Type 0 where\n  it : record {}\n\ninstance u : U\nu = record { it = record {} }\n\ndata Un (n : N) ⦃c : U⦄ : Type 0 where\n  un : Un n\n\n\
                record W (A : Type 0) : Type 0 where\n  it : A\n\ninstance wu : W U\nwu = record { it = u }\n\ninstance wn : W N\nwn = record { it = z }\n\n\
                data Wr (A : Type 0) ⦃c : W A⦄ : Type 0 where\n  wr : Wr A\n\n\
                axiom set : IsSet N\n\ninstance is_set : IsSet N\nis_set = set\n\ndata Se (A : Type 0) ⦃c : IsSet A⦄ : Type 0 where\n  se : Se A\n\n";
    for (binders, ty, shown) in [
        ("⦃c : C N⦄", "At N ⦃c = c⦄", "At N ⦃c = c⦄"),
        ("⦃c : I z⦄", "On z ⦃i = c⦄", "On 0 ⦃i = c⦄"),
        ("⦃c : IsSet N⦄", "Se N ⦃c = c⦄", "Se N ⦃c = c⦄"),
        ("⦃c d : C A⦄", "At A ⦃c = c⦄", "At A ⦃c = c⦄"),
        ("⦃c : C A⦄", "At A", "At A"),
        ("⦃c : I n⦄", "On n", "On n"),
        ("⦃c : IsSet A⦄", "Se A", "Se A"),
        ("⦃c : K (L {0} N)⦄", "In (L {0} N)", "In (L {0} N)"),
        ("⦃c : U⦄", "Un n ⦃c = c⦄", "Un n"),
        ("⦃c : W U⦄", "Wr U ⦃c = c⦄", "Wr U"),
        ("⦃c : W N⦄", "Wr N ⦃c = c⦄", "Wr N ⦃c = c⦄"),
    ] {
        let last = |left: &str, body: &str| {
            let signature = format!("(A : Type 0) (n : N) {binders} → {ty} → N");
            let text = format!("{CLASS}{UP}{at}{more}t : {signature}\nt A n {left}x = {body}\n");
            check(text).decls.pop().expect("t")
        };
        let said = last("", "x").errors[0].message.to_string();
        assert!(said.contains(&format!("has type `{shown}`")), "{said}");
        let written = shown.contains('⦃');
        assert_eq!(said.contains("first: `⦃name = …⦄`"), written, "{said}");
        let left = if written { "⦃c = c⦄ " } else { "" };
        let pasted = last(left, &format!("let g : {shown} = x in z"));
        assert!(pasted.errors.is_empty(), "{shown}: {:?}", pasted.errors);
    }
}

/// Two types that are compared lie in one universe, also while one of them waits for a look-up: the order of the arguments decides nothing.
