// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type mismatch whose two types cannot be shown computed points at the place where conversion found them different
//! (`crate::elab::refused`).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

/// `Row b big` takes more steps to compute than a display has, so a type that holds it has no computed form to show.
const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  false true : Bool

abbrev T : Bool → Type 0
T false = ⊥
T true = Unit {0}

abbrev ten : ℕ → ℕ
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

-- (`none n` gives each row a call of its own: with `zero` the rows would share their sums)
abbrev none : ℕ → ℕ
none n = zero

data Counted : ℕ → Type 0 where
  counted : (n : ℕ) → Counted n

abbrev Row : Bool → ℕ → Type 0
Row b zero = ⊥
Row b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Counted (times (suc n) (ten (ten (none n)))) × Row b n

abbrev big : ℕ
big = times (ten zero) (ten zero)

data Box : ℕ → Type 0 where
  box : (n : ℕ) → Box n

data Two (A B : Type 0) : Type 0 where
  two : A → B → Two A B

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
    })
}

/// The words of `name`'s type mismatch.
fn mismatch(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    e.message.to_string()
}

const SILENT: &str = "what the two types compute to is not shown";
const POINTS: &str = "compared part by part, the two types first differ ";

/// The clause that points, from [`POINTS`] on, if the message has one. Beside long types it leads.
fn points(said: &str) -> Option<&str> {
    let at = said.find(POINTS)?;
    let clause = &said[at + POINTS.len()..];
    if at == 0 {
        clause.split("; ").next()
    } else {
        Some(clause)
    }
}

/// The two types differ in one number, beside a part that cannot be computed. The pair is shown, the right way round.
#[test]
fn the_pair_at_which_conversion_refused_is_shown() {
    let c = check(
        "f : (b : Bool) → Two (Row b big) (Box zero) → Two (Row b big) (Box (suc zero))
f b x = x
",
    );
    let said = mismatch(&c, "f");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(
        points(&said),
        Some("where one has `1` (expected) and the other has `0` (found)"),
        "{said}"
    );
}

/// Long types that have no normal form within the display's steps, but can be shown computed: the pair is found in what is shown.
#[test]
fn the_pair_is_told_of_long_types_that_are_shown_with_no_normal_form() {
    let c = check(
        "abbrev Waits : Bool → ℕ → Type 0
Waits b zero = ⊥
Waits b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Waits b n

f : (b : Bool) → Two (Waits b big) (Box zero) → Two (Waits b big) (Box (suc zero))
f b x = x
",
    );
    let said = mismatch(&c, "f");
    assert!(
        said.contains("differ only where one has `1` (expected) and the other has `0` (found)"),
        "{said}"
    );
}

/// A half that cites a block's `abbrev` by its twin is shown like any other. No text can name a twin, but none has to: a refusal outside
/// the block prints the `abbrev`'s body in its place.
#[test]
fn a_pair_that_cites_a_twin_is_shown() {
    let c = check(
        "mod _ (f : ℕ → ℕ) (w : Box zero) where
  abbrev wrap : ℕ → ℕ
  wrap n = f n

  lem : (b : Bool) (p : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (wrap n))) → Two (Row b big) (Box (p (wrap n)))
  lem b p n x = x

t : (f : ℕ → ℕ) (w : Box zero) (b : Bool) (p q : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (f n))) → Two (Row b big) (Box (q (f n)))
t f w b p q n x = lem f w b p n x
",
    );
    let said = mismatch(&c, "t");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(
        points(&said),
        Some("where one has `q (f n)` (expected) and the other has `p (f n)` (found)"),
        "{said}"
    );
}

/// Under a binder that conversion went under, and with the clause's own names for the variables of the context, not the signature's. Where a half
/// shows such a binder, which the refusal's place does not bind, the sentence says beneath what the two stand.
#[test]
fn variables_have_the_names_that_the_refusal_gives_them() {
    let c = check(
        "h : (b : Bool) (p q : ℕ) → (ℕ → Two (Row b big) (Box p)) → ℕ → Two (Row b big) (Box q)
h b q p x = x

k : (b : Bool) → ((n : ℕ) → Two (Row b big) (Box n)) → (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "h")),
        Some("where one has `p` (expected) and the other has `q` (found)")
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some("where, beneath `(n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)")
    );
    // (and as data)
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        _ => None,
    });
    assert_eq!(beneath, Some("(n : ℕ)"));
}

/// The binders go out with the two halves among the report's terms, so that a program can paste `λ (n : ℕ) (v : Box n). suc n` at the refusal's place,
/// where `suc n` names nothing. A later binder's type is printed beneath the earlier ones. The refusal's two types stand beneath nothing.
#[test]
fn the_terms_of_the_pair_say_beneath_which_binders_they_stand() {
    let c = check(
        "k : (b : Bool) → ((n : ℕ) (v : Box n) → Two (Row b big) (Box n)) → (n : ℕ) (v : Box n) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    crate::report::beneath_json(&mut o, &e.message, &e.related);
    let said: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .collect();
    let beneath = Some("(n : ℕ) (v : Box n)");
    assert_eq!(said.len(), 4, "{said:?}");
    assert!(
        said[..2].iter().all(|(_, beneath)| beneath.is_none()),
        "{said:?}"
    );
    assert_eq!(said[2..], [("suc n", beneath), ("n", beneath)], "{said:?}");
}

/// A binder's type that shows a variable which the clause passes over cannot be pasted at the refusal's place. The data then has the binders' names alone, which a `λ` takes;
/// the sentence keeps the type, which tells its reader what the binder is.
#[test]
fn a_binders_type_that_shows_a_variable_which_the_clause_passes_over_is_left_out_of_the_data() {
    let c = check(
        "k : {M : Type 0} (b : Bool) → ((m : M) (n : ℕ) → Two (Row b big) (Box n)) → (m : M) (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some(
            "where, beneath `(m : M) (n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)"
        )
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        _ => None,
    });
    assert_eq!(beneath, Some("m n"));
}

/// A variable that only the pair shows, and that the clause passes over, is listed as not in scope. A binder that the pair stands beneath is not.
#[test]
fn a_variable_that_only_the_pair_shows_is_listed_as_not_in_scope() {
    let c = check(
        "abbrev W : {M : Type 0} → M → Bool → Type 0
W {M = M} m b = (n : ℕ) → Two (Row b big) (Two M (Box n))

k : {M : Type 0} (m : M) (b : Bool) → W m b → (n : ℕ) → Two (Row b big) (Box n)
k m b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some(
            "where, beneath `(n : ℕ)`, one has `Box n` (expected) and the other has `Two M (Box n)` (found)"
        )
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let listed: Vec<&str> = (d.errors.iter().flat_map(|e| &e.related))
        .filter_map(|r| match r {
            crate::elab::error::Related::NotInScope { name } => Some(&**name),
            _ => None,
        })
        .collect();
    assert_eq!(listed, ["M"]);
}

/// What stands beneath must itself be fit to paste, as the two halves are.
/// A type is spelled as the sentence spells a term: a call of an abbrev that is stuck is shown as that call, not as the raw eliminator that it computes to.
/// A name that is a reserved word is escaped, as a text writes it, and one that stands escaped already is not escaped twice.
#[test]
fn the_binders_are_spelled_as_a_text_spells_them() {
    for (binders, n, beneath) in [
        (
            "(m : ℕ) (v : T (odd m b))",
            "m",
            "(m : ℕ) (v : T (odd m b))",
        ),
        ("(m : ℕ) (v : Row b m)", "m", "(m : ℕ) (v : Row b m)"),
        ("(«in» : ℕ)", "«in»", "(«in» : ℕ)"),
        ("(«use» : ℕ)", "«use»", "(«use» : ℕ)"),
        ("(max_len : ℕ)", "max_len", "(max_len : ℕ)"),
    ] {
        let c = check(&format!(
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box {n})) → {binders} → Two (Row b big) (Box (suc {n}))
k b x = x
"
        ));
        let said = format!(
            "where, beneath `{beneath}`, one has `suc {n}` (expected) and the other has `{n}` (found)"
        );
        assert_eq!(points(&mismatch(&c, "k")), Some(&*said), "{binders}");
    }
}

/// A type that cannot be pasted is not given as if it could: the binders are then their names alone, in the sentence and in the data. Such is a type that
/// holds a mark, for a name that the place cannot write or on a name that a nearer one hides, one that names a definition which antt lifted out and no
/// text can name, and one that antt does not write out. (No text here reaches the marks `x@1` and `_@0`.)
#[test]
fn a_type_that_cannot_be_pasted_leaves_the_names_alone() {
    let k = |binders: &str| {
        format!(
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box n)) → {binders} → Two (Row b big) (Box (suc n))
k b x = x
"
        )
    };
    let told = |c: &Checked| {
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        let data = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            _ => None,
        });
        (points(&mismatch(c, "k")).map(str::to_string), data)
    };
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    let alone = |names: &str| {
        (
            Some(format!("where, beneath the binders `{names}`, {pair}")),
            Some(names.to_string()),
        )
    };
    // a mark: `W3` is a public abbrev of `S`, which is private to another module. (The road that this text takes is a gap, and not the rule: the abbrev
    // stands in a module below `S`'s, and a private type of a module above is not looked at yet. When that is cured this
    // text is refused, and this part wants another road or goes.)
    let src = format!("from A.M.C use W3\n\n{PRE}{}", k("(n : ℕ) (v : W3)"));
    let c = antt_terms::with_large_stack(move |stack| {
        let m = "pub mod C\n\ndata S : Type 0 where\n  s0 : S\n";
        let below = "from A.M use S\n\nabbrev pub W3 : Type 0\nW3 = S\n";
        let files = [("A.M", m), ("A.M.C", below)].map(|(n, t)| (n.to_string(), t.to_string()));
        let modules = &mut MemoryModules(files.into_iter().collect());
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
    });
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(told(&c), alone("n v"));
    // (In `G i m`'s record type the label `i` hides the dimension, and the type mentions `m`, which stands after it. The field's binder gives way, and that can be pasted.)
    let c = check(
        "At : 𝕀 → ℕ → Type 0
At j m = ℕ

abbrev G : 𝕀 → ℕ → Type 0
G j m = record { i : ℕ ; y : At j m }

k : (i : 𝕀) (m : ℕ) → ((r : G i m) (n : ℕ) → Two (Row true big) (Box n)) → (r : G i m) (n : ℕ) → Two (Row true big) (Box (suc n))
k i m y = y
",
    );
    let typed = "(r : record {i as i' : ℕ; y : At i m}) (n : ℕ)";
    assert_eq!(told(&c).1.as_deref(), Some(typed));
    // (so too where it hides a term)
    let c = check(
        "abbrev G : ℕ → Type 0
G n = record { x : ℕ ; y : Box n }

k : (x : ℕ) → ((r : G x) (n : ℕ) → Two (Row true big) (Box n)) → (r : G x) (n : ℕ) → Two (Row true big) (Box (suc n))
k x y = y
",
    );
    let typed = "(r : record {x as x' : ℕ; y : Box x}) (n : ℕ)";
    assert_eq!(
        told(&c),
        (
            Some(format!("where, beneath `{typed}`, {pair}")),
            Some(typed.to_string())
        )
    );
    // a lifted name: what `unfold … in` makes
    let c = check(&format!(
        "infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev U : ℕ → Type 0
U m = unfold ◌+◌ in Box (m + zero)

{}",
        k("(n : ℕ) (v : U n)")
    ));
    assert_eq!(told(&c), alone("n v"));
    // a type that antt does not write out
    let c = check(&format!(
        "abbrev Dbl : ℕ → Type 0
Dbl zero = ℕ
Dbl (suc n) = Dbl n × Dbl n

{}",
        k("(v : Dbl big) (n : ℕ)")
    ));
    assert_eq!(told(&c), alone("v n"));
}

/// The three ways in which the binders are written otherwise than by name and type. None of them arises in `lib` or the ports, so only these texts hold
/// them. A binder that has no name and that nothing shows is written `_`. Where the types take more than the sentence has room for, the sentence has the
/// names alone, which a `λ` takes too, and the data has the types. Where a type is cut, both have the names alone.
#[test]
fn the_binders_where_a_name_or_a_type_is_wanting() {
    let beneath_of = |c: &Checked| {
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            _ => None,
        })
    };
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    // no name
    let c = check(
