















            "refl",
            "the pattern `refl` binds a new variable, hiding the definition `refl`: only a constructor can be matched"
        "f : (ℕ → ℕ) → ℕ\nf (suc n) = zero\n",
        "f : (ℕ → ℕ) → ℕ\nf Two.yes = zero\n",
        "f : (ℕ → ℕ) → ℕ\nf yes = yes zero\n",
        "f : Two → ℕ\nf yes = f\nf no = zero\n",
        "f : {n : ℕ} → ℕ → ℕ\nf {m = zero} k = k\n",
        "f : ℕ × (ℕ → ℕ) → ℕ\nf (a, yes) = yes a\n",
        "f : ℕ → ℕ\nf n = elim n [ yes ↦ zero | suc m ↦ m ]\n",
        "f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc yes ↦ yes ]\n",
        "f : ℕ → ℕ\nf yes = yes\n",
        "mutual\n  a : (n m : ℕ) → n ≡ m → m ≡ n\n  a n m refl = refl\n\n  b : ℕ → ℕ\n  b n = n\n",
        "mutual\n  data Tree : Type 0 where\n    leaf : Tree\n    node : Forest → Tree\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\nbad : ℕ\nbad = bad\n\nmutual\n  sizeT : Tree → ℕ\n  sizeT leaf = bad\n  sizeT (node f) = sizeF f\n\n  sizeF : Forest → ℕ\n  sizeF nil = zero\n  sizeF (cons refl f) = sizeF f\n",
        "s : (n m : ℕ) → n ≡ m → n ≡ m\ns n m refl = refl\n\nt : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n\nu : ℕ → ℕ → ℕ\nu zero p = u\nu (suc k) p = p\n",
        "{:?}",
        "{:?}",
        "{said:?} {:?}",
        "{said:?}"
        (decl(&c, "sizeT").status, decl(&c, "sizeF").status),
        (Status::Skipped, Status::Rejected),
        )]
        .collect()
        .collect()
        .filter(|(_, words)| words.contains("binds a new variable, hiding"))
        .filter(|(_, words)| words.contains("binds no variable"))
        .find(|d| d.name == name)
        .map(|(at, words)| (at.text(src), words.as_str()))
        .map(|(at, words)| (at.text(src), words.as_str()))
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
        [(
        antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)));
        assert!(matched(&src, f).is_empty(), "{text}: {:?}", f.notes);
        assert!(words.contains(advice), "{text}: {words}");
        assert_eq!(f.status, Status::Rejected, "{text}");
        assert_eq!(f.status, Status::Rejected, "{text}");
        assert_eq!(matched(&src, f), [("yes", whole)], "{text}: {:?}", f.errors);
        check("g : ℕ → ℕ\ng n = go n n\n  where\n    go : ℕ → ℕ → ℕ\n    go refl m = refl m\n");
        decl(&c, "bad").errors
        decl(&c, "g").errors
        decl(&c, "g").status,
        decl(&c, "sizeT").errors
        let (src, c) = check(&format!("{TWO}{text}"));
        let (src, c) = check(&format!("{TWO}{text}"));
        let advice = "`yes` is a constructor, so a variable wants another name";
        let f = decl(&c, "f");
        let f = decl(&c, "f");
        let words = f.errors[0].message.to_string();
        said.len() == 1 && said[0].0 == "refl",
        said.len() == 1 && said[0].1.contains("hiding the data type `ℕ`"),
        Status::Skipped,
        told(&src, t),
    "data Two : Type 0 where\n  no yes : Two\n\ndata Three : Type 0 where\n  no mid : Three\n\n";
    (c.decls.iter())
    (d.notes.iter())
    (d.notes.iter())
    (text, checked)
    );
    );
    );
    );
    );
    );
    );
    );
    // (nor a `mutual` block that was not checked, one member of which then counts as rejected, with no error of its own)
    // a constructor that wants arguments and is written bare may be a binder too
    ] {
    ] {
    assert!(
    assert!(
    assert!(c.decls.iter().all(|d| told(&src, d).is_empty()));
    assert!(said.len() == 1 && said[0].0 == "refl", "{said:?}");
    assert!(said.len() == 1 && said[0].0 == "suc", "{said:?}");
    assert!(said.len() == 1 && said[0].1.starts_with(begins), "{said:?}");
    assert!(told(&src, decl(&c, "b")).is_empty());
    assert!(told(&src, decl(&c, "g")).is_empty());
    assert!(told(&src, decl(&c, "k")).is_empty());
    assert!(told(&src, decl(&c, "s")).is_empty());
    assert!(told(&src, decl(&c, "u")).is_empty());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(decl(&c, "b").status, Status::Rejected);
    assert_eq!(decl(&c, "k").status, Status::Rejected);
    assert_eq!(decl(&c, "s").status, Status::Admitted);
    assert_eq!(decl(&c, "u").status, Status::Rejected);
    assert_eq!(t.status, Status::Rejected, "{:?}", t.errors);
    assert_eq!(told(&src, decl(&c, "f")).len(), 1);
    assert_eq!(told(&src, decl(&c, "t")).len(), 1);
    for text in [
    for text in [
    let (src, c) =
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check("a : ℕ → ℕ\na refl = nowhere\n\nb : ℕ → ℕ\nb n = b\n");
    let (src, c) = check("bad : ℕ\nbad = bad\n\ng : (n m : ℕ) → n ≡ m → ℕ\ng n m refl = bad\n");
    let (src, c) = check("f : Type 0 → ℕ\nf ℕ = ℕ\n");
    let (src, c) = check("f : ℕ → ℕ → ℕ\nf zero refl = f\nf (suc n) refl = refl\n");
    let (src, c) = check("f : ℕ → ℕ\nf suc = zero\n");
    let (src, c) = check("mod _ (refl : ℕ) where\n  k : ℕ → ℕ\n  k refl = k\n");
    let (src, c) = check("t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n");
    let (src, c) = check(&format!("{TWO}f : ℕ → ℕ\nf no = no\n"));
    let begins = "`no` here is a constructor of `Three` and of `Two`, ";
    let checked =
    let said = matched(&src, decl(&c, "f"));
    let said = matched(&src, decl(&c, "f"));
    let said = told(&src, decl(&c, "f"));
    let said = told(&src, decl(&c, "g"));
    let said: Vec<_> = (c.decls.iter()).flat_map(|d| told(&src, d)).collect();
    let src = format!("{PRE}{text}");
    let t = decl(&c, "t");
    let text = src.clone();
    let whole = "`yes` here is a constructor of `Two`, so this pattern matches it and binds no variable. To bind a variable, use another name";
    }
    }
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A refused declaration is told how its patterns read a bare name that may have been meant otherwise ([`crate::scope::Admit::patterns_read`]):
//! a variable that hides an item, and a constructor where a refusal stands at it.
/// a constructor of an `elim` case, and where two data types have a constructor so spelled.
/// checked, because it depends on a refused one, is told nothing.
/// however many clauses bind it. One that means a variable there hides that variable, no item. And a declaration that was not
/// It is not told where nobody can have meant a variable, or where the refusal is about something else: a pattern that is meant and
/// Nothing is said of a declaration that is admitted, of a variable that hides nothing, or of a constructor, which is matched. What a
/// Of a type's name, of a `where` function's patterns, and once for a `mutual` block.
/// pattern with arguments; a name behind its data type; the head of an `elim` case, where no variable can stand.
/// pattern, a note there says what was read and what to do: at a type that is no data type, at another data type, in a tuple, under
/// refused declaration bound is not said of the next, also where the first fell in scope checking. A spelling is told once,
/// so the refusal speaks of the variable's type. A note at the pattern says what was read.
/// stands in a declaration refused elsewhere; a refusal at the pattern that is not about its fit (a label that the function lacks); a
/// The notes of `d` that tell of a pattern read as a constructor, each with the text at its place.
/// The notes of `d` that tell of a pattern's variable, each with the text at its place.
/// Whoever names a binder `yes` while a constructor `yes` is in scope has written a constructor pattern. Where the refusal stands at that
/// Whoever writes `refl` in a pattern at a path type may mean a match. It is a variable, and the `refl` on the right is that variable,
abbrev refl : {A : Type 0} {a : A} → a ≡ a
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
const PRE: &str = "\
const TWO: &str =
data ℕ : Type 0 where
fn a_constructor_pattern_is_told_of_only_where_the_refusal_stands_at_it_and_a_variable_could() {
fn a_refusal_at_a_bare_constructor_pattern_is_told_that_it_binds_no_variable() {
fn a_refused_clause_is_told_of_the_variable_that_hides_a_definition() {
fn check(text: &str) -> (String, Checked) {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn it_is_told_of_a_refusal_alone_and_of_that_declarations_own_patterns() {
fn it_is_told_of_whatever_item_the_variable_hides_and_wherever_the_pattern_stands() {
fn matched<'c>(src: &'c str, d: &'c DeclReport) -> Vec<(&'c str, &'c str)> {
fn told<'c>(src: &'c str, d: &'c DeclReport) -> Vec<(&'c str, &'c str)> {
infix 4 ◌≡◌
refl {a = a} = λ _. a
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
