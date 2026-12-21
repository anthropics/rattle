















                            !followed && e.message.finding().contains("deep nesting"),
                            "{text:.40}: {e:?}"
                        ),
                        Err(e) => assert!(
                        Ok(_) => assert!(followed, "{text:.40}"),
                    .collect::<Vec<_>>()
                    .map(|l| (l.groups.len(), toks.text(&text, l.path).to_string()))
                    assert!(cst.uses().is_empty());
                    drop(cst);
                    let formatted = crate::fmt::format_cst(&text, &toks, &cst, stack);
                    let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                    match formatted {
                    }
                "those at the bottom too, in the order written"
                (cst.uses().iter())
                crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED).expect("parses");
                handled.expect("a thread").join().expect("no panic");
                let handled = on_a_small_stack.spawn_scoped(s, || {
                let on_a_small_stack = std::thread::Builder::new().stack_size(STACK);
                listed, want,
                });
            );
            assert_eq!(
            crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED).expect("parses");
            false,
            false,
            format!("abbrev f : N [ {} ↦ x ]\n", nest("(", "i = 0", ")")),
            format!("abbrev f : N [ {}i = 0 ↦ x ]\n", "i = 0 ∨ ".repeat(60_000)),
            format!("abbrev f : N\nf = {}\n", nest("(", "x", ")")),
            format!("abbrev f : Type (0{})\n", " + 1".repeat(60_000)),
            format!("abbrev f : Type ({}0)\n", "0 ⊔ ".repeat(60_000)),
            format!("{}abbrev f : N\n", "mod _ where ".repeat(60_000)),
            let (toks, cst) =
            let listed = listed.expect("a thread").join().expect("no panic");
            let listed = on_a_small_stack.spawn_scoped(s, || {
            let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
            let want = [(0, "A"), (deep, "x"), (deep, "y")].map(|(n, s)| (n, s.to_string()));
            std::thread::scope(|s| {
            true,
            true,
            true,
            true,
            });
            });
        "B.{".repeat(deep),
        "parse changed"
        "use A\nuse {}x, y{}\n",
        "}".repeat(deep)
        (
        (
        (
        (
        (
        (
        (format!("abbrev f : Type {}\n", nest("(", "0", ")")), true),
        ),
        ),
        ),
        ),
        ),
        ),
        .unwrap_or_else(|e| panic!("reparse: {}\n{out}", e.render(&out)));
        .unwrap_or_else(|e| panic!("{}", e.render(NAT)));
        // (the tree is dropped on the large stack)
        drop(cst);
        Err(e) => panic!("{}", e.render(NAT)),
        for (text, followed) in texts {
        format!("{}{inner}{}", open.repeat(60_000), close.repeat(60_000))
        let (toks, cst) =
        Ok(x) => x,
        sexp::file(&out, &t2, &c2),
        sexp::file(NAT, &t1, &c1),
        std::thread::scope(|s| {
        }
        });
    );
    );
    // a text, and whether the formatter gets through it on this stack
    ];
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(s.starts_with("(file (data ℕ"), "{s}");
    assert_eq!(
    assert_eq!(out, again, "not idempotent");
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    eprintln!("-----\n{out}-----");
    eprintln!("{s}");
    let (t1, c1) = parse_file(NAT, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (t2, c2) = parse_file(&out, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, cst) = match parse_file(NAT, antt_terms::StackBudget::UNLIMITED) {
    let again = crate::fmt::format(&out, antt_terms::StackBudget::UNLIMITED)
    let deep = 200_000;
    let nest = |open: &str, inner: &str, close: &str| {
    let out = crate::fmt::format(NAT, antt_terms::StackBudget::UNLIMITED)
    let s = sexp::file(NAT, &toks, &cst);
    let text = format!(
    let texts = [
    });
    });
    };
    };
  [ zero        ↦ sym (+-idr n)
  assoc : (x y z : A) → (x · y) · z ≡ x · (y · z)
  go : {k : ℕ} → A → Vec A k → A
  go x (y ∷ ys) = go y ys
  go x []       = x
  suc  : ℕ → ℕ
  true false : Bool
  zero : ℕ
  | suc (k → h) ↦ ap suc h ∙ sym (+-suc n k) ]
  ε     : A
  ◌·◌   : A → A → A
";
#[test]
#[test]
#[test]
#[test]
+-comm m n = elim m
+-idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A syntax tree read on a large stack is handled on a small one: the formatter formats it or
/// recursion down the groups overflows this thread, which aborts the test run.)
/// refuses it for its depth, its imports are listed, and it is freed.
/// The leaves of a `use` line read on a large stack are listed on a small one, however deep its groups nest. (A
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
abbrev +-idr : (m : ℕ) → m + zero ≡ m
abbrev Fiber {ℓ} : {A B : Type ℓ} → (A → B) → B → Type ℓ
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
abbrev pred : ℕ → ℕ
abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
abbrev vlast {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
abbrev ◌+◌ : ℕ → ℕ → ℕ
const NAT: &str = "\
data Bool : Type 0 where
data ℕ : Type 0 where
Fiber {A = A} f b = (a : A) × f a ≡ b
fn a_deep_syntax_tree_is_handled_on_a_small_stack() {
fn formats_the_surface_page() {
fn parses_the_surface_page() {
fn the_leaves_of_deeply_nested_groups_are_listed_on_a_small_stack() {
infixl 6 ◌+◌
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
pred = elim [ zero ↦ zero | suc n ↦ n ]
record Monoid {ℓ} (A : Type ℓ) : Type ℓ where
suc m + n = suc (m + n)            -- clauses are sugar for elim
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]
use crate::parse_file;
use super::sexp;
vlast (x ∷ xs) = go x xs  where
zero  + n = n
}
}
}
}
