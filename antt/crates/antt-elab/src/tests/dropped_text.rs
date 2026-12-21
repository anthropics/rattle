// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! All text that antt reads reaches the kernel: in an item, or, if it is dropped, in a question of its own.
//!
//! **How a test here sees it.** Under a [`TheDoorLies`], [`KERNEL_ONLY_FACE`] is text that only the kernel refuses.

use super::{
    HONEST_AND_LIAR, KERNEL_ONLY_FACE, KERNEL_ONLY_PRE, KERNELS_KIND, KERNELS_WORDS, TheDoorLies,
};
use crate::session::check_file;
use crate::session::hooks::ASKED;

/// The faces of the honest twin: the `vin` in the second face is a right one.
const HONEST_FACE: &str = "i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (e.0 a)) true";

fn prelude() -> String {
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n{KERNEL_ONLY_PRE}\
         abbrev ign : {{X : Type 0}} → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nign p x = x\n\
         abbrev ignY : {{A X : Type 0}} → A → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nignY y p x = x\n\
         abbrev later : {{A R : Type 0}} → (A → R) → A → R\nlater k a = k a\n\
         record One : Type 0 where\n\
         abbrev ignU : {{X : Type 0}} → One → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nignU u p x = x\n\
         data F : ℕ → Type 0 where\n  mkF : (n : ℕ) → F n\n\
         abbrev apF : (F zero → ℕ) → ℕ\napF g = g (mkF zero)\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n\
         ◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\
         abbrev refl {{ℓ}} : {{A : Type ℓ}} {{x : A}} → x ≡ x\nrefl {{x = x}} = λ _. x\n\
         abbrev ap {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} (f : A → B) {{x y : A}} → x ≡ y → f x ≡ f y\nap f p = λ i. f (p i)\n\
         abbrev +-zero : (n : ℕ) → n + zero ≡ n\n+-zero zero = refl\n+-zero (suc n) = ap suc (+-zero n)\n\
         data P : ℕ → Type 0 where\n  mkP : (n : ℕ) → P n\n"
    )
}

/// A first error's kind and words.
type Said = Option<(crate::elab::error::ElabErrorKind, String)>;
/// The kernel's answers about dropped text from that byte on, since the last call.
fn answers_from(at: usize) -> Vec<&'static str> {
    let these = |it: &crate::session::hooks::Asked| {
        it.about == antt_tree::made::About::Dropped && it.at as usize >= at
    };
    ASKED
        .take()
        .into_iter()
        .filter(these)
        .map(|it| it.answer)
        .collect()
}

/// The first error of the prelude with `text` after it, while the door lies, and what the kernel answered about the dropped text of `text`.
fn under_the_lie(text: String) -> (Said, Vec<&'static str>) {
    antt_terms::with_large_stack(move |_| {
        let _lies = TheDoorLies::here();
        let pre = prelude();
        let alone = check_file(&pre, antt_terms::StackBudget::UNLIMITED);
        assert!(alone.accepted() && !alone.decls.is_empty(), "the prelude");
        ASKED.take();
        let c = check_file(&format!("{pre}{text}"), antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(
            c.decls.len() > alone.decls.len(),
            "the text's declarations are missing"
        );
        let said = (c.decls.iter())
            .find_map(|d| d.errors.first())
            .map(|e| (e.kind.clone(), e.message.finding()));
        (said, answers_from(pre.len()))
    })
}

/// At each kind of place the honest text is admitted, and the kernel refuses the bad text: in the item that holds it, or in a question.
#[test]
fn the_kernel_refuses_text_that_the_elaboration_takes() {
    // (the place, whether the text is in no item, the declaration around the faces)
    type Place = (&'static str, bool, fn(&str) -> String);
    let places: [Place; 16] = [
        // (`b`'s type names `j` and `p`: read back against the wrong level, it would not type)
        (
            "an annotation that names an entry whose type names others",
            false,
            |faces| {
                format!(
                    "abbrev G : 𝕀 → ℕ → Type 0\nG i n = F n\nabbrev useG : (i : 𝕀) (n : ℕ) → G i n → ℕ\nuseG i n g = zero\n\
                 abbrev da : (j : 𝕀) (unused : Bool) (p : (i : 𝕀) → ℕ) (b : G j (p j)) → F zero → ℕ\n\
                 da = λ j unused p b. λ (x : F (ign (λ i. [ {faces} ]) (useG j (p j) b))). zero\n"
                )
            },
        ),
        // (the annotation names `n` alone, `m` is needed through `n`'s definition, and `G2 n` is a type only because `n` is `zero`)
        (
            "an annotation that fits only through the values of lets",
            false,
            |faces| {
                format!(
                    "abbrev G2 : (k : ℕ) → F k → Type 0\nG2 k g = F zero\n\
                 abbrev dl : F zero → ℕ\n\
                 dl = let m : ℕ = zero in let n : ℕ = m in λ (x : G2 n (ign (λ i. [ {faces} ]) (mkF zero))). zero\n"
                )
            },
        ),
        // (`y`'s type is open until `later`'s last argument has been elaborated)
        (
            "an annotation that names an entry whose type is solved later",
            false,
            |faces| {
                format!(
                    "abbrev late : ℕ\nlate = later (λ y. apF (λ (x : F (ignY y (λ i. [ {faces} ]) zero)). zero)) zero\n"
                )
            },
        ),
        ("an annotation beneath a dimension", false, |faces| {
            format!(
                "abbrev q : (j : 𝕀) → F zero → ℕ\nq = λ j. λ (x : F (ign (λ i. [ {faces} ]) zero)). zero\n"
            )
        }),
        ("an annotation under an assumed face", false, |faces| {
            format!(
                "abbrev p : (i : 𝕀) → [ i = 0 ] → ℕ\np = λ i. [ i = 0 ↦ apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero) ]\n"
            )
        }),
        ("a typed λ binder's annotation", false, |faces| {
            format!("abbrev f : F zero → ℕ\nf = λ (x : F (ign (λ i. [ {faces} ]) zero)). zero\n")
        }),
        // (a blank at a type with one element is given that element only at the declaration's end)
        ("an annotation in which something is open", false, |faces| {
            format!("abbrev f : F zero → ℕ\nf = λ (x : F (ignU _ (λ i. [ {faces} ]) zero)). zero\n")
        }),
        ("an annotation in a data type's field", true, |faces| {
            format!(
                "data D : Type 0 where\n  d : P (apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero)) → D\n"
            )
        }),
        ("an annotation in a record's field", true, |faces| {
            format!(
                "record R : Type 0 where\n  r : P (apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero))\n"
            )
        }),
        ("a where helper's signature", false, |faces| {
            format!(
                "abbrev f : ℕ → ℕ\nf n = go (mkF zero) where\n  go : F (ign (λ i. [ {faces} ]) zero) → ℕ\n  go x = zero\n"
            )
        }),
        ("a later member's parameter type", true, |faces| {
            format!(
                "mutual\n  data T1 (x : F zero) : Type 0 where\n    c1 : T2 x → T1 x\n  \
                 data T2 (x : F (ign (λ i. [ {faces} ]) zero)) : Type 0 where\n    c2 : T2 x\n"
            )
        }),
        ("an entry of rw's list that is not applied", true, |faces| {
            format!(
                "abbrev s : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\n\
                 s f k = rw (+-zero, ign (λ i. [ {faces} ]) zero) refl\n"
            )
        }),
        (
            "an entry of simp's list that is not applied",
            true,
            |faces| {
                format!(
                    "abbrev s : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\n\
                 s f k = simp (+-zero, ign (λ i. [ {faces} ]) zero) refl\n"
                )
            },
        ),
        (
            "an annotation that calls the function being declared",
            false,
            |faces| {
                format!(
                    "z : ℕ → ℕ\nz zero = zero\n\
                     z (suc n) = later (λ (x : F (ign (λ i. [ {faces} ]) (z n))). zero) (mkF (z n))\n"
                )
            },
        ),
        (
            "an annotation in a member of a mutual function block",
            false,
            |faces| {
                format!(
                    "mutual\n  data T : Type 0 where\n    tl : T\n    tn : U → T\n  data U : Type 0 where\n    ul : U\n    un : T → U\n\
                     mutual\n  f : T → ℕ\n  f tl = apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero)\n  f (tn u) = g u\n  \
                     g : U → ℕ\n  g ul = zero\n  g (un w) = f w\n"
                )
            },
        ),
        // (spec §4.14: `mkF zero` is an `F (dbl zero)` only where `dbl` unfolds)
        (
            "an annotation that is a type only under the symbol of an unfolding line",
            false,
            |faces| {
                format!(
                    "dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
                     abbrev G3 : (k : ℕ) → F k → Type 0\nG3 k g = F zero\n\
                     mod _ (n : ℕ) where\n  abbrev du : (b : Bool) → F zero → F zero → ℕ\n  unfolding dbl\n  \
                     du = let y : F (dbl zero) = mkF zero in \
                     λ b. λ (x : G3 (dbl zero) (ign (λ i. [ {faces} ]) y)). λ (z : G3 (dbl zero) y). zero\n"
                )
            },
        ),
    ];
    // (every place is tried, and all that fail are told together)
    let mut wrong = Vec::new();
    for (place, dropped, text) in places {
        let (said, answers) = under_the_lie(text(HONEST_FACE));
        if said.is_some() || dropped && answers.is_empty() || answers.iter().any(|a| *a != "holds")
        {
            wrong.push(format!("{place}, honest: {said:?}; {answers:?}"));
        }
        let (said, answers) = under_the_lie(text(KERNEL_ONLY_FACE));
        // (the kernel's call names the part of its own statement first, which is left out)
        let as_it_should = (said.as_ref()).is_some_and(|(kind, said)| {
            *kind == KERNELS_KIND && said.contains(KERNELS_WORDS) && !said.contains("judge:")
        });
        if !as_it_should || answers.contains(&"refused") != dropped {
            wrong.push(format!("{place}, bad: {said:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The text with `honest ℕ Bool` for the `Bool` of its annotation; of a group, for the first binder's domain too.
fn lying(text: &str) -> String {
    if text.contains("(b x : Bool)") {
        return text.replace("Bool", "honest ℕ Bool");
    }
    let at = text.rfind(": Bool").expect("an annotation") + 2;
    format!("{}honest ℕ Bool{}", &text[..at], &text[at + 4..])
}

/// In a body the kernel itself holds a typed λ binder's annotation to the function's domain. The annotation stays in the
/// term, `λ x. let _ : A = x in b`, so the kernel refuses the item if it is handed another: the `let`'s variable has the domain for its type. So too for a
/// pattern with its type, `λ p. let _ : A = p in …`.
#[test]
fn the_kernel_holds_an_annotation_in_a_body_to_the_domain() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n\
                       abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f a = f a\n\n";
    // (a place; its text; and, for a pattern with its type, the annotation and the domain as they are printed)
    type Row = (&'static str, &'static str, Option<[&'static str; 2]>);
    let patterns: [Row; 5] = [
        (
            "a tuple pattern in a definition's body",
            "b4 : ℕ × ℕ → ℕ\nb4 = λ ((x , y) : Bool × ℕ). y\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a record's pattern in a definition's body",
            "b4 : record { a : ℕ } → ℕ\nb4 = λ (record { a = x } : record { a : Bool }). zero\n",
            Some(["record {a : Bool}", "record {a : ℕ}"]),
        ),
        (
            "a tuple pattern in an argument",
            "abbrev app2 : (ℕ × ℕ → ℕ) → ℕ\napp2 f = f (zero , zero)\n\nb4 : ℕ\nb4 = app2 (λ ((x , y) : Bool × ℕ). y)\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a tuple pattern as the second binder",
            "b4 : ℕ → ℕ × ℕ → ℕ\nb4 = λ n ((x , y) : Bool × ℕ). y\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a tuple pattern in a clause's right-hand side",
            "b4 : ℕ → ℕ × ℕ → ℕ\nb4 zero = λ ((x , y) : Bool × ℕ). y\nb4 (suc n) = λ x. n\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
    ];
    let places = [
        ("a definition's body", "b4 : ℕ → ℕ\nb4 = λ (x : Bool). x\n"),
        ("an argument", "b4 : ℕ\nb4 = app (λ (x : Bool). x) zero\n"),
        (
            "a clause's right-hand side",
            "b4 : ℕ → ℕ → ℕ\nb4 zero = λ (x : Bool). x\nb4 (suc n) = λ x. x\n",
        ),
        (
            "the second binder of a group",
            "b4 : Bool → ℕ → ℕ\nb4 = λ (b x : Bool). x\n",
        ),
        (
            "a case of an elim",
            "b4 : ℕ → ℕ → ℕ\nb4 n = elim n as (λ _. ℕ → ℕ) [ zero ↦ λ (x : Bool). x | suc k ↦ λ x. x ]\n",
        ),
        (
            "a where-bound function's body",
            "b4 : ℕ → ℕ\nb4 n = go n\n  where\n    go : ℕ → ℕ\n    go = λ (x : Bool). x\n",
        ),
    ];
    let mut wrong = Vec::new();
    let named = places.map(|(place, text)| (place, text, None));
    for (place, text, printed) in named.into_iter().chain(patterns) {
        let [ann, dom] = printed.unwrap_or(["Bool", "ℕ"]);
        let (src, lie) = (
            format!("{PRE}{text}"),
            format!("{HONEST_AND_LIAR}{PRE}{}", lying(text)),
        );
        let (plain, planted, answers) = antt_terms::with_large_stack(move |_| {
            let first = |src: &str| {
                let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "b4").expect("declared");
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            };
            let plain = first(&src);
            assert_eq!(first(&lie), None, "{lie}");
            let _lies = TheDoorLies::here();
            ASKED.take();
            (plain, first(&lie), answers_from(0))
        });
        // (as it is, the elaborator refuses the text, at the annotation)
        let by_the_elaborator = plain.as_ref().is_some_and(|(kind, said)| {
            *kind == crate::elab::error::ElabErrorKind::TypeMismatch
                && said.starts_with(&format!("this binder is annotated `{ann}` but the function's domain at this binder is `{dom}`"))
        });
        let by_the_kernel = planted.as_ref().is_some_and(|(kind, said)| {
            let mismatch = antt_terms::ErrorKind::TypeMismatch;
            *kind == crate::elab::error::ElabErrorKind::KernelRejected(mismatch)
                && said.contains(&format!("has type `{dom}` but is expected to have type `"))
                && said.contains("liar")
        });
        // (so it is no question that refuses)
        let every_question_holds = answers.iter().all(|a| *a == "holds");
        if !by_the_elaborator || !by_the_kernel || !every_question_holds {
            wrong.push(format!("{place}: {plain:?}; {planted:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// In a declared type the annotation is dropped, and the kernel's separate question holds it to the function's domain (s4 §4.16).
/// The question is whether `(x : domain) → let _ : annotation = x in annotation` is a type, which the kernel refuses if it is handed another annotation.
#[test]
fn the_kernels_question_holds_an_annotation_in_a_declared_type_to_the_domain() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n\
                       abbrev ap : (ℕ → Type 0) → ℕ → Type 0\nap F a = F a\n\n";
    let places = [
        (
            "a signature",
            "t : ap (λ (x : Bool). ℕ) zero → ℕ\nt = λ x. x\n",
        ),
        (
            "the second binder of a group in a signature",
            "t : (ap2 : (Bool → ℕ → Type 0) → Type 0) → ap2 (λ (b x : Bool). ℕ) → ℕ\nt = λ f x. zero\n",
        ),
        (
            "a tuple pattern's type in a signature",
            "abbrev ap3 : (ℕ × ℕ → Type 0) → Type 0\nap3 F = F (zero , zero)\n\nt : ap3 (λ ((x , y) : Bool × ℕ). ℕ) → ℕ\nt = λ x. x\n",
        ),
        (
            "a where-bound function's signature",
            "t : ℕ → ℕ\nt n = go n\n  where\n    go : ap (λ (x : Bool). ℕ) zero → ℕ\n    go x = x\n",
        ),
        (
            "a constructor's field",
            "data t : Type 0 where\n  c : ap (λ (x : Bool). ℕ) zero → t\n",
        ),
        (
            "a record's field",
            "record t : Type 0 where\n  f : ap (λ (x : Bool). ℕ) zero\n",
        ),
        (
            "a shared parameter",
            "mod _ (p : ap (λ (x : Bool). ℕ) zero) where\n  t : ℕ\n  t = p\n",
        ),
    ];
    let mut wrong = Vec::new();
    for (place, text) in places {
        let (src, lie) = (
            format!("{PRE}{text}"),
            format!("{HONEST_AND_LIAR}{PRE}{}", lying(text)),
        );
        let (plain, planted, answers) = antt_terms::with_large_stack(move |_| {
            let first = |src: &str| {
                let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "t").expect("declared");
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            };
            let plain = first(&src);
            assert_eq!(first(&lie), None, "{lie}");
            let _lies = TheDoorLies::here();
            ASKED.take();
            (plain, first(&lie), answers_from(0))
        });
        // (as it is, the elaborator refuses the text, at the annotation)
        let by_the_elaborator = plain.as_ref().is_some_and(|(kind, said)| {
            *kind == crate::elab::error::ElabErrorKind::TypeMismatch
                && said.starts_with("this binder is annotated `")
        });
        let by_the_kernel = planted.as_ref().is_some_and(|(kind, _)| {
            let mismatch = antt_terms::ErrorKind::TypeMismatch;
            *kind == crate::elab::error::ElabErrorKind::KernelRejected(mismatch)
        });
        // (and it is the question about the annotation that refuses)
        let the_question_refuses = answers.contains(&"refused");
        if !by_the_elaborator || !by_the_kernel || !the_question_refuses {
            wrong.push(format!("{place}: {plain:?}; {planted:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// What an annotation in a body is kept as, and where none is kept (spec §4.4). The kernel's items are told apart by what they mention: `K Mark` computes to `ℕ`,
/// so `Mark` stands in an item only if the annotation's own text does.
#[test]
fn an_annotation_is_kept_in_a_body_and_in_no_declared_type() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Mark : Type 0 where\n  mark : Mark\n\n\
                       abbrev K : Type 0 → Type 0\nK _ = ℕ\n\nabbrev ap : (ℕ → Type 0) → ℕ → Type 0\nap F a = F a\n\n\
                       abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f a = f a\n\n";
    let texts = [
        ("a body", true, "t : ℕ → ℕ\nt = λ (x : K Mark). x\n"),
        (
            "a tuple pattern's type in a body",
            true,
            "t : ℕ × ℕ → ℕ\nt = λ ((x , y) : K Mark × ℕ). x\n",
        ),
        (
            "a record's pattern's type in a body",
            true,
            "t : record { a : ℕ } → ℕ\nt = λ (record { a = x } : record { a : K Mark }). x\n",
        ),
        (
            "a tuple pattern's type in a declared type",
            false,
            "abbrev ap2 : (ℕ × ℕ → Type 0) → ℕ × ℕ → Type 0\nap2 F a = F a\n\nt : ap2 (λ ((x , y) : K Mark × ℕ). ℕ) (zero , zero)\nt = zero\n",
        ),
        (
            "an argument in a clause",
            true,
            "t : ℕ → ℕ\nt n = app (λ (x : K Mark). x) n\n",
        ),
        (
            "a let's written type in a body",
            true,
            "t : ℕ\nt = let T : Type 0 = ap (λ (x : K Mark). ℕ) zero in zero\n",
        ),
        (
            "a signature",
            false,
            "t : ap (λ (x : K Mark). ℕ) zero → ℕ\nt = λ x. x\n",
        ),
        (
            "a where-bound function's signature",
            false,
            "t : ℕ → ℕ\nt n = go n\n  where\n    go : ap (λ (x : K Mark). ℕ) zero → ℕ\n    go x = x\n",
        ),
        (
            "a constructor's field",
            false,
            "data t : Type 0 where\n  c : ap (λ (x : K Mark). ℕ) zero → t\n",
        ),
        (
            "a record's field",
            false,
            "record t : Type 0 where\n  f : ap (λ (x : K Mark). ℕ) zero\n",
        ),
        (
            "a shared parameter",
            false,
            "mod _ (p : ap (λ (x : K Mark). ℕ) zero) where\n  t : ℕ\n  t = p\n",
        ),
    ];
    let mut wrong = Vec::new();
    for (place, kept, text) in texts {
        let src = format!("{PRE}{text}");
        let (errors, mentions) = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let at = c
                .decls
                .iter()
                .position(|d| d.name == "t")
                .expect("declared");
            let errors: Vec<String> = (c.decls[at].errors.iter())
                .map(|e| e.message.to_string())
                .collect();
