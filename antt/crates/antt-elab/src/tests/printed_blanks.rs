// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank as antt prints it, `?0 k` and `?ℓ3`, is read as a blank, and `_` is read as a level and where a type is read: a goal
//! that shows a blank can be pasted back.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

same {ℓ} : (A : Type ℓ) → A → A
same A a = a

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    with_flag(src, false, f)
}

/// `allow_holes`: `antt check --allow-holes`.
fn with_flag<R: Send + 'static>(
    src: &str,
    allow_holes: bool,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| {
        f(&check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        ))
    })
}

/// The kinds of `name`'s refusals; none if it is admitted.
fn refused(c: &Checked, name: &str) -> Vec<EK> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    d.errors.iter().map(|e| e.kind.clone()).collect()
}

/// `name` is admitted. (That it has no error would not say so: an unsolved declaration has none.)
#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let owed: Vec<_> = d.obligations.iter().map(|o| &o.origin.describe).collect();
    assert_eq!(
        d.status,
        Status::Admitted,
        "{name}: {} {owed:?}",
        said(c, name)
    );
}

fn said(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    (d.errors.iter().map(|e| e.message.to_string()))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Bare, and applied to variables, a dimension among them: each is the blank, which the type of `v` decides.
#[test]
fn a_printed_blank_is_read_with_the_variables_that_it_is_applied_to() {
    let src = "\
bare : (k : ℕ) → Vec ℕ k → Vec ℕ k
bare k v = let h : Vec ℕ ?0 = v in h

applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied k v = let h : Vec ℕ (?12 k v) = v in h

to-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
to-a-dimension k v i = let h : Vec ℕ (?0 k i) = v in h
";
    with(src, |c| {
        for name in ["bare", "applied", "to-a-dimension"] {
            admitted(c, name);
        }
    });
}

/// An argument that is more than a variable is typed, and kept in the term for the kernel to type; the whole is still the blank alone
/// (as the rule now stands). The texts have the shapes of the goals of `port/collections`:
/// a function's blank at `n` and at `suc n`; a motive's, as a type, with a second argument that holds another blank; a projection of a variable.
#[test]
fn applied_to_more_than_variables_it_is_the_blank_and_they_are_typed() {
    let src = "\
a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-term k v = let h : Vec ℕ (?0 (suc k)) = v in h

an-item : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-item k v = let h : Vec ℕ (?0 zero) = v in h

at-two-places : {β : Type 0} → (r : β → β → Type 0) → (f : ℕ → β) → ((n : ℕ) → r (f n) (f (suc n))) → (n : ℕ) → r (f n) (f (suc n))
at-two-places {β} r f h = let hh : (n : ℕ) → r (?0 β r f h n) (?0 β r f h (suc n)) = h in hh

step : {n : ℕ} → Vec ℕ n → Vec ℕ n
step v = v

as-a-type : (M : (k : ℕ) → Vec ℕ k → Type 0) → (s : (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))) → (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))
as-a-type M s = let hh : (k : ℕ) → (v : Vec ℕ k) → ?29 M s k v → ?29 M s (suc k) (step {n = ?28 M s k v} (cons k zero v)) = s in hh

a-projection : (p : ℕ × ℕ) → (f : ℕ → ℕ) → Vec ℕ (f p.0) → Vec ℕ (f p.0)
a-projection p f v = let h : Vec ℕ (?14 p f v p.0) = v in h
";
    with(src, |c| {
        for name in [
            "a-term",
            "an-item",
            "at-two-places",
            "as-a-type",
            "a-projection",
        ] {
            admitted(c, name);
        }
    });
}

/// No text is dropped unchecked: an ill-typed argument is refused at its own place, with the refusal that such a term gets anywhere. So is one
/// that has parts and whose type cannot be synthesized. A literal inside an argument is typed with it, also beside a literal that is passed over.
#[test]
fn an_argument_of_a_printed_blank_that_has_to_be_typed_and_cannot_be_is_refused() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

ill-typed : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill-typed k v = let h : Vec ℕ (?0 (suc true)) = v in h

as-a-type : (A : Type 0) → A → A
as-a-type A a = let h : ?0 A a (suc true) = a in h

a-function : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-function k v = let h : Vec ℕ (?0 k (λ x. x)) = v in h

a-text-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-text-inside k v = let h : Vec ℕ (?0 k (suc \"ab\")) = v in h

beside-a-literal : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-literal k v = let h : Vec ℕ (?0 0 (suc true)) = v in h

a-cofibration : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-cofibration k v i = let h : Vec ℕ (?0 k (i = 0)) = v in h

a-dimension-behind-a-let : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-dimension-behind-a-let k v i = let h : Vec ℕ (?0 k (let a : ℕ = zero in i)) = v in h
";
    with(src, |c| {
        assert_eq!(
            refused(c, "ill-typed"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "ill-typed")
        );
        assert_eq!(
            refused(c, "as-a-type"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "as-a-type")
        );
        assert_eq!(
            refused(c, "a-function"),
            [EK::CannotInfer],
            "{}",
            said(c, "a-function")
        );
        assert_eq!(
            refused(c, "a-text-inside"),
            [EK::TypeMismatch],
            "{}",
            said(c, "a-text-inside")
        );
        assert_eq!(
            refused(c, "beside-a-literal"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "beside-a-literal")
        );
        assert_eq!(
            refused(c, "a-cofibration"),
            [EK::ExpectedType],
            "{}",
            said(c, "a-cofibration")
        );
        assert_eq!(
            refused(c, "a-dimension-behind-a-let"),
            [EK::ExpectedType],
            "{}",
            said(c, "a-dimension-behind-a-let")
        );
    });
}

/// A numeral or an end of the interval among the arguments is passed over as a variable is. Its meaning would come from the type of the blank's
/// parameter, which the text does not show. One inside a larger argument is typed with it. The last two are goals as antt prints them.
#[test]
fn a_numeral_or_an_end_among_the_arguments_of_a_printed_blank_is_passed_over() {
    let src = "\
data Two : ℕ → ℕ → Type 0 where
  two : (m n : ℕ) → Two m n

a-numeral : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-numeral k v = let h : Vec ℕ (?0 k 7) = v in h

an-end : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-end k v = let h : Vec ℕ (?0 k 0) = v in h

beside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-term k v = let h : Vec ℕ (?0 1 (suc k) 0) = v in h

inside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
inside-a-term k v = let h : Vec ℕ (?0 k (suc 7)) = v in h

as-a-type : (A : Type 0) → A → A
as-a-type A a = let h : ?0 A a 1 = a in h

under-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
under-a-dimension k v i = let h : Vec ℕ (?2 k i 1) = v in h

at-the-root : (k : ℕ) → Two k zero
at-the-root k = let h : Two (?0 k 0) 0 = two k zero in h

bound-by-a-let : (k : ℕ) → Two k k
bound-by-a-let k = let h : (let b : ℕ = ?0 k 0 in Two b b) = two k k in h
";
    with(src, |c| {
        for name in [
            "a-numeral",
            "an-end",
            "beside-a-term",
            "inside-a-term",
            "as-a-type",
            "under-a-dimension",
            "at-the-root",
            "bound-by-a-let",
        ] {
            admitted(c, name);
        }
    });
}

/// The argument does not decide the blank, which is what the expected type makes of it, whatever it was printed at.
#[test]
fn an_argument_of_a_printed_blank_does_not_decide_the_blank() {
    let src = "\
f : (k : ℕ) → Vec ℕ (suc k) → Vec ℕ (suc k)
f k v = let h : Vec ℕ (?0 k zero) = v in h
";
    with(src, |c| admitted(c, "f"));
}

/// A hole inside such an argument is a hole of the declaration, and so is a probe inside it or for the whole of it: none is lost.
#[test]
fn a_hole_or_a_probe_in_an_argument_of_a_printed_blank_is_a_goal() {
    let src = "\
a-hole-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole-inside k v = let h : Vec ℕ (?0 (suc ?x)) = v in h

a-probe-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe-inside k v = let h : Vec ℕ (?0 (suc {! k !})) = v in h

a-probe : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe k v = let h : Vec ℕ (?0 k {! suc k !}) = v in h
";
    with_flag(src, true, |c| {
        for name in ["a-hole-inside", "a-probe-inside", "a-probe"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.goals.len(), 1, "{name}: {:?}", d.goals);
            assert!(d.errors.is_empty(), "{name}: {}", said(c, name));
        }
    });
}

/// It is read where a written `let` is: after the rules that go by the expected type alone. So under a hypothesis that can never hold the
/// arguments are passed over with the rest, and under one that can they are typed under it.
#[test]
fn at_a_partial_type_its_arguments_are_read_under_the_hypothesis() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

never : [ 0 = 1 ] → ℕ
never = ?0 (suc true)

under-it : (A : 𝕀 → Type 0) → (g : A 0 → ℕ) → (i : 𝕀) → (x : A i) → [ i = 0 ] → ℕ
under-it A g i x = ?0 (g x)
";
    with(src, |c| {
        admitted(c, "never");
        // (well typed under `i = 0`; the blank itself is owed, as `_` would be there)
        assert_eq!(refused(c, "under-it"), [], "{}", said(c, "under-it"));
    });
}

/// A projection belongs to the blank's spine, as an argument does: the whole is the blank. What is applied behind it is typed like any other argument.
#[test]
fn a_projection_of_a_printed_blank_is_the_blank() {
    let src = "\
by_number : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_number k v = let h : Vec ℕ (?0 k).0 = v in h

by_name : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_name k v = let h : Vec ℕ (?0 k).fst = v in h

bare : Vec ℕ zero → Vec ℕ zero
bare v = let h : Vec ℕ (?0).fst.1 = v in h

applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied k v = let h : Vec ℕ (((?0 (suc k)).hom.at k (suc k)).1 k) = v in h

as_a_type : (k : ℕ) → Vec ℕ k → Vec ℕ k
as_a_type k v = let h : (?0 k).carrier (suc k) = v in h

twice : (k : ℕ) → Vec ℕ k × Vec ℕ (suc k) → ℕ
twice k v = let h : Vec ℕ (?0 k).0 × Vec ℕ (?0 k).0 = v in k

under_a_binder : ((n : ℕ) → Vec ℕ n) → ℕ
under_a_binder f = let h : (n : ℕ) → Vec ℕ (?0 n).1 = f in zero

ill_typed_before : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_before k v = let h : Vec ℕ (?0 (suc v)).0 = v in h

ill_typed_behind : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_behind k v = let h : Vec ℕ ((?0 k).0 (suc v)) = v in h

undecided : ℕ → ℕ
undecided k = let h : ℕ = (?0 k).0 in k
";
    with(src, |c| {
        for name in [
            "by_number",
            "by_name",
            "bare",
            "applied",
            "as_a_type",
            "twice",
            "under_a_binder",
        ] {
            admitted(c, name);
        }
        for name in ["ill_typed_before", "ill_typed_behind"] {
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
        }
        let d = c.decls.iter().find(|d| d.name == "undecided");
        assert_eq!(d.map(|d| d.status), Some(Status::Unsolved));
    });
}

/// Nothing else is read so: a named argument, a hole for a whole argument or under a projection (nothing says its type), a blank where no type is expected.
/// A written `_` that is applied or projected is refused as it always was.
#[test]
fn what_else_a_printed_blank_stands_under_is_refused() {
    let src = "\
projected_hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
projected_hole k v = let h : Vec ℕ (?x).fst = v in h

hole_named_like_a_level : (k : ℕ) → Vec ℕ k → Vec ℕ k
hole_named_like_a_level k v = let h : Vec ℕ (?ℓ3 k).0 = v in h

synthesized : (k : ℕ) → ℕ
synthesized k = let h = (?0 k).0 in k

written_and_projected : (k : ℕ) → Vec ℕ k → Vec ℕ k
written_and_projected k v = let h : Vec ℕ (_).0 = v in h

named : (k : ℕ) → Vec ℕ k → Vec ℕ k
named k v = let h : Vec ℕ (?0 {n = k}) = v in h

a-hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole k v = let h : Vec ℕ (?0 k ?x) = v in h

written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written k v = let h : Vec ℕ (_ k) = v in h

written-at-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
written-at-a-term k v = let h : Vec ℕ (_ (suc k)) = v in h
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            for name in [
                "projected_hole",
                "hole_named_like_a_level",
                "synthesized",
                "written_and_projected",
                "named",
                "a-hole",
                "written",
                "written-at-a-term",
            ] {
                assert_eq!(
                    refused(c, name),
                    [EK::CannotInfer],
                    "{name}: {}",
                    said(c, name)
                );
            }
        });
    }
}

/// It is no hole: with the flag or without it, the declaration is admitted whole and shows no goal.
#[test]
fn it_is_no_hole() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec ℕ (?0 k) = v in h
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!((d.status, d.assumed), (Status::Admitted, false));
            assert!(d.goals.is_empty(), "{:?}", d.goals);
        });
    }
}

/// One number written twice is two blanks.
#[test]
fn the_number_says_nothing() {
    let src = "\
f : (j k : ℕ) → Vec ℕ j → Vec ℕ k → ℕ
f j k v w = let h : Vec ℕ (?0 j k) = v in let i : Vec ℕ (?0 j k) = w in zero
";
    with(src, |c| admitted(c, "f"));
}

/// What nothing decides is owed as a `_` is, in the same words, with the flag too: it is never admitted by its signature.
#[test]
fn one_that_nothing_decides_is_owed_as_an_underscore_is() {
    let src = "\
printed : ℕ
printed = ?0

applied : ℕ → ℕ
applied k = ?0 k

written : ℕ
written = _
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            let told = |name: &str| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let owed =
                    (d.obligations.iter()).map(|o| (o.origin.describe.clone(), o.note.clone()));
                (
                    d.status,
                    d.assumed,
                    d.goals.len(),
                    d.errors.len(),
                    owed.collect::<Vec<_>>(),
                )
            };
            assert_eq!(
                (told("written").0, told("written").4.len()),
                (Status::Unsolved, 1)
            );
            assert_eq!(told("printed"), told("written"));
            assert_eq!(told("applied"), told("written"));
        });
    }
}

/// Whoever wrote `?0` hears what it was read as, once for a declaration: where the declaration is admitted, where it is unsolved and where it is
/// refused. A `_` draws no such note.
#[test]
fn its_author_is_told_what_it_was_read_as() {
    let src = "\
admitted : (k : ℕ) → Vec ℕ k → Vec ℕ k
admitted k v = let h : Vec ℕ (?7 k) = v in let i : Vec ℕ ?8 = v in h

unsolved : ℕ
unsolved = ?0

refused : ℕ
refused = let x = ?0 in zero

written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written k v = let h : Vec ℕ _ = v in h
";
    with(src, |c| {
        let of = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            (
                d.status,
                d.notes
                    .iter()
                    .map(|(_, said)| said.clone())
                    .collect::<Vec<_>>(),
            )
        };
        let note = |word: &str| {
            vec![format!(
                "`{word}` is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits"
            )]
        };
        assert_eq!(of("admitted"), (Status::Admitted, note("?7")));
        assert_eq!(of("unsolved"), (Status::Unsolved, note("?0")));
        assert_eq!(of("refused"), (Status::Rejected, note("?0")));
        assert_eq!(of("written"), (Status::Admitted, Vec::new()));
    });
}

/// The names among its arguments are looked up.
#[test]
fn a_name_among_its_arguments_has_to_be_in_scope() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec ℕ (?0 k nope) = v in h
";
    with(src, |c| {
        assert!(
            said(c, "f").contains("`nope` is not in scope"),
            "{}",
            said(c, "f")
        );
    });
}

/// A wrong word beside a blank is still refused.
#[test]
fn what_stands_beside_it_is_checked() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec (Vec ℕ zero) (?0 k) = v in h
";
    with(src, |c| assert_eq!(refused(c, "f"), [EK::TypeMismatch]));
}

/// `?` and a name that is more than digits is a hole, as before. So is `?ℓ3` where a term is read: antt prints none there.
#[test]
fn a_named_hole_is_still_a_hole() {
    let src = "\
f : ℕ
f = ?h0

g : ℕ
g = ?0h

level-like : ℕ
level-like = ?ℓ3
";
    with(src, |c| {
        for name in ["f", "g", "level-like"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.goals.len(), 1, "{name}");
        }
    });
}

/// A level's blank, written `_` or as antt prints it, alone or inside a level.
#[test]
fn a_blank_is_read_as_a_level() {
    let src = "\
argument : (A : Type 0) → A → A
argument A a = same {_} A a

printed : (A : Type 0) → A → A
printed A a = same {?ℓ7} A a

universe : (A : Type 0) → A → A
universe A a = let T : Type _ = A in a

printed-universe : (A : Type 0) → A → A
printed-universe A a = let T : Type ?ℓ0 = A in a

successor : (A : Type 0) → A → A
successor A a = let U : Type (_ + 1) = Type 0 in a

under-max {ℓ} : (A : Type ℓ) → A → A
under-max A a = let T : Type (_ ⊔ 0) = A in a
";
    with(src, |c| {
        for name in [
            "argument",
            "printed",
            "universe",
            "printed-universe",
            "successor",
            "under-max",
        ] {
            admitted(c, name);
        }
    });
}

/// A level with a blank under `⊔` is one blank with a condition: `ℓ ⊔ _` stands for the levels that are at least `ℓ`.
/// So a goal's `Type (ℓ ⊔ ?ℓ3)` is pasted back and solved. Otherwise the blank would stay open, since `ℓ ⊔ ?x = ℓ ⊔ κ` has no one
/// solution, and the declaration would be "unsolved".
#[test]
fn a_blank_under_a_maximum_is_solved() {
    let src = "\
beside-a-parameter {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
beside-a-parameter A B a = let T : Type (ℓ ⊔ ?ℓ3) = (A → B) in a

the-parameter-alone {ℓ} : (A : Type ℓ) → A → A
the-parameter-alone A a = let T : Type (ℓ ⊔ _) = A in a

two-blanks {ℓ} : (A : Type ℓ) → A → A
two-blanks A a = let T : Type (_ ⊔ ?ℓ1) = A in a

under-a-successor {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
under-a-successor A B a = let U : Type ((ℓ ⊔ _) + 1) = Type (ℓ ⊔ κ) in a

as-a-sort-is-printed {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
as-a-sort-is-printed A B a = let U : Type ((ℓ + 1) ⊔ (?ℓ3 + 1)) = Type (ℓ ⊔ κ) in a

beside-a-number {ℓ} : (A : Type (ℓ ⊔ 3)) → A → A
beside-a-number A a = let T : Type (_ ⊔ 3) = A in a

an-argument {ℓ κ} : (A : Type ℓ) (B : Type κ) → (A → B) → A → B
an-argument A B f = same {ℓ ⊔ _} (A → B) f
";
    with(src, |c| {
        for name in [
            "beside-a-parameter",
            "the-parameter-alone",
            "two-blanks",
            "under-a-successor",
            "as-a-sort-is-printed",
            "beside-a-number",
            "an-argument",
        ] {
            admitted(c, name);
        }
    });
}

/// The condition is held to: `ℓ ⊔ _` is never a level that is not at least `ℓ`. The refusal says so, where the level is written.
#[test]
fn a_blank_under_a_maximum_stands_for_no_lower_level() {
    let src = "\
f {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
f A B a = let T : Type (ℓ ⊔ _) = B in a

under-a-successor {ℓ κ} : (A : Type (κ + 1)) → A → A
under-a-successor A a = let T : Type ((ℓ ⊔ _) + 1) = A in a
";
    with(src, |c| {
        for (name, least, needed) in [("f", "ℓ", "κ"), ("under-a-successor", "ℓ + 1", "κ + 1")]
        {
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
            let words = format!(
                "the level that is written here is at least `{least}`, whatever stands for its blank, and the level that is needed here is `{needed}`, which is not"
            );
            assert!(said(c, name).contains(&words), "{}", said(c, name));
