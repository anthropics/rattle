





































                "{n}: by its signature"
                (name.expect("it is admitted"), r.mentions, r.unused)
                ..CheckOptions::on(stack)
                .into_iter())
                .map(|u| u.carried.clone())
                .unwrap_or_default()
                by_signature,
                d.name.clone(),
                d.name.clone(),
                d.status,
                d.status,
                d.steps.elaboration,
                d.steps.elaboration,
                d.steps.kernel,
                d.steps.kernel,
                for_a_report,
                let name = crate::report::definition_name(c, r.definition);
                names(u, &u.by_signature),
            (
            (
            ("after-the-inner-block", vec!["a"], vec!["a"]),
            ("after-the-mutual-block", vec!["a"], vec!["a"]),
            ("at-a-dimension", vec!["i", "φ", "p"], vec!["i", "p"]),
            ("by-a-sibling", vec![], vec!["k"]),
            ("by-a-type", vec!["n", "m"], vec!["n", "m", "w"]),
            ("by-the-body", vec![], vec!["k"]),
            ("deep", vec!["a", "b", "c"], vec!["a"]),
            ("idle", vec!["a", "b"], vec![]),
            ("step", vec!["n"], vec!["n", "m", "w"]),
            ("up", vec![], vec!["n"]),
            (of(c, n)
            )
            )
            );
            ..CheckOptions::on(stack)
            .collect()
            .map(|r| {
            // (`ev` uses `a` through `od`; the analysis knows nothing of either)
            // (`idle` uses nothing, but here it is applied to `a` and `zero`, not to its blocks' own variables)
            [("scratch.T.sealed".to_string(), 2, 3)]
            allow_holes: true,
            assert_eq!(
            assert_eq!(names(its, &its.used), ["a", "b"], "{n}");
            assert_eq!(names(u, &u.used), used, "{n}");
            assert_eq!(names(u, &u.used), used, "{n}: by signature and body");
            assert_eq!(u.parameters, ["n", "m", "w", "k"], "{n}");
            assert_eq!(u.parameters, parameters, "{n}");
            CheckOptions {
            for_a_report: true,
            let its = of(&c, n).expect("told");
            let u = of(c, n).unwrap_or_else(|| panic!("{n} stands under a block"));
            let u = of(c, n).unwrap_or_else(|| panic!("{n} stands under a block"));
            rows("by-a-sealed-one"),
            SRC,
            })
            },
        (c.decls.iter().map(|d| {
        (c.decls.iter().map(|d| {
        ))
        );
        .collect()
        .collect::<Vec<_>>()
        .collect::<Vec<_>>()
        .filter(|(_, on)| **on)
        .map(|(name, _)| name.as_str())
        // (an `abbrev`'s mention from inside its block is its twin, which takes just what it uses)
        // (applied to more than its blocks' parameters: one mention for each spine)
        // (under no block itself)
        ] {
        ] {
        assert!(c.decls.iter().all(|d| d.block_use.is_none()));
        assert!(of(c, "after").is_some_and(|u| u.parameters.is_empty()));
        assert!(of(c, "ev").is_none() && of(c, "od").is_none());
        assert!(of(c, "outside").is_none());
        assert!(wrong.block_use.is_none());
        assert_eq!(
        assert_eq!(rows("a-longer-spine"), [("scratch.T.fn".to_string(), 2, 2)]);
        assert_eq!(rows("after"), [("scratch.T.up".to_string(), 2, 3)]);
        assert_eq!(rows("by-a-type"), []);
        assert_eq!(rows("step"), []);
        assert_eq!(wrong.status, Status::Rejected);
        f(&check_file_with(
        for (n, by_signature, used) in [
        for (n, parameters, used) in [
        for n in ["over-the-refused", "over-the-axiom"] {
        let c = check_file_with(TEXT, opts);
        let opts = CheckOptions {
        let rows = |n: &str| -> Vec<(String, u32, u32)> {
        let wrong = (c.decls.iter().find(|d| d.name == "wrong")).expect("a report");
        }
        }
        }
        }))
        }))
        };
        };
      deep : ℕ
      deep = inner
    (u.parameters.iter().zip(mask))
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    assert_eq!(told, untold);
    const TEXT: &str = "data ℕ : Type 0 where
    d.block_use.as_deref()
    ev (suc x) = od x
    ev : ℕ → ℕ
    ev zero = zero
    f: impl FnOnce(&Checked) -> R + Send + 'static,
    for_a_report: bool,
    idle : ℕ
    idle = outer
    inner : ℕ
    inner = a
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let told = with(true, |c| {
    let untold = with(false, |c| {
    mod _ (c : ℕ) where
    od (suc x) = ev x
    od : ℕ → ℕ
    od zero = a
    with(true, |c| {
    with(true, |c| {
    with(true, |c| {
    })
    });
    });
    });
    });
    });
    });
  a-longer-spine : fn zero ≡ fn zero
  a-longer-spine = λ _. fn zero
  abbrev up : ℕ
  after-the-inner-block : ℕ
  after-the-inner-block = idle zero
  after-the-mutual-block : ℕ
  after-the-mutual-block = ev zero
  at-a-dimension : ℕ
  at-a-dimension = p i
  axiom assumed : ℕ
  base : Way zero zero
  by-a-sealed-one : Way sealed sealed → ℕ
  by-a-sealed-one _ = zero
  by-a-sibling : ℕ → ℕ
  by-a-sibling x = by-the-body
  by-a-type : Way n m
  by-a-type = w
  by-the-body : ℕ
  by-the-body = suc k
  fn : ℕ → ℕ
  fn x = x
  mod _ (b : ℕ) where
  more : (n m : ℕ) → Way n m → Way (suc n) (suc n)
  mutual
  outer : ℕ
  outer = zero
  over-the-axiom : ℕ
  over-the-axiom = assumed
  over-the-refused : ℕ
  over-the-refused = wrong
  sealed : ℕ
  sealed = suc n
  step : Way up up
  step = more n m w
  suc : ℕ → ℕ
  up = suc n
  wrong : ℕ
  wrong : ℕ
  wrong = w
  wrong = ℕ
  zero : ℕ
  zero : ℕ
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
) -> R {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Which parameters of its `mod _` blocks a definition uses, as `antt report` tells it.
/// A parameter is used if the elaborated signature or body mentions it, or if the type of a used parameter does. A sibling's mention counts by what
/// A signature that names a definition which takes more than it uses carries the rest, at each mention, from inside the block and from outside, unless it is cited by its twin. The
/// definition goes by its kernel name, as in `depends_on`.
/// Nested blocks are one telescope, and a sibling of an outer block counts by its shorter set. A parameter over `𝕀` or `𝔽` counts like any other. Where
/// Nothing is told of a definition under no parameter whose signature carries nothing, of one that is refused, or where it was not asked for. The verdicts and the steps are the same
/// the analysis cannot tell, it says "used": of a definition of an inner block that is named after that block, and of a member of a `mutual` block.
/// The names of the parameters at which `mask` holds.
/// the sibling uses, though in the term it is applied to all the block's parameters.
/// What has no body in sight may use all that it takes.
/// with it and without.
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
after : Way (up base zero) (up base zero)
after = step base zero
const SRC: &str = "data ℕ : Type 0 where
data Way : ℕ → ℕ → Type 0 where
fn a_mention_of_what_has_no_body_uses_all() {
fn names<'u>(u: &'u BlockUse, mask: &[bool]) -> Vec<&'u str> {
fn nested_blocks_and_where_it_errs() {
fn of<'c>(c: &'c Checked, n: &str) -> Option<&'c BlockUse> {
fn what_a_definition_uses_of_its_blocks_parameters() {
fn what_a_signature_carries() {
fn where_nothing_is_told() {
fn with<R: Send + 'static>(
infix 4 ◌≡◌
mod _ (a : ℕ) where
mod _ (a : ℕ) where
mod _ (a b : ℕ) where
mod _ (a b : ℕ) where
mod _ (i : 𝕀) (φ : 𝔽) (p : zero ≡ zero) where
mod _ {n m : ℕ} (w : Way n m) (k : ℕ) where
outside : ℕ
outside = zero
use crate::elab::modules::BlockUse;
use crate::session::{CheckOptions, Checked, Status, check_file_with};
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
