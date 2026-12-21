










                "{name}: {large:?} steps at 1064, {small:?} at 64: the layers are probably taken one by one"
                more < 200 * 1000,
            );
            assert!(
            let (small, large) = (steps(name, 64, stack), steps(name, 1064, stack));
            let more = (large.0 - small.0) + (large.1 - small.1);
        (TEXT.replace("HALF", &(whole / 2).to_string())).replace("WHOLE", &whole.to_string());
        ..CheckOptions::on(stack)
        .expect("nat is offered");
        .select("nat")
        for name in ["f", "local", "beneath"] {
        natives,
        }
    (f.steps.elaboration, f.steps.kernel)
    antt_terms::with_large_stack(|stack| {
    assert_eq!(f.status, Status::Admitted, "{f:?}");
    let checked = check_file_with(&text, options);
    let f = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
    let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
    let options = CheckOptions {
    let text =
    });
    };
  half : W HALF
  p : (x : W WHOLE) → P x
  v : ℕ → V WHOLE whole
  whole : W WHOLE
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `beneath` goes by injectivity at `W`, through the literal by one recursion (matches §7.3).
//! cost does not grow with the literals, and the kernel's grows as a line. One step for each layer costs over a thousand steps a layer, and its square where the goal names the value.
//! Cost guard: a match at a family whose constructors are indexed by literals. The layers that two literals share go in one step, so the elaborator's
/// The steps of the elaborator and of the kernel on `name`.
beneath (v k) = k
beneath : V WHOLE whole → ℕ
const TEXT: &str = "from Prim.Native.Nat use ℕ, suc
data P : W WHOLE → Type 0 where
data V : (n : ℕ) → W n → Type 0 where
data W : ℕ → Type 0 where
f : (x : W WHOLE) → P x
f whole = p whole
fn a_layer_costs_under_200_steps() {
fn steps(name: &str, whole: u32, stack: antt_terms::StackBudget) -> (u64, u64) {
local : W WHOLE → ℕ
local x = suc (elim x [ whole ↦ 1 ])
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
}
