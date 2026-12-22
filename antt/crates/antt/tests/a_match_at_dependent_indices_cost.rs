



            "{large} steps at 8 indices, {small} at 4"
            large < 5 * small,
         data D : (n : N) →{types} Type 0 where\n  mz : (n : N) → D (s n){firsts}\n  mk : (n : N){binders} → D n{names} → D (s n){next}\n\
         data Fin : N → Type 0 where\n  fz : {{n : N}} → Fin (s n)\n  fs : {{n : N}} → Fin n → Fin (s n)\n\
         f : (n : N){binders} → D n{names} → N\nf _{blanks} (mz m) = z\nf _{blanks} (mk m{blanks} d) = s (f _{blanks} d)\n"
        "data N : Type 0 where\n  z : N\n  s : N → N\n\
        );
        assert!(
        each(&|_| " Fin n →".into()),
        each(&|k| format!(" (fs i{k})")),
        each(&|k| format!(" (i{k} : Fin n)")),
        each(&|k| format!(" i{k}")),
        let (small, large) = (steps(4, stack), steps(8, stack));
    );
    );
    );
    antt_terms::with_large_stack(|stack| {
    assert_eq!(f.status, Status::Admitted, "{f:?}");
    f.steps.elaboration + f.steps.kernel
    let (firsts, blanks) = (each(&|_| " fz".into()), each(&|_| " _".into()));
    let (names, next) = (
    let (types, binders) = (
    let checked = check_file(&text, stack);
    let each = |one: &dyn Fn(usize) -> String| (0..indices).map(one).collect::<String>();
    let f = checked.decls.last().expect("f");
    let text = format!(
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Carried along all the earlier equations, the cost triples with each index.
//! Cost guard: a match at a family with many indices whose types name one earlier index. Each is carried along that index's equation alone (matches §9.2).
fn steps(indices: usize, stack: antt_terms::StackBudget) -> u64 {
fn twice_the_indices_cost_under_five_times_the_steps() {
use antt_elab::session::{Status, check_file};
}
}
