











        ")".repeat(k)
        "data ℕ : Type 0 where
        "dbl (".repeat(k),
        "peak bytes at 2^11 and 2^12 steps: {short}, {long}"
        (t.status == Status::Admitted).then_some(t.memory.kernel_peak_bytes)
        let checked = check_file(&text, stack);
        let t = checked.decls.last().expect("t");
        long < 3 * short && long < 30_000_000,
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert_eq!(peak(8, "no"), None);
    let [short, long] = [11, 12].map(|k| peak(k, "yes").expect("admitted"));
    let text = format!(
    })
  leaf : B → T
  no yes : B
  node : T → T → T
  suc : ℕ → ℕ
  zero : ℕ
",
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Case splits that wait on a folded call do not copy its long spine.
/// Measured: 7.9 and 15.8 MB; once 157 and 616.
/// The kernel's peak memory while it checks that 2 ^ `k` reads and writes of a tree end in `ends`; `None` if that is refused. Each split waits on a call (`flip k`).
abbrev dbl : ℕ → ℕ
abbrev flip : B → B
abbrev get : T → B → B
abbrev run : ℕ → T → B
abbrev set : T → B → B → T
data B : Type 0 where
data T : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
flip no = yes
flip yes = no
fn memory_grows_as_the_run_does() {
fn peak(k: usize, ends: &str) -> Option<u64> {
get (leaf a) k = a
get (node l r) k = elim (flip k) [ no ↦ get l k | yes ↦ get r k ]
run (suc n) t = elim (get t yes) [ no ↦ run n (set t yes yes) | yes ↦ run n (set t yes no) ]
run zero t = yes
set (leaf a) k v = leaf v
set (node l r) k v = elim (flip k) [ no ↦ node (set l k v) r | yes ↦ node l (set r k v) ]
t : Id B (run ({}1{}) (node (node (leaf no) (leaf no)) (leaf no))) {ends}
t = refl
use antt_elab::session::{Status, check_file};
}
}
