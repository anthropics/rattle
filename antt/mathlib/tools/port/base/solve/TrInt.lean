-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import TrOmega
/-! The same for ℤ: an integer is up z - down z. -/
set_option autoImplicit false
namespace Arith
open TrBase
@[reducible] noncomputable def up (z : Int) : Nat := z.rec (fun n => n) fun _ => 0
@[reducible] noncomputable def down (z : Int) : Nat := z.rec (fun _ => 0) fun n => n.succ
end Arith
axiom TrLaw.Arith.up_eq_rec (z : Int) : Arith.up z = z.rec (fun n => n) fun _ => 0
axiom TrLaw.Arith.down_eq_rec (z : Int) : Arith.down z = z.rec (fun _ => 0) fun n => n.succ
namespace Arith
open TrBase
theorem up_ofNat (n : Nat) : up (.ofNat n) = n := rfl
theorem down_ofNat (n : Nat) : down (.ofNat n) = 0 := rfl
theorem up_negSucc (n : Nat) : up (.negSucc n) = 0 := rfl
theorem down_negSucc (n : Nat) : down (.negSucc n) = n.succ := rfl
theorem one_side (z : Int) : up z = 0 ∨ down z = 0 := z.rec (fun _ => .inr rfl) fun _ => .inl rfl
theorem sides_inj {a b : Int} (h : up a = up b) (k : down a = down b) : a = b := by
  cases a <;> cases b
  · exact congrArg _ h
  · exact nomatch k
  · exact nomatch k
  · exact congrArg _ (Nat.succ.inj k)
theorem sides_sub (m n : Nat) : up (Int.subNatNat m n) + n = down (Int.subNatNat m n) + m := by
  cases h : n - m with
  | zero => rw [Int.subNatNat_of_sub_eq_zero h]; show m - n + n = 0 + m; omega
  | succ k => rw [Int.subNatNat_of_sub_eq_succ h]; show 0 + n = k + 1 + m; omega
theorem sides_neg (n : Nat) : up (Int.negOfNat n) = 0 ∧ down (Int.negOfNat n) = n := n.rec ⟨rfl, rfl⟩ fun _ _ => ⟨rfl, rfl⟩
theorem add_spec (a b : Int) : up (a + b) + down a + down b = down (a + b) + up a + up b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact (congrArg (· + n) (Nat.zero_add m)).symm
    | negSucc n => exact sides_sub m (n + 1)
  | negSucc m => cases b with
    | ofNat n => exact sides_sub n (m + 1)
    | negSucc n => show 0 + (m + 1) + (n + 1) = m + n + 1 + 1; omega
theorem neg_sides (a : Int) : up (-a) = down a ∧ down (-a) = up a := a.rec sides_neg fun _ => ⟨rfl, rfl⟩
theorem sub_spec (a b : Int) : up (a - b) + down a + up b = down (a - b) + up a + down b :=
  (neg_sides b).1 ▸ (neg_sides b).2 ▸ add_spec a (-b)
theorem mul_spec (a b : Int) : up (a * b) + up a * down b + down a * up b = down (a * b) + up a * up b + down a * down b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show m * n + m * 0 + 0 * n = 0 + m * n + 0 * 0; omega
    | negSucc n =>
      show up (.negOfNat (m * (n + 1))) + m * (n + 1) + 0 * 0 = down (.negOfNat (m * (n + 1))) + m * 0 + 0 * (n + 1)
      have := sides_neg (m * (n + 1)); omega
  | negSucc m => cases b with
    | ofNat n =>
      show up (.negOfNat ((m + 1) * n)) + 0 * 0 + (m + 1) * n = down (.negOfNat ((m + 1) * n)) + 0 * n + (m + 1) * 0
      have := sides_neg ((m + 1) * n); omega
    | negSucc n => show (m + 1) * (n + 1) + 0 * (n + 1) + (m + 1) * 0 = 0 + 0 * 0 + (m + 1) * (n + 1); omega
theorem down_zero {a : Int} (h : 0 ≤ a) : down a = 0 := by obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; rfl
theorem of_down_zero {a : Int} (h : down a = 0) : 0 ≤ a := by
  cases a
  · exact Int.natCast_nonneg _
  · exact nomatch h
theorem le_spec {a b : Int} : a ≤ b ↔ up a + down b ≤ up b + down a :=
  ⟨fun h => by have := down_zero (Int.sub_nonneg.2 h); have := sub_spec b a; omega,
   fun h => Int.sub_nonneg.1 (of_down_zero ((one_side (b - a)).elim (fun k => by have := sub_spec b a; omega) id))⟩
theorem emod_spec (a : Int) (k : Nat) : up (a % (k.succ : Nat)) ≤ k ∧ down (a % (k.succ : Nat)) = 0 ∧
    k.succ * up (a / (k.succ : Nat)) + up (a % (k.succ : Nat)) + down a = k.succ * down (a / (k.succ : Nat)) + up a := by
  have d := down_zero (Int.emod_nonneg a (b := (k.succ : Nat)) nofun)
  have l : ¬ k.succ + down (a % (k.succ : Nat)) ≤ up (a % (k.succ : Nat)) + 0 :=
    (mt (le_spec (a := (k.succ : Nat))).2 (Int.not_le.2 (Int.emod_lt_of_pos a (b := (k.succ : Nat)) (Int.ofNat_lt.2 (Nat.zero_lt_succ k)))))
  have e := add_spec ((k.succ : Nat) * (a / (k.succ : Nat))) (a % (k.succ : Nat))
  have m : _ + k.succ * _ + 0 * _ = _ + k.succ * _ + 0 * _ := mul_spec (k.succ : Nat) (a / (k.succ : Nat))
