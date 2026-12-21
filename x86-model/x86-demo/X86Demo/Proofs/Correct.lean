-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.Proofs.Logic
public import X86Demo.ProofInfra.Proofs.Start
public import X86User.Proofs.Load

/-! The compiler is correct. -/

@[expose] public section
namespace X86.Demo
open User Linux WpEnv
variable {X : Setting} {rest : Code} {g : Table Gpr U64} {stack : List U64}
  {out : Traces}

/-! ## The code -/

theorem Ends.expr {e : Expr} (rsp : g.get .rsp = pointer stack)
    (room : stack.length + (assemble e.code).length ≤ X.file.length)
    (k : ∀ g, g.get .rsp = pointer stack → g.get .rax = e.eval.toBitVec → Ends X rest g stack out) :
    Ends X (e.code ++ rest) g stack out := by
  induction e generalizing rest g stack with
  | const n => exact .movImm (k _ rsp rfl)
  | un op e ih =>
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    exact ih rsp (by omega) fun g rsp rax => .unary (k _ rsp (by erw [rax]; rfl))
  | bin op left right ihLeft ihRight =>
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    have : (assemble [Demo.push .rax]).length = 1 := by decide +kernel
    exact ihRight rsp (by omega) fun g rsp second => .push second rsp (by omega) <|
      ihLeft rfl (by simp; omega) fun g rsp first => .pop rsp <| .binary <|
        k _ rfl (by erw [first]; rfl)

def word (c : Char) : U64 := .ofNat 64 c.toNat

theorem Ends.pushChar {c} (rsp : g.get .rsp = pointer stack) (room : stack.length < X.file.length)
    (k : Ends X rest ((g.set .rdx (word c)).set .rsp (pointer (word c :: stack))) (word c :: stack)
      out) : Ends X (pushChar c ++ rest) g stack out :=
  .movImm (.push rfl rsp room k)

theorem word_digit {d} (digit : d < 10) : Bits.ofNat 64 d + word '0' = word d.digitChar := by
  rw [word, word, Nat.toNat_digitChar_of_lt_ten digit, Nat.add_comm]
  exact (BitVec.ofNat_add ..).symm

theorem Ends.digits {n sign} (small : n < 2 ^ 64) (rax : g.get .rax = .ofNat 64 n)
    (rbx : g.get .rbx = sign) (rsp : g.get .rsp = pointer stack)
    (room : stack.length + (Nat.toDigits 10 n).length ≤ X.file.length)
    (k : ∀ g, g.get .rbx = sign → g.get .rsp = pointer ((Nat.toDigits 10 n).map word ++ stack) →
      Ends X rest g ((Nat.toDigits 10 n).map word ++ stack) out) :
    Ends X (Demo.repeatUntilZero .rax pushDigit ++ rest) g stack out := by
  induction n using Nat.strongRecOn generalizing g stack with | ind n ih => ?_
  rw [Nat.toDigits_eq_if (by omega)] at room k
  refine .repeatUntilZero (by decide +kernel) fun tail again => ?_
  refine .movImm <| .movImm <| .divTen small rax rfl rfl <| .movImm <| .alu <|
    .push (word_digit (d := n % 10) (by omega)) rsp ?_ ?_
  · split at room <;> simp at room <;> omega
  have zero : Bits.ofNat 64 (n / 10) = 0#64 ↔ n < 10 := by simp [← BitVec.toNat_inj]; omega
  refine again _ _ _ (fun more => ?_) fun done => ?_
  · rw [if_neg (mt zero.2 more)] at room k
    have := mt zero.2 more
    exact ih (n / 10) (by omega) (by omega) rfl rbx rfl
      (by simp at room ⊢; omega) (by simpa using k)
  · rw [if_pos (zero.1 done)] at k
    rw [Nat.mod_eq_of_lt (zero.1 done)]
    exact k _ rbx rfl

theorem abs_eq {n : Int64} : n.toBitVec.abs = .ofNat 64 n.toInt.natAbs := by
  simp [← BitVec.toNat_inj, BitVec.toNat_abs, BitVec.msb_eq_decide, ← Int64.toInt_toBitVec,
    BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem toList_toString {n : Int64} : (toString n).toList =
    (if n.toBitVec.msb then ['-'] else []) ++ Nat.toDigits 10 n.toInt.natAbs := by
  rw [show toString n = n.toInt.repr from rfl, Int.repr_eq_if, BitVec.msb_eq_toInt,
    Int64.toInt_toBitVec]
  split
  · simp [show n.toInt.toNat = n.toInt.natAbs by omega, *]
  · simp [show (-n.toInt).toNat = n.toInt.natAbs by omega, show n.toInt < 0 by omega]

theorem Ends.pushNumber {n : Int64} (rax : g.get .rax = n.toBitVec)
    (rsp : g.get .rsp = pointer stack) (room : stack.length + 20 < X.file.length)
    (k : ∀ g, g.get .rsp = pointer ((toString n).toList.map word ++ stack) →
      Ends X rest g ((toString n).toList.map word ++ stack) out) :
    Ends X (pushNumber ++ rest) g stack out := by
  have range := And.intro n.le_toInt n.toInt_lt
  have short := (Nat.length_toDigits_le_iff (b := 10) (n := n.toInt.natAbs) (k := 20) (by omega)
    (by omega)).2 (by omega)
  simp only [Demo.pushNumber, List.append_assoc]
  suffices positive : ∀ g : Table Gpr U64, g.get .rax = n.toBitVec.abs → g.get .rbx = n.toBitVec →
      g.get .rsp = pointer stack → Ends X _ g stack out from
    .mov <| .ifNegative
      (fun yes => .unary (positive _ (rax ▸ (if_pos yes).symm) rax rsp))
      fun no => positive _ (rax ▸ (if_neg (ne_true_of_eq_false no)).symm) rax rsp
  refine fun g rax rbx rsp => .digits (n := n.toInt.natAbs) (by omega)
    (rax.trans abs_eq) rbx rsp (by omega) fun g rbx rsp =>
      .ifNegative (fun yes => .pushChar rsp (by simp; omega) ?_) fun no => ?_
  · erw [toList_toString, if_pos (rbx ▸ yes :)] at k
    exact k _ rfl
  · erw [toList_toString, if_neg (ne_true_of_eq_false (rbx ▸ no :))] at k
    exact k _ rsp

theorem Ends.printStack {text : List Char} {bytes} (some : text ≠ [])
    (rsp : g.get .rsp = pointer (text.map word))
    (due : (bytes ++ text.map fun c => (word c).zext 8) = X.text)
    (k : ∀ g, Ends X rest g [] (Wrote X.text)) :
    Ends X (printStack ++ rest) g (text.map word) (Wrote bytes) := by
  induction text generalizing g bytes with | nil => contradiction | cons c text ih => ?_
  refine fun here _ _ m => repeatUntilZero (by decide +kernel) (fun tail again => ?_) here _ _ m
  have room := And.intro m.room X.small
  have empty : pointer [] - pointer (text.map word) = 0#64 ↔ text = [] := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj, ← List.length_eq_zero_iff]
    simp only [toNat_pointer, stackTop, ELF_ET_DYN_BASE,
      List.length_map, List.length_nil] at room ⊢
    omega
  simp only [List.append_assoc]
  refine .movImm <| .movImm <| .mov <| .movImm <| .write rfl rfl rsp rfl
    fun g kept fine => .alu <| .ifNegative (fun failed => nomatch fine.symm.trans failed) fun _ =>
      .pop (kept.trans rsp) <| .movImm <| .alu <| again _ _ _ (fun more => ?_) fun done => ?_
  · exact ih (mt empty.2 more) rfl ((List.append_assoc ..).trans due)
  · cases empty.1 done
    exact (due ▸ k _ :)

theorem Ends.program {e : Expr} (text : X.text = ascii s!"{e.eval}\n")
    (room : headerSize + (assemble (program e)).length ≤ X.file.length) :
    Ends X (program e) g [] (Wrote []) := by
  simp only [Demo.program, print, List.append_assoc, assemble_append, List.length_append,
    headerSize] at room ⊢
  refine .movImm <| .expr rfl (by simp; omega) fun g rsp rax => .pushChar rsp (by simp; omega) <|
    .pushNumber rax rfl (by simp; omega) fun g rsp => ?_
