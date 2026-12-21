-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Bpf
public import X86User.Machine.Interface

/-! An interpreter for classic BPF. A program reads words of its input by offset (`word`), jumps
only forwards and returns a word. There is no result where the model leaves the outcome out, as on a
division by zero or a word that is not known. -/

@[expose] public section
namespace X86.User.Linux

/-- An accumulator `a` and a second register `x`. -/
structure BpfRegs where
  (a x : Bits 32)
  /-- The words stored so far, newest first. -/
  scratch : List (Bits 32 × Bits 32)
  /-- The instructions to jump over. -/
  skip : Nat

/-- A word of the input, a stored word, the constant, or the length of the input of a filter. -/
def bpfLoad (word : Nat → Option (Bits 32)) (r : BpfRegs) (mode : Nat) (k : Bits 32) :
    Option (Bits 32) :=
  if mode == BPF_ABS then word k.toNat
  else if mode == BPF_MEM then r.scratch.lookup k
  else [(BPF_IMM, k), (BPF_LEN, 64#32)].lookup mode

/-- Arithmetic on the accumulator, with operand `v`. -/
def bpfChanges (v : Bits 32) : List (Nat × (Bits 32 → Bits 32)) :=
  [(BPF_ADD, (· + v)), (BPF_SUB, (· - v)), (BPF_MUL, (· * v)),
   (BPF_DIV, fun a => Bits.ofNat 32 (a.toNat / v.toNat)), (BPF_OR, (· ||| v)), (BPF_AND, (· &&& v)),
   (BPF_LSH, (· <<< v.field 0 5)), (BPF_RSH, (· >>> v.field 0 5)), (BPF_NEG, (0#32 - ·)),
