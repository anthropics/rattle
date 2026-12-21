-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86

/-! Each of two processors stores to one address and loads from the other. Both may load 0. -/
open X86

/-- An Intel processor with no optional feature. It is too small to be `Config.Valid`. -/
def processor (i : Fin 2) : CpuModel where
  vendor := .intel
  cpuid leaf _ :=
    if leaf = 0 then ⟨1, Vendor.intel.signature, 0, 0⟩
    else if leaf = 1 then ⟨0, Bits.ofNat 32 (i * 2 ^ 24), 0, 0⟩
    else ⟨0, 0, 0, 0⟩
  result _ _ _ := 0
  lacksMsr _ := false
  features _ := false
  vmx := .absent

def config : Config 2 where
  cpu := processor
  topology := ⟨(·.val), fun _ => 0⟩
  msrScope _ := none
  ramPage := (· == 0)
  profile := Vendor.intel.profile

/-- `mov byte [ebx], 1; mov al, [ecx]; hlt` -/
def code : List Byte := [0xC6, 0x03, 1, 0x8A, 0x01, 0xF4]

/-- The address to which processor `i` stores. -/
def address (i : Nat) : Bits 64 := .ofNat 64 (0x100 + 0x100 * i)

/-- Ring 0 in 32-bit protected mode, without paging. -/
def registers (i : Fin 2) : Regs :=
  let data := Segment.flatData (.ofBits 0x10#16) ring0
  { gpr := ((Table.const 0).set .rbx (address i)).set .rcx (address (1 - i))
    vec := .const 0#512, mask := .const 0#64, rip := 0#64, flags := .ofBits 0#64
    systemFlags := .ofBits 0#64
    mxcsr := .initial, pkru := 0#32, ssp := 0#64, x87 := .initial, tiles := .initial
