












    cet := .initial, fred := .initial
    congrArg Prod.snd swapping⟩
    cr0 := Cr0.ofBits 0x11#64, cr2 := 0#64, cr3 := .ofBits 0#64
    cr4 := Cr4.ofBits 0#64, cr8 := 0#4, xcr0 := (Xcr0.ofBits 1#64).get rfl
    cs := .flatCode32 (.ofBits 8#16) ring0
    efer := .known 0#64, debug := .initial, xss := 0#64
    else if leaf = 1 then ⟨0, Bits.ofNat 32 (i * 2 ^ 24), 0, 0⟩
    else ⟨0, 0, 0, 0⟩
    gdtr := ⟨0#64, 0#16⟩, idtr := ⟨0#64, 0#16⟩, cpl := ring0
    if leaf = 0 then ⟨1, Vendor.intel.signature, 0, 0⟩
    ldtr := .empty (.null ring0), tr := ⟨⟨.null ring0, ⟨0#64, 0xFFFF#32⟩, 0x8B#16⟩, .b32⟩
    mxcsr := .initial, pkru := 0#32, ssp := 0#64, x87 := .initial, tiles := .initial
    pasid := 0#64, userMsrCtl := 0#64
    pat := 0x0007040600070406#64, hidden := .initial }
    ss := data, ds := data, es := data, fs := data, gs := data
    star := .ofBits 0#64, lstar := 0#64, cstar := 0#64, fmask := 0#64, kernelGsBase := 0#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩, tscAux := 0#32, tscAdjust := 0#64
    systemFlags := .ofBits 0#64
    vec := .const 0#512, mask := .const 0#64, rip := 0#64, flags := .ofBits 0#64
    xfd := 0#64, xfdErr := 0#64, pkrs := 0#32, uintr := .initial, virt := .initial
  (final.outcome, loaded final)
  (List.finRange 2).map fun i => ((s.processors.get i).regs.gpr.get .rax).toNat
  cpu := processor
  cpuid leaf _ :=
  features _ := false
  Interp.scheduleBy config fun step => ⟨step / turn, none, 0⟩
  lacksMsr _ := false
  let data := Segment.flatData (.ofBits 0x10#16) ring0
  let final := Interp.run x86Isa config (schedule turn) 0 1000 start
  mem := .initial (.ofFn fun a => code.getD a 0)
  msrScope _ := none
  platform := ⟨.const (.const 0), .const 0, [], []⟩
  processors := .ofFn fun i => ⟨.empty, registers i, .ready, .idle, none⟩
  profile := Vendor.intel.profile
  ramPage := (· == 0)
  result _ _ _ := 0
  topology := ⟨(·.val), fun _ => 0⟩
  vendor := .intel
  vmx := .absent
  { gpr := ((Table.const 0).set .rbx (address i)).set .rcx (address (1 - i))
  ⟨_, ⟨(Interp.run_endsIn x86Isa config _ 0 1000 start).1, congrArg Prod.fst swapping⟩,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Each of two processors stores to one address and loads from the other. Both may load 0. -/
/-- `mov byte [ebx], 1; mov al, [ecx]; hlt` -/
/-- An Intel processor with no optional feature. It is too small to be `Config.Valid`. -/
/-- Ring 0 in 32-bit protected mode, without paging. -/
/-- The `swapping` run is a run of the machine. -/
/-- The address to which processor `i` stores. -/
/-- The outcome and the two values loaded. -/
/-- The processors swap every `turn` steps. -/
def address (i : Nat) : Bits 64 := .ofNat 64 (0x100 + 0x100 * i)
def code : List Byte := [0xC6, 0x03, 1, 0x8A, 0x01, 0xF4]
def config : Config 2 where
def loaded (s : X86Machine 2) : List Nat :=
def processor (i : Fin 2) : CpuModel where
def registers (i : Fin 2) : Regs :=
def result (turn : Nat) : Outcome × List Nat :=
def schedule (turn : Nat) : Schedule 2 :=
def start : X86Machine 2 where
import X86
open X86
theorem bothZero : ∃ t, (x86 config).EndsIn start t .halted ∧ loaded t = [0, 0] :=
theorem inOrder : result 100 = (.halted, [0, 1]) := by decide +kernel
theorem swapping : result 1 = (.halted, [0, 0]) := by decide +kernel
