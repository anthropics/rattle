-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.CetMsr
public import X86.Msr.MiscMsr
public import X86.Msr.UintrMsr
public import X86.Msr.XsaveOffsets

/-! The contents of a save area: each component is a list of fields, about one per register. Unused
bytes inside a field are stored as zero. SDM 1 13.5, APM 2 11.5.10. -/

@[expose] public section
namespace X86

/-- The bits of MXCSR that may be set. -/
def CpuModel.mxcsrMask (c : CpuModel) : Bits 32 :=
  if c.has .misalignedSse then 0x2FFFF#32 else 0xFFFF#32

/-- An x87 selector as it is saved. -/
def CpuModel.savedSelector (c : CpuModel) (s : Bits 16) : Bits 16 :=
  if c.has .x87NoSelectors then 0#16 else s

namespace Insn
open Sem

abbrev RegUpdate := Regs → Regs

structure XsaveField where
  (offset bytes : Nat)
  /-- Bytes above this many are reserved. -/
  used : Nat
  get : Regs → Bits 512
  /-- The effect of restoring a value, which may be refused. -/
  parse : Bits 512 → Sem RegUpdate

inductive XsaveComponent
  | x87 | sse | avx | bndregs | bndcsr | opmask | zmmHi256 | hi16Zmm | pt | pkru | pasid
  | cetU | cetS | hdc | uintr | lbr | hwp | tilecfg | tiledata | apx
  deriving DecidableEq

/-- How one instruction sees a save area. -/
structure XsaveView where
  cpu : CpuModel
  mode : Mode
  pointers : Size32Up
  format : XsaveFormat

def parseMxcsr (x : Bits 32) : Sem RegUpdate := do
  gpIf (x &&& ~~~(← cpu).mxcsrMask != 0#32)
  pure fun r => { r with mxcsr := .ofBits x }

/-- R16 to R31. -/
def extendedGpr (i : Nat) : Gpr := Gpr.ofNumber (16 + i)

namespace XsaveField
variable {n : Nat}

def plain (offset bytes : Nat) (get : Regs → Bits n) (set : Bits n → RegUpdate) : XsaveField :=
  ⟨offset, bytes, bytes, fun r => (get r).zext 512, fun x => pure (set (x.zext n))⟩

def ofX87 (offset bytes used : Nat) (get : X87 → Bits n) (set : Bits n → X87 → X87) : XsaveField :=
  { plain offset bytes (fun r => get r.x87) fun x r => { r with x87 := set x r.x87 } with
    used := used }

def x87Words : XsaveField :=
  ofX87 0 6 5 (fun f => f.shortTags ++ f.statusWord ++ f.control.toBits) fun x f =>
    { f.withShortTags (x.lane 8 4) with
      control := X87Control.ofBits (x.lane 16 0), status := X87Status.ofBits (x.lane 16 1) }

/-- The width of an address (SDM 3A 4.5.3), which may be 57 bits even if that is not reported. -/
def addressBits : Sem Nat := do
  pure (if (← cpu).has .la57 || (← shows .pointersWide) then 57 else 48)

def dataPointerBits : Sem Nat := do if ← quirk .dataPointerKeptWhole then pure 64 else addressBits

/-- An offset with its selector, or a 64-bit offset alone, of which a restore sign-extends the low
`kept` bits. On AMD it may clear the selector or keep all 64 bits. SDM 1 8.1.8, 3A 4.5.3. -/
def pointer (a : XsaveView) (offset : Nat) (kept : Sem Nat)
    (address : X87 → Bits 64) (selector : X87 → Bits 16)
    (set : Bits 64 → Bits 16 → X87 → X87) : XsaveField :=
  match a.pointers with
  | .b32 =>
    let shown := fun f => a.cpu.savedSelector (selector f)
    ⟨offset, 8, 6, fun r => Bits.zext 512 (shown r.x87 ++ (address r.x87).zext 32), fun x => do
      let dropped ← showsIf .restoreClearsSelectors (a.mode.is64Bit && x.slice 32 16 != 0#16)
      let s := if dropped then 0#16 else x.slice 32 16
      pure fun r => { r with x87 := set ((x.slice 0 32).zext 64) s r.x87 }⟩
  | .b64 =>
    ⟨offset, 8, 8, fun r => (address r.x87).zext 512, fun x => do
      let width ← kept
      let cut := (x.zext width).sext 64
      let whole ← showsIf .restoreKeepsPointers (cut != x.zext 64)
      pure fun r => { r with x87 := set (if whole then x.zext 64 else cut) 0#16 r.x87 }⟩

def x87Last (a : XsaveView) : List XsaveField :=
  [ofX87 6 2 2 (·.lastOpcode) fun x f => { f with lastOpcode := x },
   pointer a 8 addressBits (·.lastIp) (·.lastCs) fun p s f =>
     { f with lastIp := p, lastCs := s },
   pointer a 16 dataPointerBits (·.lastData) (·.lastDs) fun p s f =>
     { f with lastData := p, lastDs := s }]

def stack (i : Nat) : XsaveField :=
  ofX87 (32 + 16 * i) 16 10 (·.st ⟨Bits.ofNat 3 i⟩) fun x f =>
    { f with reg := f.reg.set (f.physical ⟨Bits.ofNat 3 i⟩) x }

def mxcsr (c : CpuModel) : XsaveField :=
  ⟨mxcsrStart, 8, 8, fun r => Bits.zext 512 (c.mxcsrMask ++ r.mxcsr.toBits),
    fun x => parseMxcsr (x.zext 32)⟩

/-- The `len` bits from bit `lo` of `count` registers, starting with register `first`. -/
def vectors (start first count lo len : Nat) : List XsaveField :=
  (List.range count).map fun i =>
    let v := Bits.ofNat 5 (first + i)
    plain (start + i * (len / 8)) (len / 8) (fun r => (r.vec.get v).slice lo len) fun x r =>
      { r with vec := r.vec.set v ((r.vec.get v).splice lo x) }

/-- Registers the model does not hold. Restoring a value that is not `modelled` is stuck. -/
def absent (bytes : Nat) (modelled : Bits 512 → Bool) : XsaveField :=
  ⟨0, bytes, bytes, fun _ => 0#512, fun x => do
    stuckUnless (modelled x)
    pure fun r => r⟩

def mask (i : Nat) : XsaveField :=
  plain (8 * i) 8 (fun r => r.mask.get ⟨Bits.ofNat 3 i⟩) fun x r =>
    { r with mask := r.mask.set ⟨Bits.ofNat 3 i⟩ x }

/-- Refuses what a write to the MSR refuses. -/
def ofMsr (offset : Nat) (admit : CpuModel → Bits 64 → Sem Unit) (get : Regs → Bits 64)
