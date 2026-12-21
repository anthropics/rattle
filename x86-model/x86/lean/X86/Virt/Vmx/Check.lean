






















      (v.select rows)
      Bits.subsetOf ((v.get x.1 ^^^ usual) &&& x.2.allowed &&& ~~~x.2.required) named
      gpIf !(← showsIf .boundsBaseUnchecked (c.canonical (v.sshiftRight 1)))
    !v.counts x.1 ||
    (!(Cr4.ofBits (v.get cr4)).cet || (Cr0.ofBits (v.get cr0)).wp) &&
    (MsrRule.control (Efer.implemented c.asReported) (Efer.implemented c)).admit v
    (MsrRule.control (rule.writable ||| bits.1) bits.2).admit v
    c.aligned 0 (v.get cr3 &&& ~~~c.bitsFor [(61, .lam), (62, .lam)])
    c.vmx.cr4.admits everyBit (v.get cr4) &&
    checkSwitch v efer
    let bits := ((← loadableBits c).lookup index).getD (0#64, ~~~rule.reserved)
    let named := bitsAt ((known.filter (·.field == x.1)).map (·.bit))
    let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
    let usual := ((Default1Field.all.find? (·.field == x.1)).map (·.default1)).getD 0#64
    pure true) fun _ => pure false
    Sem.forM (fun x => if known x.1 then x.2.checkSwitch (v.get x.1) else x.2.admit c (v.get x.1))
    when (index == IntelMsr.bndcfgs && !c.canonical v) do
  c.vmx.controls.all fun x =>
  c.vmx.cr0.admits (checked &&& ~~~bitsAt [29, 30]) (v.get cr0) &&
  firstFailure (checks.drop k ++ checks.take k)
  let freezes := c.modelLeaf.ecx.bit 15 && 1 <ᵇ c.counterVersion
  let inSmm ← PlatformMsr.freezesInSmm
  let k ← anyUpTo (checks.length - 1)
  let known := fun f => left.any fun w => v.agrees [f] w && ((w.select rows).lookup f).isSome
  let stores := if c.modelLeaf.edx.bit 21 then bitsAt [6, 7, 8, 9, 10] else 0#64
  now.length == before.length && (now.results.zip before.results).all fun x => x.1 || !x.2
  number : Nat
  onFault (do
  passes : Sem Bool
  pure (stores ||| Bits.ofFlags 64 [(11, freezes), (12, freezes), (14, inSmm)])
  rules.flatMap fun x => x.2.map (!x.1 || ·)
  | [] => pure none
  | _ => pure ()
  | cet reg => reg.admit c v
  | debugCtl => do (DebugMsr.debugCtlRule c.asReported).admit (v &&& ~~~(← tracingBits c))
  | dr7 => DebugReg.checkUpperDr7 v
  | efer => do
  | efer => when (Efer.known v).nxe do mayGpIf (← MsrSwitch.noExecuteOff.applies)
  | fred reg => gpIf (!reg.valid c v)
  | pat => gpIf (!PagingMsr.validPat v)
  | pkrs => gpIf (v >>> 32 != 0#64)
  | platform index => do
  | ssp => gpIf (v.field 0 2 != 0)
  | uinv => gpIf (v >>> 8 != 0#64)
  | x :: rest => do if ← x.passes then firstFailure rest else pure (some x.number)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What the checks of a VM entry share. No modelled state is in system management mode, in SEAM
/-- A check, and the number that reports its failure. -/
/-- Every control that is allowed to differ from its default and does so is in `known`.
/-- Faults if the register cannot hold `v`. -/
/-- May fault if IA32_MISC_ENABLE has turned off what `v` turns on. -/
/-- NW and CD are not loaded. Bits 61 and 62 of CR3 turn on address masking (LAM). -/
/-- The bits of DEBUGCTL for branch messages and for freezing counters. SDM 4 Table 2-2. -/
/-- What was loaded or saved before is accepted again, unless IA32_MISC_ENABLE now forbids it. -/
/-- Where the first part holds, so must all the rest. -/
@[expose] public section
abbrev EntryRules := List (Bool × List Bool)
def agrees (fields : List Nat) (w : Vmcs) : Bool := fields.all fun f => v.get f == w.get f
def anyFailure (checks : List EntryCheck) : Sem (Option Nat) := do
def canonical (field : Nat) : Bool := c.canonical (v.get field)
def controlRegsValid (checked : Bits 64) (cr0 cr3 cr4 : Nat) : Bool :=
def EntryRules.hold (rules : EntryRules) : Bool := rules.results.all id
def EntryRules.noWorseThan (now before : EntryRules) : Bool :=
def EntryRules.results (rules : EntryRules) : List Bool :=
def firstFailure : List EntryCheck → Sem (Option Nat)
def fits (bits field : Nat) : Bool := v.get field >>> bits == 0#64
def loadable (left : Option Vmcs) (rows : List (VmxControl × VmcsRegister.Places)) : Sem Bool :=
def tracingBits (c : CpuModel) : Sem (Bits 64) := do
def usesOnly (known : List VmxControl) : Bool :=
def VmcsRegister.admit (c : CpuModel) (v : Bits 64) : VmcsRegister → Sem Unit
def VmcsRegister.checkSwitch (v : Bits 64) : VmcsRegister → Sem Unit
end EntryCheck
end Vmcs
end X86
module
namespace EntryCheck
namespace Vmcs
namespace X86
open Insn Sem Virt
or tracing. SDM 3C 29.2 and 29.3.1. -/
public import X86.Insn.System.DebugReg
public import X86.Virt.Vmx.Swap
SDM 3D A.2. -/
structure EntryCheck where
variable (v : Vmcs) (c : CpuModel)
