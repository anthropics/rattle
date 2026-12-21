-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.DebugReg
public import X86.Virt.Vmx.Swap

/-! What the checks of a VM entry share. No modelled state is in system management mode, in SEAM
or tracing. SDM 3C 29.2 and 29.3.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt

/-- Where the first part holds, so must all the rest. -/
abbrev EntryRules := List (Bool × List Bool)

def EntryRules.results (rules : EntryRules) : List Bool :=
  rules.flatMap fun x => x.2.map (!x.1 || ·)

def EntryRules.hold (rules : EntryRules) : Bool := rules.results.all id

def EntryRules.noWorseThan (now before : EntryRules) : Bool :=
  now.length == before.length && (now.results.zip before.results).all fun x => x.1 || !x.2

/-- A check, and the number that reports its failure. -/
structure EntryCheck where
  number : Nat
  passes : Sem Bool

namespace EntryCheck

def firstFailure : List EntryCheck → Sem (Option Nat)
  | [] => pure none
  | x :: rest => do if ← x.passes then firstFailure rest else pure (some x.number)

def anyFailure (checks : List EntryCheck) : Sem (Option Nat) := do
  let k ← anyUpTo (checks.length - 1)
  firstFailure (checks.drop k ++ checks.take k)

end EntryCheck

/-- The bits of DEBUGCTL for branch messages and for freezing counters. SDM 4 Table 2-2. -/
def tracingBits (c : CpuModel) : Sem (Bits 64) := do
  let freezes := c.modelLeaf.ecx.bit 15 && 1 <ᵇ c.counterVersion
  let inSmm ← PlatformMsr.freezesInSmm
  let stores := if c.modelLeaf.edx.bit 21 then bitsAt [6, 7, 8, 9, 10] else 0#64
  pure (stores ||| Bits.ofFlags 64 [(11, freezes), (12, freezes), (14, inSmm)])

/-- May fault if IA32_MISC_ENABLE has turned off what `v` turns on. -/
def VmcsRegister.checkSwitch (v : Bits 64) : VmcsRegister → Sem Unit
  | efer => when (Efer.known v).nxe do mayGpIf (← MsrSwitch.noExecuteOff.applies)
  | _ => pure ()

/-- Faults if the register cannot hold `v`. -/
