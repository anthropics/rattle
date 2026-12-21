-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Check
public import X86.Insn.ReadWrite
public import X86.Insn.System.Privileged

/-! Making a VMCS active, and reading and writing its fields. SDM 3C 27.1, 27.11 and 33.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VmxError

namespace VmxRoot

def hold (x : VmxRoot) (address : PAddr) (v : Vmcs) : VmxRoot :=
  { x with active := (address, v) :: x.active.filter (·.1 != address) }

def vmSucceed : Sem Unit := setOnlyFlag .cf false

def vmFailInvalid : Sem Unit := setOnlyFlag .cf true

/-- The processor's own bytes of a region, from `first`. -/
def occupyFrom (a : PAddr) (first : Nat) : Sem Unit := do
  occupy (a + first) ((← cpu).vmx.regionBytes - first)

def image (a : PAddr) : Sem VmcsImage := do
  pure (Bits.zext 32704 (← loadPhysical (8 * ((← cpu).vmx.regionBytes - 8)) (a + 8)))

/-- Bit 31 of the region marks a shadow VMCS. Software must leave its byte alone. -/
def activate (a : PAddr) : Sem Vmcs := do
  let v := (← cpu).vmx.read (← image a)
  misusedIf v.launched
  lease (a + 3) 1
