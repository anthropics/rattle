















      update (v.set field ((v.get field).splice shift value &&& kept))
      vmSucceed
    (m : (field shift : Nat) → (kept : Bits 64) → Sem Unit) : Sem Unit := do
    (src : RegMem size.size) : Sem Unit := do
    dst.write ((v.get field &&& kept).slice shift size.bits)
    if reportsExit field && !(← cpu).vmx.writesExitFields then fail readOnlyField else do
    stray
    vmSucceed
    vmSucceed
  ((x.active.lookup a).map pure).getD (activate a)
  else if !s.undocumented e.toNat then fail noSuchField else do
  else if s.hasField field then m field (if e.bit 0 then 32 else 0) (s.kept field)
  if !Bits.subsetOf e numberBits || (e.bit 0 && !hasUpperHalf field) then fail noSuchField
  lease (a + 3) 1
  let e ← readNative number
  let field := (e.setBit 0 false).toNat
  let s := (← cpu).vmx
  let v := (← cpu).vmx.read (← image a)
  let value := Bits.zext 64 (← src.read)
  misusedIf v.launched
  occupy (a + first) ((← cpu).vmx.regionBytes - first)
  occupyFrom a 8
  pure (Bits.zext 32704 (← loadPhysical (8 * ((← cpu).vmx.regionBytes - 8)) (a + 8)))
  pure v
  withField fail number (do dst.write (← anyBits size.bits)) fun field shift kept => do
  withField fail number (pure ()) fun field shift kept => do
  { x with active := (address, v) :: x.active.filter (·.1 != address) }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Making a VMCS active, and reading and writing its fields. SDM 3C 27.1, 27.11 and 33.3. -/
/-- An odd number names the upper half of a 64-bit field. `stray` is for an undocumented field. -/
/-- Bit 31 of the region marks a shadow VMCS. Software must leave its byte alone. -/
/-- The processor's own bytes of a region, from `first`. -/
@[expose] public section
def activate (a : PAddr) : Sem Vmcs := do
def activated (x : VmxRoot) (a : PAddr) : Sem Vmcs :=
def hold (x : VmxRoot) (address : PAddr) (v : Vmcs) : VmxRoot :=
def image (a : PAddr) : Sem VmcsImage := do
def occupyFrom (a : PAddr) (first : Nat) : Sem Unit := do
def readField (v : Vmcs) (size : Size32Up) (dst : RegMem size.size) (number : Gpr) : Sem Unit :=
def vmFailInvalid : Sem Unit := setOnlyFlag .cf true
def vmSucceed : Sem Unit := setOnlyFlag .cf false
def withField (number : Gpr) (stray : Sem Unit)
def writeField (update : Vmcs → Sem Unit) (v : Vmcs) (size : Size32Up) (number : Gpr)
end VmxRoot
end X86
module
namespace VmxRoot
namespace X86
open Insn Sem Virt Vmcs VmxError
public import X86.Insn.ReadWrite
public import X86.Insn.System.Privileged
public import X86.Virt.Vmx.Check
variable (fail : (error : Nat) → Sem Unit)
