-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Invalidate
public import X86.Insn.System.VirtualMachine
public import X86.Virt.Vmx.CheckHost
public import X86.Virt.Vmx.Entry

/-! The VMX instructions outside a guest. SDM 3C 27.11, 29.1, 33 and 35.5. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VmxError

namespace VmxRoot
variable (x : VmxRoot)

def update (a : PAddr) (v : Vmcs) : Sem Unit := setMode (.vmxRoot (x.hold a v))

def withCurrent (m : PAddr → Vmcs → Sem Unit) : Sem Unit :=
  match x.active.find? (some ·.1 == x.current) with
  | some c => m c.1 c.2
  | none => vmFailInvalid

def vmFail (error : Nat) : Sem Unit :=
  x.withCurrent fun a v => do
    x.update a (v.set instructionError (Bits.ofNat 64 error))
    setOnlyFlag .zf true

def withPage (pointer : Address) (badAddress ownRegion : Nat) (m : PAddr → Sem Unit) :
    Sem Unit := do
  let page ← readMem .b64 pointer
  if !(← cpu).aligned 12 page then x.vmFail badAddress
  else if page.toNat == x.region then x.vmFail ownRegion else m page.toNat

def execVmclear (a : PAddr) : Sem Unit := do
  let s := (← cpu).vmx
  let old ← image a
  let new := s.write ((x.active.lookup a).getD (s.read old)) old
  storePhysical (a + 8) (new.slice 0 (8 * (s.regionBytes - 8)))
  release [a]
  setMode (.vmxRoot
    { x with current := x.current.filter (· != a), active := x.active.filter (·.1 != a)
             left := x.left.filter (·.1 != a) })
  vmSucceed

def execVmptrld (a : PAddr) : Sem Unit := do
  let s := (← cpu).vmx
  let header ← loadPhysical 32 a
  if header.slice 0 31 != s.revision || (header.msb && !s.allows .shadowing)
  then x.vmFail wrongRevision else do
    update { x with current := some a } a (← x.activated a)
    vmSucceed

/-- The checks that VMRESUME skips are not known if the last exit came before the run. -/
def vmEntry (launched : Bool) (wrongState : Nat) : Sem Unit :=
  x.withCurrent fun a v => do
    if (← loadPhysical 8 (a + 3)).msb then vmFailInvalid
    else if (← startRegs).interruptShadow == .movSs then x.vmFail afterMovSs
    else if v.launched != launched then x.vmFail wrongState else do
      let left := x.left.lookup a
      stuckIf (((← regs).virt.pastUnknown && v.has .ept) || (launched && left.isNone))
      match ← v.entryError left with
      | some error => x.vmFail error
      | none => (VmxGuest.ofRoot x a v).enter

def dropsAllEpt : TlbOp → Bool
  | .invept root => root.isNone
  | _ => false

/-- Bit `first + kind` of the capabilities offers a kind of invalidation. Kind 0, by address, is not
modelled for a host without PAE. -/
def invalidation (kind : Gpr) (descriptor : Address) (first : Nat) (kinds : List Nat)
    (change : CpuModel → Nat → Bits 128 → Option TlbOp) : Sem Unit := do
  let k := (← readNative kind).toNat
  if !(kinds.contains k && (← cpu).vmx.eptVpid.bit (first + k))
  then x.vmFail badInvalidation else do
    match change (← cpu) k (← load 128 (← locateRun descriptor 0 16 .read)) with
    | some v => do
      stuckIf (k == 0 && !(← regs).cr4.pae)
