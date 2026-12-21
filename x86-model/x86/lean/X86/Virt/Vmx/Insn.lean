





















             left := x.left.filter (·.1 != a) })
        .invvpidKeepGlobals vpid][kind]?.map .flush
      invalidate v
      let left := x.left.lookup a
      match ← v.entryError left with
      stuckIf (((← regs).virt.pastUnknown && v.has .ept) || (launched && left.isNone))
      stuckIf (k == 0 && !(← regs).cr4.pae)
      vmSucceed
      when (dropsAllEpt v) forgetPast
      | none => (VmxGuest.ofRoot x a v).enter
      | some error => x.vmFail error
    (change : CpuModel → Nat → Bits 128 → Option TlbOp) : Sem Unit := do
    else if (← startRegs).interruptShadow == .movSs then x.vmFail afterMovSs
    else if v.launched != launched then x.vmFail wrongState else do
    if (← loadPhysical 8 (a + 3)).msb then vmFailInvalid
    lease page.toNat 4
    match change (← cpu) k (← load 128 (← locateRun descriptor 0 16 .read)) with
    occupyFrom page.toNat 4
    Sem Unit := do
    setMode (.vmxRoot ⟨page.toNat, none, [], []⟩)
    setMonitored []
    setOnlyFlag .zf true
    store (← locateMem dst 8 .write) ((x.current.map (Bits.ofNat 64)).getD everyBit)
    stuckUnless ((← PlatformMsr.held (Bits.ofNat 32 IntelMsr.smmMonitorCtl)).any (!·.bit 0))
    update { x with current := some a } a (← x.activated a)
    vmSucceed
    vmSucceed
    vmSucceed
    x.invalidation kind descriptor EptCapability.inveptKinds [1, 2] inveptOp
    x.invalidation kind descriptor EptCapability.invvpidKinds [0, 1, 2, 3] invvpidOp
    x.update a (v.set instructionError (Bits.ofNat 64 error))
    x.withCurrent fun a v => writeField x.vmFail (x.update a) v size number src
    { x with current := x.current.filter (· != a), active := x.active.filter (·.1 != a)
    | none => x.vmFail badInvalidation
    | some v => do
  checkLeases
  else [TlbFlush.invvpidAddress vpid la, .invvpidContext vpid, .invvpidAll,
  else if (← loadPhysical 32 page.toNat) != Bits.zext 32 s.revision then vmFailInvalid else do
  else if c.acceptsEptPointer pointer then some (.invept (some (PageEntry.frame pointer 12)))
  else if page.toNat == x.region then x.vmFail ownRegion else m page.toNat
  else none
  gpIf (!(← PlatformMsr.setting IntelMsr.featureControl).any (Bits.subsetOf (bitsAt [0, 2])))
  gpIf (!s.cr0.admits everyBit r.cr0.toBits || !s.cr4.admits everyBit r.cr4.toBits)
  if !(kinds.contains k && (← cpu).vmx.eptVpid.bit (first + k))
  if !(← cpu).aligned 12 page then vmFailInvalid
  if !(← cpu).aligned 12 page then x.vmFail badAddress
  if descriptor.field 16 48 != 0 || (kind != 2 && vpid == 0#32) || (kind == 0 && !c.canonical la)
  if header.slice 0 31 != s.revision || (header.msb && !s.allows .shadowing)
  if kind == 2 then some (.invept none)
  let header ← loadPhysical 32 a
  let k := (← readNative kind).toNat
  let la := descriptor.lane 64 1
  let new := s.write ((x.active.lookup a).getD (s.read old)) old
  let old ← image a
  let page ← readMem .b64 pointer
  let page ← readMem .b64 pointer
  let pointer := descriptor.lane 64 0
  let r ← regs
  let s := (← cpu).vmx
  let s := (← cpu).vmx
  let s := (← cpu).vmx
  let vpid := descriptor.slice 0 32
  match (← regs).virt.mode, op with
  match x.active.find? (some ·.1 == x.current) with
  misusedIf (← showsIf .unclearedVmcsLingers !x.active.isEmpty)
  op.require
  release [a]
  Sem.forM renew (← regs).virt.leases
  setLeases fun _ => []
  setMode (.vmxRoot
  setMode .bare
  setMonitored []
  storePhysical (a + 8) (new.slice 0 (8 * (s.regionBytes - 8)))
  then none
  then x.vmFail badInvalidation else do
  then x.vmFail wrongRevision else do
  vmSucceed
  vmSucceed
  when (← cpu).vmx.dualMonitor do
  writeApic fun a => { a with sipiVector := none }
  x.vmFail callInRoot
  x.withCurrent fun a v => do
  x.withCurrent fun a v => do
  | .invept kind descriptor =>
  | .invept root => root.isNone
  | .invvpid kind descriptor =>
  | .vmcall => x.execVmcall
  | .vmclear pointer => x.withPage pointer clearBadAddress clearOwnRegion x.execVmclear
  | .vmfunc | .enclv | .seamcall | .seamops | .seamret => stuck .system
  | .vmlaunch => x.vmEntry false notClear
  | .vmptrld pointer => x.withPage pointer loadBadAddress loadOwnRegion x.execVmptrld
  | .vmptrst dst => do
  | .vmread size dst number => x.withCurrent fun _ v => readField x.vmFail v size dst number
  | .vmresume => x.vmEntry true notLaunched
  | .vmwrite size number src =>
  | .vmxoff => x.execVmxoff
  | .vmxon _ => x.vmFail alreadyOn
  | .vmxRoot x, _ => x.run op
  | _ => false
  | _, .vmxon pointer => VmxRoot.execVmxon pointer
  | _, _ => stuck .system
  | none => vmFailInvalid
  | some c => m c.1 c.2
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The VMX instructions outside a guest. SDM 3C 27.11, 29.1, 33 and 35.5. -/
/-- A monitor for system management mode is not modelled. -/
/-- Bit `first + kind` of the capabilities offers a kind of invalidation. Kind 0, by address, is not
/-- No modelled state is in SMX operation or masks address bit 20. -/
/-- The checks that VMRESUME skips are not known if the last exit came before the run. -/
/-- What was not cleared may be lost. -/
@[expose] public section
def dropsAllEpt : TlbOp → Bool
def execVmcall : Sem Unit := do
def execVmclear (a : PAddr) : Sem Unit := do
def execVmptrld (a : PAddr) : Sem Unit := do
def execVmxoff : Sem Unit := do
def execVmxon (pointer : Address) : Sem Unit := do
def Insn.VmxOp.exec (op : VmxOp) : Sem Unit := do
def invalidation (kind : Gpr) (descriptor : Address) (first : Nat) (kinds : List Nat)
def inveptOp (c : CpuModel) (kind : Nat) (descriptor : Bits 128) : Option TlbOp :=
def invvpidOp (c : CpuModel) (kind : Nat) (descriptor : Bits 128) : Option TlbOp :=
def run : VmxOp → Sem Unit
def update (a : PAddr) (v : Vmcs) : Sem Unit := setMode (.vmxRoot (x.hold a v))
def vmEntry (launched : Bool) (wrongState : Nat) : Sem Unit :=
def vmFail (error : Nat) : Sem Unit :=
def withCurrent (m : PAddr → Vmcs → Sem Unit) : Sem Unit :=
def withPage (pointer : Address) (badAddress ownRegion : Nat) (m : PAddr → Sem Unit) :
end VmxRoot
end X86
modelled for a host without PAE. -/
module
namespace VmxRoot
namespace X86
open Insn Sem Virt Vmcs VmxError
public import X86.Insn.System.Invalidate
public import X86.Insn.System.VirtualMachine
public import X86.Virt.Vmx.CheckHost
public import X86.Virt.Vmx.Entry
variable (x : VmxRoot)
