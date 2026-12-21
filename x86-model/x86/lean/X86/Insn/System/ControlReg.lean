-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.PageRoot
public import X86.Insn.General.FlagChange
public import X86.Sem.Fault
public import X86.Msr.Masks

/-! MOV to and from control registers. Under `controlsKeepTlb` and `keysKeepTlb` only invalidations
that both manuals promise are made. SDM 3A 5.10.4.1, APM 2 5.5.3. -/

@[expose] public section
namespace X86
open Sem

/-- Bits above 10 exist only with a feature. -/
def Cr4.optional : List (Nat × Feature) :=
  [(11, .umip), (12, .la57), (13, .vmx), (14, .smx), (16, .fsgsbase), (17, .pcid), (18, .xsave),
   (19, .keyLocker), (20, .smep), (21, .smap), (22, .pku), (23, .cetSs), (23, .cetIbt),
   (24, .pks), (25, .uintr), (27, .lass), (28, .lam), (32, .fred)]

def Cr4.implemented (c : CpuModel) : Bits 64 :=
  0x7FF#64 ||| Bits.ofFlags 64 ((Cr4.optional.filter (c.has ·.2)).map fun x => (x.1, true))

namespace Insn.ControlReg

def number : ControlReg → Nat
  | .cr0 => 0
  | .cr2 => 2
  | .cr3 => 3
  | .cr4 => 4
  | .cr8 => 8

def read (r : Regs) : ControlReg → Bits 64
  | .cr0 => r.cr0.toBits
  | .cr2 => r.cr2
  | .cr3 => r.cr3.toBits
  | .cr4 => r.cr4.toBits
  | .cr8 => Bits.zext 64 r.cr8

/-- What MOV reads. The value that CR8 had before INIT is not tracked. -/
def shown : ControlReg → Sem (Bits 64)
  | .cr8 => do
    let kept ← if ← shows .initKeepsCr8 then do pure (← ask .readApic).priorityReset
      else pure false
    if kept then anyWithin 15#64 else do pure (read (← regs) .cr8)
  | cr => do return cr.read (← regs)

def loadPdptes (r : Paging) : Sem (List PageEntry) := do
  checkShortRoot r
  let top ← pdptes r
  let bad ← badPdptes r top
  gpIf (bad.any (·.present) && !(← quirk .pdptesOnDemand))
  gpIf (← showsIf .pdptesRefused (!bad.isEmpty))
  keepPdptes top
  pure top

/-- Before a new root or paging mode takes effect. -/
def checkPdptes (r : Paging) : Sem Unit := do
  when r.usesPae (fence .drain)
  void (loadPdptes r)

def mayCheckPdptes (r : Paging) : Sem Unit := do
  when (← showsBare .writeProtectLoadsPdptes) (checkPdptes r)

/-- Old walks of the context being entered go before the walker can use them. -/
def reloadAfter (change : Regs → Regs) (v : TlbOp) : Sem Unit := do
  fence .drain
  ask (.changeTlb v)
  persist change
  dropPdptes
  changeTlbAfter change v

/-- Code that switches paging must have equal linear and physical addresses. If the host's tables
refuse the next address within this page, the next fetch exits instead. -/
def requireIdentity : Sem Unit := do
  let r ← regs
  let la := Segmentation.instructionStart r
  let same : Sem Bool := do
    let found ← translateLinear la .execute
    pure (found == (← hostAddress la.toNat .execute))
  stuckUnless (← onFault same fun e => pure (e.isNestedPageFault && la.toNat % pageBytes != 0))

/-- With EFER.LME set this enters long mode (SDM 3A 12.8.5, APM 2 14.6). Walks cached before an
INIT, which clears EFER.NXE, may remain, and so may those of a guest. -/
def enablePaging (x : Cr0) : Sem Unit := do
  let r ← regs
  let change := fun (s : Regs) => { s with cr0 := x, efer.lma := s.efer.lme }
  gpIf (r.efer.lme && (!r.cr4.pae || r.cs.codeSize == .code64 || r.cs.codeSize == .reserved))
  gpIf (r.efer.lme && r.tr.size == .b16 && (← quirk .longModeChecksTask))
  checkPdptes (change r).paging
  when (!r.virt.inGuest && !(← showsBare .keysKeepTlb)) (ask (.changeTlb .dropAll))
  changeTlbAfter change .newControls
  whenShown .pagingSwitchNeedsIdentity requireIdentity
  when r.efer.lme (usuallyKeepUpperHalves .legacyUpperHalvesLost)

/-- General and vector register `n`, as far as they exist; R16 to R31 only if XCR0 enables them. -/
def forgetRegisters (n : Nat) : Sem Unit := do
  let c ← cpu
  let narrow := if 16 ≤ᵇ n then 0 else if c.has .avx then 256 else 128
  let v ← anyBits (if c.has .avx512f then 512 else narrow)
  when (n <ᵇ 16 || (← regs).xcr0.apx) do setGpr (.ofNumber n) (← anyBits 64)
  modifyRegs fun r => { r with vec := r.vec.set (Bits.ofNat 5 n) (Bits.zext 512 v) }

/-- Long mode ends with paging. APM 2 14.7 does not say what this does in 64-bit code. -/
def disablePaging (x : Cr0) : Sem Unit := do
  let r ← startRegs
  gpIf (r.in64BitMode && (← quirk .pagingModeLocked))
