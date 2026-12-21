

























      else pure false
    (checkPdptes { r.paging with cr4 := x })
    (if keep then .dropFailedWalks else .invpcidContext (if pcide then low else 0#12))
    -- On AMD a write of the value that CR8 shows may change nothing, against APM 2 16.6.4.
    ask (.changeTlb (.addPdptes top))
    checkPdptes (change r).paging
    else if x.pke && !r.cr4.pke then showsBare .keysKeepTlb
    else pure true
    gpIf (v >>> 4 != 0#64)
    if kept then anyWithin 15#64 else do pure (read (← regs) .cr8)
    if x.pse != r.cr4.pse || (x.smep && !r.cr4.smep) then showsBare .controlsKeepTlb
    if ← showsIf .initKeepsCr8 (a.priorityReset && !same) then maybe update else update
    let a ← ask .readApic
    let found ← translateLinear la .execute
    let kept ← if ← shows .initKeepsCr8 then do pure (← ask .readApic).priorityReset
    let low ← anyOf 0#4 (if same then [a.subPriority] else [])
    let same := (← quirk .amdApic) && v.slice 0 4 == (← regs).cr8
    let top ← loadPdptes (change r).paging
    let update := setTpr (v.slice 0 4 ++ low)
    maybe gp
    mayGpIf (← quirk .unusedControlBitsLoose)
    modifyRegs fun r => { r with cr2 := v }
    pure (found == (← hostAddress la.toNat .execute))
    pure used
    pure { x with spare := ← anyWithin unused }
    reload
    reload
    serialize
    unlessShown .cr8WriteKeepsBuffer serialize
    writeApic fun b => { b with priorityMoved := true }
   (19, .keyLocker), (20, .smep), (21, .smap), (22, .pku), (23, .cetSs), (23, .cetIbt),
   (24, .pks), (25, .uintr), (27, .lass), (28, .lam), (32, .fred)]
  0x7FF#64 ||| Bits.ofFlags 64 ((Cr4.optional.filter (c.has ·.2)).map fun x => (x.1, true))
  [(11, .umip), (12, .la57), (13, .vmx), (14, .smx), (16, .fsgsbase), (17, .pcid), (18, .xsave),
  ask (.changeTlb v)
  changeTlbAfter (fun s => { s with cr0 := x, efer.lma := false }) .dropAll
  changeTlbAfter change .newControls
  changeTlbAfter change v
  checkPdptes (change r).paging
  checkShortRoot r
  dropPdptes
  else do
  else pure x.low
  else pure { x with spare := unused }
  fence .drain
  gpIf (!Bits.subsetOf v (Cr4.implemented (← cpu)))
  gpIf ((x.cet && !r.cr0.wp) || (x.pcide && !r.cr4.pcide && r.cr3.low != 0#12))
  gpIf ((x.pg && !x.pe) || (x.nw && !x.cd) || (!x.pg && r.cr4.pcide) || (!x.wp && r.cr4.cet))
  gpIf (address >>> 52 != 0#64 || (tooHigh && !c.hasQuirk .unusedControlBitsLoose))
  gpIf (bad.any (·.present) && !(← quirk .pdptesOnDemand))
  gpIf (if r.efer.lma then !x.pae else x.pcide)
  gpIf (r.efer.lma && x.la57 != r.cr4.la57)
  gpIf (r.efer.lme && (!r.cr4.pae || r.cs.codeSize == .code64 || r.cs.codeSize == .reserved))
  gpIf (r.efer.lme && r.tr.size == .b16 && (← quirk .longModeChecksTask))
  gpIf (r.in64BitMode && (← quirk .pagingModeLocked))
  gpIf (v >>> 32 != 0#64)
  gpIf (← showsIf .pdptesRefused (!bad.isEmpty))
  if flush || reloads then reloadAfter change drop else changeTlbAfter change drop
  if x.pg == old.pg then serialize else if x.pg then enablePaging x else disablePaging x
  if ← showsIf .cr0DropsUnused (unused != 0#64) then do
  if ← showsIf .cr3DropsUnused (x.low != used) then do
  if ← showsIf .pdptesPassStores r.paging.usesPae then do
  keepPdptes top
  let address := v &&& ~~~Bits.ofFlags 64 [(61, c.has .lam), (62, c.has .lam), (63, pcide)]
  let bad ← badPdptes r top
  let c ← cpu
  let c ← cpu
  let change := fun (s : Regs) => { s with cr0 := x, efer.lma := s.efer.lme }
  let change := fun (s : Regs) => { s with cr3 := { x with low := low } }
  let change := fun (s : Regs) => { s with cr4 := x }
  let drop := if kept && !flush then TlbOp.dropFailedWalks else .dropAll
  let flush := x.pge != r.cr4.pge || x.pae != r.cr4.pae || (r.cr4.pcide && !x.pcide)
  let keep := pcide && v.msb
  let kept ←
  let la := Segmentation.instructionStart r
  let low ← if pcide then pure x.low else keptLow x
  let narrow := if 16 ≤ᵇ n then 0 else if c.has .avx then 256 else 128
  let old ← startRegs
  let pcide := r.cr4.pcide
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← startRegs
  let reload := reloadAfter change
  let reloads := x.pse != r.cr4.pse || (x.smep != r.cr4.smep && !(← quirk .pdptesOnDemand))
  let same : Sem Bool := do
  let same := r.cr0.toBits == old.cr0.toBits && r.cr4.toBits == old.cr4.toBits
  let tooHigh := address >>> c.physBits != 0#64
  let top ← pdptes r
  let u := if same then ChipResult.controlMove else .modeChange
  let unused := if ← quirk .unusedControlBitsLoose then v &&& Cr0.unused else 0#64
  let used := x.low &&& usedRootBits (← regs).paging
  let v ← anyBits (if c.has .avx512f then 512 else narrow)
  let x := Cr0.ofBits v
  let x := Cr3.ofBits v
  let x := Cr4.ofBits v
  let x ← storedCr0 v
  mayGpIf (!Bits.subsetOf v (Cr4.implemented (← cpu).asReported))
  mayGpIf tooHigh
  modifyRegs fun r => { r with vec := r.vec.set (Bits.ofNat 5 n) (Bits.zext 512 v) }
  modifyRegs fun s => { s with cr0 := x }
  persist change
  pure top
  stuckIf (← showsIf .la57Changes (r.efer.lma && x.la57 != r.cr4.la57))
  stuckIf r.in64BitMode
  stuckIf x.cd
  stuckUnless (!x.fred || (← quirk .fredDocumented))
  stuckUnless (← onFault same fun e => pure (e.isNestedPageFault && la.toNat % pageBytes != 0))
  switchPaging r.cr0 x
  void (loadPdptes r)
  when (!r.virt.inGuest && !(← showsBare .keysKeepTlb)) (ask (.changeTlb .dropAll))
  when ([Cr4.pae, Cr4.pge, Cr4.pse, Cr4.smep].any fun bit => bit x != bit r.cr4)
  when (n <ᵇ 16 || (← regs).xcr0.apx) do setGpr (.ofNumber n) (← anyBits 64)
  when (r.paging.usesPae && x.cet != r.cr4.cet) (mayCheckPdptes { r.paging with cr4 := x })
  when (r.paging.usesPae && x.pg && x.wp != r.cr0.wp) (mayCheckPdptes r.paging)
  when (← showsBare .writeProtectLoadsPdptes) (checkPdptes r)
  when r.efer.lme (usuallyKeepUpperHalves .legacyUpperHalvesLost)
  when r.usesPae (fence .drain)
  whenQuirk .controlMoveClobbersFlags (undefinedFlags u [← gpr moved]).write
  whenShown .pagingSwitchNeedsIdentity requireIdentity
  whenShown .pagingSwitchNeedsIdentity requireIdentity
  whenShownIf .pagingOffLosesRegisters r.efer.lma (Sem.forM forgetRegisters (List.range' 8 24))
  | .cr0 => 0
  | .cr0 => r.cr0.toBits
  | .cr0 => writeCr0 v
  | .cr2 => 2
  | .cr2 => do
  | .cr2 => r.cr2
  | .cr3 => 3
  | .cr3 => r.cr3.toBits
  | .cr3 => writeCr3 v
  | .cr4 => 4
  | .cr4 => r.cr4.toBits
  | .cr4 => writeCr4 v
  | .cr8 => 8
  | .cr8 => Bits.zext 64 r.cr8
  | .cr8 => do
  | .cr8 => do
  | cr => do return cr.read (← regs)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! MOV to and from control registers. Under `controlsKeepTlb` and `keysKeepTlb` only invalidations
/-- Before a new root or paging mode takes effect. -/
/-- Bits above 10 exist only with a feature. -/
/-- Code that switches paging must have equal linear and physical addresses. If the host's tables
/-- General and vector register `n`, as far as they exist; R16 to R31 only if XCR0 enables them. -/
/-- Long mode ends with paging. APM 2 14.7 does not say what this does in 64-bit code. -/
/-- Old walks of the context being entered go before the walker can use them. -/
/-- Running with caches disabled is not modelled. -/
/-- The value a write leaves. On AMD it usually keeps unused bits. -/
/-- What MOV reads. The value that CR8 had before INIT is not tracked. -/
/-- With context identifiers on, the top bit asks to keep cached translations. -/
/-- With EFER.LME set this enters long mode (SDM 3A 12.8.5, APM 2 14.6). Walks cached before an
/-- Without context identifiers some low bits are unused. -/
@[expose] public section
def checkPdptes (r : Paging) : Sem Unit := do
def clobberFlags (moved : Gpr) : Sem Unit := do
def Cr4.implemented (c : CpuModel) : Bits 64 :=
def Cr4.optional : List (Nat × Feature) :=
def disablePaging (x : Cr0) : Sem Unit := do
def enablePaging (x : Cr0) : Sem Unit := do
def forgetRegisters (n : Nat) : Sem Unit := do
def keptLow (x : Cr3) : Sem (Bits 12) := do
def loadPdptes (r : Paging) : Sem (List PageEntry) := do
def mayCheckPdptes (r : Paging) : Sem Unit := do
def number : ControlReg → Nat
def read (r : Regs) : ControlReg → Bits 64
def reloadAfter (change : Regs → Regs) (v : TlbOp) : Sem Unit := do
def requireIdentity : Sem Unit := do
def shown : ControlReg → Sem (Bits 64)
def storedCr0 (v : Bits 64) : Sem Cr0 := do
def switchPaging (old x : Cr0) : Sem Unit :=
def write (v : Bits 64) : ControlReg → Sem Unit
def writeCr0 (v : Bits 64) : Sem Unit := do
def writeCr3 (v : Bits 64) : Sem Unit := do
def writeCr4 (v : Bits 64) : Sem Unit := do
end Insn.ControlReg
end X86
INIT, which clears EFER.NXE, may remain, and so may those of a guest. -/
module
namespace Insn.ControlReg
namespace X86
open Sem
public import X86.Insn.General.FlagChange
public import X86.Msr.Masks
public import X86.Sem.Fault
public import X86.Sem.PageRoot
refuse the next address within this page, the next fetch exits instead. -/
that both manuals promise are made. SDM 3A 5.10.4.1, APM 2 5.5.3. -/
