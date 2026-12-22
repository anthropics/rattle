




















    let result := ((← anyBits 2048) &&& sealed) ||| (block &&& control)
    reportStatus 0#64
    requireCpl0
    requireCpl0
    storeAt .bytewise .plain .ds (← gpr .rcx) result
    stuck .system
    stuck .system
    stuck .system
    stuckIf ((← cpu).has .hypervisor)
    stuckIf (← PlatformMsr.isSet AmdMsr.syscfg 24)
    touchBlock dst .write
    udIf (!(← cpu).has .hypervisor)
    udIf (!(← regs).cr4.kl)
  Bits.zext 2048 (Bits.allOnes bits) <<< (8 * firstByte)
  else do
  else if function == 6#32 then Sem.forM report [.rax, .rbx, .rcx]
  else maybe gp
  gpIf (!(← PlatformMsr.setting IntelMsr.featureControl).any IntelMsr.enablesEnclaves)
  gpIf (!(← regs).cr0.pg)
  gpIf (![eenter, eresume].contains (← readGpr .b32 .rax))
  gpIf (!r.cr0.ne || r.cs.codeSize == .code16)
  gpIf ((← gpr .rbx) == (← gpr .rcx))
  gpIf (Bits.ult (if (← regs).in64BitMode then 2#32 else 0#32) function)
  gpIf (block &&& ~~~(sealed ||| challenge ||| control) != 0#2048)
  if (← regs).cpl == ring0 && (← regs).in64BitMode then do
  if function == 0#32 then report .rax
  if ← anyBool then reportStatus 1#64 else do
  let a : Address := .inReg .ds g (if (← regs).in64BitMode then .b64 else .b32)
  let block ← loadAt .bytewise .ds (← gpr .rbx) 2048
  let challenge := blockField 128 256
  let control := blockField 160 1
  let dst ← blockAt .rcx 256
  let function ← readGpr .b32 .rax
  let function ← readGpr .b32 .rax
  let kind ← anyOf AccessKind.read [.write]
  let la ← linearPart thread 0 1 kind
  let page := Bits.zext 64 (← readGpr addressSize.size .rax) &&& ~~~0xFFF#64
  let r ← regs
  let report := fun (g : Gpr) => do setGpr g (← anyBits 64)
  let sealed := blockField 0 128 ||| blockField 24 96 ||| blockField 64 512
  let src ← blockAt .rbx 256
  let thread ← blockAt .rbx pageBytes
  maybe (touchBlock dst .write)
  maybe gp
  maybe gp
  mayGpIf (!r.in64BitMode)
  nmIf r.cr0.ts
  pure a
  raise (.pageFault la (← programAccess kind) (← anyOf .notEnclave [.permissions]))
  reportStatus (Bits.zext 64 (← anyBits 3))
  requireAligned a alignment
  requireCpl0
  requireEnclaves
  requireEnclaves
  requireSmx
  setFlags fun f => { f with zf := true, pf := true }
  setGpr .rax 0#64
  setGpr .rax code
  setOnlyFlag .cf true
  setOnlyFlag .zf (code != 0#64)
  stuck .system
  touchBlock (← blockAt (if function == 2#32 then .rcx else .rbx) 256) .read
  touchBlock src .read
  ud
  udIf (!r.inUserMode)
  udIn8086Mode
  udIn8086Mode
  udUnlessCpl0
  udUnlessCpl0
  udUnlessCpl0
  void (locateMem thread 1 kind)
  void (locatePart a (← anyBits 8).toNat 1 kind)
  when (function != 0#32) (maybe ud)
  whenShown .pvalidateChecksPage (void (locate seg page 1 .read))
  | .encls => execEncls
  | .enclu => execEnclu
  | .getsec => execGetsec
  | .keyLocker _ => do
  | .pbndkb => execPbndkb
  | .pconfig => execPconfig
  | .pvalidate seg addressSize => execPvalidate seg addressSize
  | .rmpadjust | .rmpquery => udWithoutVm
  | .rmpread | .rmpupdate | .psmash => refuseSnp
  | .snp op => op.run
  | .tdcall => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Enclaves, trusted launch, memory encryption and wrapped keys. No modelled state has an enclave,
/-- Any byte of a block may be the first to fault. -/
/-- Functions 0 and 6 report what the platform supports. The others are for the kernel. -/
/-- Invalid until bit 24 enables the table of page owners, which a hypervisor may hide.
/-- Outside an enclave only these two functions are allowed. They fault if RBX points to RAM;
/-- Outside an encrypted guest it returns 0, and CF says that the page is unchanged. -/
/-- RMPADJUST and RMPQUERY need an encrypted guest. -/
/-- The fields that depend on the platform's secret key get any value. SDM 2B Table 4-13. -/
/-- The keys are not modelled, so any request may be refused or fail. A bad request may give an
@[expose] public section
an encrypted guest or memory under a programmed key. -/
def blockAt (g : Gpr) (alignment : Nat) : Sem Address := do
def blockField (firstByte bits : Nat) : Bits 2048 :=
def Confidential.run : Confidential → Sem Unit
def eenter : Bits 32 := 2#32
def eresume : Bits 32 := 3#32
def execEncls : Sem Unit := do
def execEnclu : Sem Unit := do
def execGetsec : Sem Unit := do
def execPbndkb : Sem Unit := do
def execPconfig : Sem Unit := do
def execPvalidate (seg : Seg) (addressSize : Size16Up) : Sem Unit := do
def refuseSnp : Sem Unit := do
def reportStatus (code : Bits 64) : Sem Unit := do
def requireEnclaves : Sem Unit := do
def requireSmx : Sem Unit := do udIf (!(← regs).cr4.smxe)
def SnpOp.run : SnpOp → Sem Unit
def touchBlock (a : Address) (kind : AccessKind) : Sem Unit := do
def udUnlessCpl0 : Sem Unit := do udIf ((← regs).cpl != ring0)
enclave memory is not RAM, so reaching it is stuck. -/
end X86.Insn
module
namespace X86.Insn
Narrower code faults as user code does. APM 2 3.2.1 and 15.36.2. -/
open Sem
public import X86.Insn.ReadWrite
public import X86.Msr.Msr
public import X86.Syntax.System
unlisted status instead of #GP (Intel erratum ADL077). SDM 2B PCONFIG. -/
