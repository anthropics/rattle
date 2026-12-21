-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.ReadWrite
public import X86.Syntax.System

/-! Enclaves, trusted launch, memory encryption and wrapped keys. No modelled state has an enclave,
an encrypted guest or memory under a programmed key. -/

@[expose] public section
namespace X86.Insn
open Sem

def udUnlessCpl0 : Sem Unit := do udIf ((← regs).cpl != ring0)

def blockAt (g : Gpr) (alignment : Nat) : Sem Address := do
  let a : Address := .inReg .ds g (if (← regs).in64BitMode then .b64 else .b32)
  requireAligned a alignment
  pure a

def requireEnclaves : Sem Unit := do
  gpIf (!(← regs).cr0.pg)
  gpIf (!(← PlatformMsr.setting IntelMsr.featureControl).any IntelMsr.enablesEnclaves)

def requireSmx : Sem Unit := do udIf (!(← regs).cr4.smxe)

def execEncls : Sem Unit := do
  udIn8086Mode
  udUnlessCpl0
  requireEnclaves
  stuck .system

def eenter : Bits 32 := 2#32
def eresume : Bits 32 := 3#32

/-- Outside an enclave only these two functions are allowed. They fault if RBX points to RAM;
enclave memory is not RAM, so reaching it is stuck. -/
def execEnclu : Sem Unit := do
  let r ← regs
  udIn8086Mode
  nmIf r.cr0.ts
  udIf (!r.inUserMode)
  gpIf (![eenter, eresume].contains (← readGpr .b32 .rax))
  gpIf (!r.cr0.ne || r.cs.codeSize == .code16)
  requireEnclaves
  mayGpIf (!r.in64BitMode)
  let thread ← blockAt .rbx pageBytes
  let kind ← anyOf AccessKind.read [.write]
  void (locateMem thread 1 kind)
  let la ← linearPart thread 0 1 kind
  raise (.pageFault la (← programAccess kind) (← anyOf .notEnclave [.permissions]))

/-- Functions 0 and 6 report what the platform supports. The others are for the kernel. -/
def execGetsec : Sem Unit := do
  requireSmx
  let function ← readGpr .b32 .rax
  let report := fun (g : Gpr) => do setGpr g (← anyBits 64)
  when (function != 0#32) (maybe ud)
  if function == 0#32 then report .rax
  else if function == 6#32 then Sem.forM report [.rax, .rbx, .rcx]
  else do
    requireCpl0
    stuck .system

/-- Invalid until bit 24 enables the table of page owners, which a hypervisor may hide.
Narrower code faults as user code does. APM 2 3.2.1 and 15.36.2. -/
def refuseSnp : Sem Unit := do
  if (← regs).cpl == ring0 && (← regs).in64BitMode then do
    stuckIf ((← cpu).has .hypervisor)
    stuckIf (← PlatformMsr.isSet AmdMsr.syscfg 24)
  else maybe gp
  ud
