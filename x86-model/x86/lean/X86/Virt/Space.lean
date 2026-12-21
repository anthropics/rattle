-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Virt.ControlMemory
public import X86.Machine.Guest.TlbFlush
public import X86.Machine.Guest.GuestTlb

/-! How entries and exits switch address spaces. -/

@[expose] public section
namespace X86
open Insn Sem

def Regs.hostPaging (r : Regs) : HostPaging :=
  ⟨r.efer.lma, r.cr4.la57, r.cr4.pae, r.cr4.pse, r.efer.nxe, r.cr0.cd, r.pat⟩

/-- The log of dirty pages has 512 entries and is filled downwards. SDM 3C 31.3.6,
APM 2 15.25.15. -/
def logRoom (index : Bits 64) : Nat := if index.toNat <ᵇ 512 then index.toNat + 1 else 0

namespace Virt

def changeTlb (v : TlbOp) : Sem Unit := ask (.changeTlb v)

/-- Before an entry or exit, with whether long mode is on after it. -/
def leaveLongModeUnless (long : Bool) : Sem Unit := do
  whenShownIf .switchLosesRegisters ((← regs).efer.lma && !long)
    (Sem.forM ControlReg.forgetRegisters (List.range' 8 24))

def flushEach (flushes : List TlbFlush) : Sem Unit :=
  Sem.forM (fun f => changeTlb (.flush f)) flushes

/-- The flushes come before the walker sees the new registers. -/
def switchTo (s : GuestSpace) (flushes : List TlbFlush) : Sem Unit := do
  flushEach flushes
  setVirt fun v => { v with space := s }
  commit
  unlessShown .guestSwitchKeepsPrefetch discardPrefetch

/-- Older stores reach memory first. -/
def flush (f : TlbFlush) : Sem Unit := do
  fence .drain
  changeTlb (.flush f)

/-- Take over what is cached for the new space. -/
def adoptCached : Sem Unit := do
  changeTlb .vmEntry
  misusedIf (← ask (.virt .unflushed))

def enterSpace (s : GuestSpace) : Sem Unit := do
  unlessShown .entryKeepsBuffer (fence .drain)
