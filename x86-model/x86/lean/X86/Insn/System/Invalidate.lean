-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Machine.Guest.TlbFlush
public import X86.Machine.Guest.GuestTlb
public import X86.Insn.ReadWrite
public import X86.Sem.PageRoot

/-! Instructions that drop cached translations. SDM 3A 5.10.4.1, APM 2 5.5.3. -/

@[expose] public section
namespace X86

def CpuModel.asidCount (c : CpuModel) : Bits 32 := (c.cpuid 0x8000000A 0).ebx

namespace Insn
open Sem

def invalidate (v : TlbOp) : Sem Unit := changeTlbAfter (fun r => r) v

/-- A non-canonical address does nothing, so it may not serialize. With EFER.UAIE, an address in DS
or ES first loses its tag. SDM 2 and APM 3 INVLPG, APM 2 5.10.2. -/
def execInvlpg (a : Address) : Sem Unit := do
  let r ← regs
  let whole ← linearStart a
  let drops := r.efer.uaie && (a.seg == .ds || a.seg == .es)
  let la := if drops then Segmentation.untag r whole else whole
  when (Segmentation.canonical r la) (invalidate (.invlpg la))

/-- Nothing is cached for an address that paging cannot use. SDM 3A 4.5.4. -/
def invalidatePageIn (pcid : Bits 12) (la : Bits 64) : Sem Unit := do
  if Walk.translatable (← regs).paging la then invalidate (.invpcidAddress pcid la) else serialize

/-- Kinds 0 to 3 drop one address, one context, everything, and all but global pages. -/
def execInvpcid (kind context la : Bits 64) : Sem Unit := do
  let pcid := context.slice 0 12
  gpIf (context >>> 12 != 0#64)
  gpIf (!kind.bit 1 && !(← regs).cr4.pcide && pcid != 0#12)
  match kind.bit 1, kind.bit 0 with
  | false, false => do
    gpIf (!(← cpu).canonical la)
    invalidatePageIn pcid la
  | false, true => invalidate (.invpcidContext pcid)
  | true, false => invalidate .dropAll
  | true, true => invalidate .dropAllButGlobal

/-- Guest 0 is the host. In the running space, other contexts may keep the page.
APM 2 5.5.3, 15.16.2 and 15.25.1. -/
def execInvlpga (guest : Bits 32) (la : Bits 64) : Sem Unit := do
  let r := (← regs).paging
  if guest == r.asid then
    invalidate (.flush { TlbFlush.invlpga guest la .guestTables with pcid := some r.pcid })
  else do
    let spares ← shows .invlpgaSparesNested
    invalidate (.flush (.invlpga guest la (if spares then .nothing else .guestTables)))

/-- The operands of INVLPGB. APM 3 INVLPGB. -/
