












    (persist fun r => { r with virt.space.pdptes := top })
    let table ← hostAddress (Walk.topTable r) .read
    parAll ((List.range 4).map fun i => load 64 (List.range' (table + 8 * i) 8))
    when (!(← ask (.virt (.isRam table)))) (stuck .memory)
    when (!r.usesEpt && r.onApicAccessPage table) (stuck .controlBlock)
  ask (.changeTlb v)
  fence .drain
  if !r.usesPae || r.usesNpt then pure [] else do
  if (← regs).paging.nested.isSome then lift (Physical.translatePhysical a kind) else pure a
  let c ← cpu
  let wide := r.cr0.pg && !r.cr4.pae && r.cr3.frame >>> 20 != 0#40
  persist change
  pure (top.filter fun e => PageEntry.hasReservedBit e c r .paePdpt)
  serialize
  stuckIf (wide && (← quirk .shortPagingWideRoot))
  when ((← regs).paging.usesEpt && !top.isEmpty)
  | .pageFault _ _ (.nested _) => pure ()
  | .pageFault la acc _ => ask (.changeTlb (.faulted la acc))
  | _ => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Loading CR3 under PAE paging reads the four top entries. SDM 3A 5.4.1, APM 2 5.5.3. -/
/-- 32-bit paging with the upper half of CR3 set is not modelled where that half may count. -/
/-- Change the registers, then the cached translations. Older stores reach memory first. -/
/-- Run when an exception is raised (`Tlb.afterFault`). Faults in the second table are left to
/-- The low bits of CR3 that count without context identifiers: two cache controls, and under PAE
/-- The physical address of a guest-physical one. Without nested paging they are equal. -/
/-- The top entries with reserved bits. -/
/-- The top entries, if `r` loads them. APM 2 15.25.10, SDM 3C 32.4.6.2. -/
@[expose] public section
`TlbOp.settle`. -/
def badPdptes (r : Paging) (top : List PageEntry) : Sem (List PageEntry) := do
def changeTlbAfter (change : Regs → Regs) (v : TlbOp) : Sem Unit := do
def checkShortRoot (r : Paging) : Sem Unit := do
def dropFaulted : Exception → Sem Unit
def dropPdptes : Sem Unit := do when (← regs).paging.usesPae (ask (.changeTlb .dropPdptes))
def hostAddress (a : PAddr) (kind : AccessKind) : Sem PAddr := do
def keepPdptes (top : List PageEntry) : Sem Unit := do
def pdptes (r : Paging) : Sem (List PageEntry) :=
def usedRootBits (r : Paging) : Bits 12 := if Walk.topLevel r == .paePdpt then 0xFF8#12 else 0x18#12
end X86.Sem
module
namespace X86.Sem
paging part of the address. -/
public import X86.Machine.Guest.GuestTlb
public import X86.Sem.Access
