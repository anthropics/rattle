




















      (setVirt fun v => { v with space.refused := some site })
    (Sem.forM ControlReg.forgetRegisters (List.range' 8 24))
    let a := f.target.address
    let early ← showsIf .pdptesPassStores now.paging.usesPae
    let q := if f.target.purpose == .direct then Lookup.physical a acc.kind else .linear la acc
    let site := q.site (← regs).paging a
    misusedIf (f.cause == .misplaced)
    pages.reverse.zipIdx
    when (!early && !(← showsIf .exitKeepsBuffer shared.isEmpty)) (fence .drain)
    when (f.cause == .notPresent || f.cause == .permissions)
  adoptCached
  changeTlb (.flush f)
  changeTlb .newControls
  changeTlb .vmEntry
  commit
  dropPdptes
  fence .drain
  flushEach flushes
  let free := 8 * logRoom index
  let left := (← startRegs).paging.space.or refused
  let now ← regs
  let pages ← ask (.virt .logged)
  let shared := if left.any (·.asid == 0#32) then [TlbFlush.withoutVpids] else []
  misusedIf (now.cr0.pg && left.any fun s => s.asid != 0#32 && !s.host.sameMode now.hostPaging)
  misusedIf (← ask (.virt .unflushed))
  persistVirt fun v => { v with space.logRoom := some 0 }
  return (index - Bits.ofNat 64 pages.length) &&& 0xFFFF#64
  Sem.forM (fun f => changeTlb (.flush f)) flushes
  Sem.forM (fun site => changeTlb (.settle site)) r.virt.space.refused.toList
  Sem.forM (fun x => storePhysical (page.toNat + 8 * (index.toNat - x.2)) (Bits.ofNat 64 x.1))
  settleNestedFault now
  setVirt fun v => { v with space := s }
  switchTo .blank shared
  switchTo s (if s.asid == 0#32 then [.withoutVpids] else [])
  unlessShown .entryKeepsBuffer (fence .drain)
  unlessShown .guestSwitchKeepsPrefetch discardPrefetch
  when (free != 0) (occupy page.toNat free)
  when (free != pageBytes) (lease (page.toNat + free) (pageBytes - free))
  when (← regs).paging.usesPae (flushEach shared)
  when (← startRegs).virt.inGuest do
  whenShownIf .switchLosesRegisters ((← regs).efer.lma && !long)
  | .pageFault la acc (.nested f) => do
  | _ => pure ()
  ⟨r.efer.lma, r.cr4.la57, r.cr4.pae, r.cr4.pse, r.efer.nxe, r.cr0.cd, r.pat⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How entries and exits switch address spaces. -/
/-- An exit for a nested fault starts with this. -/
/-- Before an entry or exit, with whether long mode is on after it. -/
/-- No flag is set from here on. Returns the new index. -/
/-- Older stores reach memory first. -/
/-- Take over what is cached for the new space. -/
/-- The flushes come before the walker sees the new registers. -/
/-- The host's own translations may date from before the entry. An exit that flushes waits for
/-- The log of dirty pages has 512 entries and is filled downwards. SDM 3C 31.3.6,
/-- The processor may fill the free entries at any time. -/
@[expose] public section
APM 2 15.25.15. -/
def adoptCached : Sem Unit := do
def changeTlb (v : TlbOp) : Sem Unit := ask (.changeTlb v)
def closeLog (page index : Bits 64) : Sem (Bits 64) := do
def enterSpace (s : GuestSpace) : Sem Unit := do
def flush (f : TlbFlush) : Sem Unit := do
def flushEach (flushes : List TlbFlush) : Sem Unit :=
def leaveLongModeUnless (long : Bool) : Sem Unit := do
def leaveSpace (refused : Option GuestSpace) : Sem Unit := do
def logRoom (index : Bits 64) : Nat := if index.toNat <ᵇ 512 then index.toNat + 1 else 0
def NestedFault.physical (f : NestedFault) : Bits 64 := Bits.ofNat 64 f.target.address
def noteNestedFault : Exception → Sem Unit
def openLog (page index : Bits 64) : Sem Unit := do
def Regs.hostPaging (r : Regs) : HostPaging :=
def settleNestedFault (r : Regs) : Sem Unit :=
def switchTo (s : GuestSpace) (flushes : List TlbFlush) : Sem Unit := do
end Virt
end X86
module
namespace Virt
namespace X86
older stores. An exit to PAE paging and an entry that fails need not. -/
open Insn Sem
public import X86.Insn.System.ControlReg
public import X86.Machine.Guest.GuestTlb
public import X86.Machine.Guest.TlbFlush
public import X86.Virt.ControlMemory
