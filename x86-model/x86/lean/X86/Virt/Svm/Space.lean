









     (3, f.cause == .misconfigured), (4, fetch), (6, acc.isShadow), (32, !table), (33, table),
     (37, f.shadow && !unmarked)])
    [(0, f.cause != .notPresent), (1, acc.stores), (2, acc.isUser || !byLevel || wrong),
    apicPage := if v.xAvic then some (.guest (v.frame apicBar) (v.frame backingPage)) else none }
    else shows .nestedFetchMarked
    else showsIf .absentEntryUnmarked (f.shadow && f.cause != .permissions)
    host := host.hostPaging, pdptes := [], refused := none
    logRoom := if v.logs then some (logRoom v.logIndex) else none
    nested := if v.nests then some (.npt (v.word nestedCr3) controls) else none
    sharesMisses := false
    v.control sssEnable && host.cr4.pae && host.efer.nxe⟩
    v.tlbCommand
    | _ => false
    | some (.npt _ c) => (c.gmet && acc.isFetch) || (c.sss && acc.isShadow)
   (Save.efer, bitsAt [8, 10, 11])].all fun x => (v.word x.1 ^^^ old.word x.1) &&& x.2 == 0#64
  [(0, []), (1, [.allAsids]), (3, [.oneAsid asid]), (7, [.asidKeepGlobals asid])].lookup
  [(Save.cr0, bitsAt [29, 30, 31]), (Save.cr3, everyBit), (Save.cr4, bitsAt [4, 5, 7]),
  if f.target.access.isFetch then anyOf f.physical [f.physical.splice 0 0#12] else pure f.physical
  let acc := f.target.access
  let asid := v.guestAsid
  let byLevel := match r.nested with
  let controls : NptControls := ⟨v.control rogptEnable, v.control gmetEnable,
  let fetch ← if r.guest.host.pae && r.guest.host.nxe then pure acc.isFetch
  let table := f.target.purpose.isTable
  let unmarked ← if table && f.shadow then do pure !(← shows .svmReportsFree)
  let wrong ← showsIf .trappedFetchLooksUser byLevel
  pure (Bits.ofFlags 64
  { asid := v.guestAsid
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The address space that a VMCB describes, and what an exit reports of it. -/
/-- A fetch may report only its page. -/
/-- APM 2 15.25.5, 15.25.13 and 15.25.14. -/
/-- NW, CD, PG, CR3, PSE, PAE, PGE, LME, LMA and NXE are the same. APM 2 15.16. -/
/-- The accesses that GMET and SSS check keep the guest's privilege. The SSS mark of a guest's table
/-- What TLB control asks for, or `none` for a reserved value. APM 2 15.16.1. -/
@[expose] public section
def errorCode (r : Paging) : Sem (Bits 64) := do
def reported : Sem (Bits 64) :=
def Vmcb.flushes (v : Vmcb) : Option (List TlbFlush) :=
def Vmcb.samePaging (v old : Vmcb) : Bool :=
def Vmcb.space (v : Vmcb) (host : Regs) : GuestSpace :=
end NestedFault
end X86
is usually left out. APM 2 15.25.6. -/
module
namespace NestedFault
namespace X86
open Insn Sem
public import X86.Virt.Space
variable (f : NestedFault)
