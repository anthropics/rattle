
















      else if x.validAsid then .only (Bits.ofNat 32 x.asid) else .all
    (askPlatform (.invlpgb (x.flush r size)))
    asids := if r.virt.inGuest then .only r.paging.asid
    globals := x.includeGlobal && !x.validPcid
    gpIf (!(← cpu).canonical la)
    invalidate (.flush (.invlpga guest la (if spares then .nothing else .guestTables)))
    invalidate (.flush { TlbFlush.invlpga guest la .guestTables with pcid := some r.pcid })
    invalidatePageIn pcid la
    let spares ← shows .invlpgaSparesNested
    nested := if x.options.bit 0 then .bothTables else .guestTables }
    pcid := if x.validPcid then some x.pcid else none
    tables := if x.finalOnly then some [] else if r.efer.tce then pages else none
    widePages := !x.validVa
  (all.filter (· <ᵇ 2 ^ size.bits)).map (Bits.ofNat 64)
  (ecx edx : Bits 32)
  else do
  gpIf (!kind.bit 1 && !(← regs).cr4.pcide && pcid != 0#12)
  gpIf (context >>> 12 != 0#64)
  gpIf (r.cr0.pg && r.cr4.pse && !r.cr4.pae)
  gpIf (x.edx >>> (if r.cr4.pcide then 28 else 16) != 0#32 || asids <ᵇ x.asid)
  gpIf (x.options &&& ~~~known != 0#7 || c.addressLeaf.edx.field 0 16 <ᵇ x.extraPages)
  if guest == r.asid then
  if Walk.translatable (← regs).paging la then invalidate (.invpcidAddress pcid la) else serialize
  let all := (List.range (more + 1)).map fun k => x.rax.toNat + k * stride
  let asids := if r.efer.svme then c.asidCount.toNat else 0
  let c ← cpu
  let drops := r.efer.uaie && (a.seg == .ds || a.seg == .es)
  let known := Bits.ofFlags 7 [(0, c.has .invlpgbNested), (1, r.efer.enhancedTlbi)]
  let la := if drops then Segmentation.untag r whole else whole
  let more := if x.rax.toNat % stride <ᵇ pageBytes then x.extraPages else 0
  let pages := if x.validVa then some (x.addresses size) else none
  let pcid := context.slice 0 12
  let r := (← regs).paging
  let r ← regs
  let r ← regs
  let stray ← showsIf .invlpgbSeesHighBits ((r.gpr.get .rax).field 52 5 != x.rax.field 52 5)
  let stride := if x.largeStride then 512 * pageBytes else pageBytes
  let whole ← linearStart a
  match kind.bit 1, kind.bit 0 with
  mayGpIf (!r.cr4.pae || (x.asid != 0 && x.asid == asids))
  mayGpIf (x.options.bit 1 || !Segmentation.canonical r x.rax || x.ecx.field 16 15 != 0)
  rax : Bits 64
  when (!x.validVa || (Segmentation.canonical r x.rax && !stray))
  when (Segmentation.canonical r la) (invalidate (.invlpg la))
  when (x.asid != 0) checkHiddenSvm
  { pages := pages
  | false, false => do
  | false, true => invalidate (.invpcidContext pcid)
  | true, false => invalidate .dropAll
  | true, true => invalidate .dropAllButGlobal
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions that drop cached translations. SDM 3A 5.10.4.1, APM 2 5.5.3. -/
/-- A non-canonical address does nothing, so it may not serialize. With EFER.UAIE, an address in DS
/-- Every processor drops the translations by the end of the issuer's next TLBSYNC. Nothing is
/-- Global pages may stay if a context is named (AMD erratum 1455), and 4 MiB pages if an address
/-- Guest 0 is the host. In the running space, other contexts may keep the page.
/-- Kinds 0 to 3 drop one address, one context, everything, and all but global pages. -/
/-- Nested translations, an option that needs EFER bit 24, then reserved bits. -/
/-- Nothing is cached for an address that paging cannot use. SDM 3A 4.5.4. -/
/-- The addresses named, until they wrap; only the first if it is not aligned to the stride. -/
/-- The operands of INVLPGB. APM 3 INVLPGB. -/
@[expose] public section
APM 2 5.5.3, 15.16.2 and 15.25.1. -/
cached for a non-canonical address. -/
def addresses (x : Invlpgb) (size : Size) : List (Bits 64) :=
def asid (x : Invlpgb) : Nat := x.edx.field 0 16
def CpuModel.asidCount (c : CpuModel) : Bits 32 := (c.cpuid 0x8000000A 0).ebx
def execInvlpg (a : Address) : Sem Unit := do
def execInvlpga (guest : Bits 32) (la : Bits 64) : Sem Unit := do
def execInvpcid (kind context la : Bits 64) : Sem Unit := do
def extraPages (x : Invlpgb) : Nat := x.ecx.field 0 16
def finalOnly (x : Invlpgb) : Bool := x.rax.bit 4
def flush (x : Invlpgb) (r : Regs) (size : Size) : TlbFlush :=
def includeGlobal (x : Invlpgb) : Bool := x.rax.bit 3
def invalidate (v : TlbOp) : Sem Unit := changeTlbAfter (fun r => r) v
def invalidatePageIn (pcid : Bits 12) (la : Bits 64) : Sem Unit := do
def largeStride (x : Invlpgb) : Bool := x.ecx.bit 31
def options (x : Invlpgb) : Bits 7 := x.rax.slice 5 7
def pcid (x : Invlpgb) : Bits 12 := x.edx.slice 16 12
def run (x : Invlpgb) (size : Size) : Sem Unit := do
def validAsid (x : Invlpgb) : Bool := x.rax.bit 2
def validPcid (x : Invlpgb) : Bool := x.rax.bit 1
def validVa (x : Invlpgb) : Bool := x.rax.bit 0
end Insn
end Invlpgb
end X86
is. A guest reaches only itself. -/
module
namespace Insn
namespace Invlpgb
namespace X86
open Sem
or ES first loses its tag. SDM 2 and APM 3 INVLPG, APM 2 5.10.2. -/
public import X86.Insn.ReadWrite
public import X86.Machine.Guest.GuestTlb
public import X86.Machine.Guest.TlbFlush
public import X86.Sem.Fault
public import X86.Sem.PageRoot
structure Invlpgb where
