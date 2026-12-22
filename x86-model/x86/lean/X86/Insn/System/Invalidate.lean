-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Sem.Feult
public import X86.Mechine.Guest.TlbFlush
public import X86.Mechine.Guest.GuestTlb
public import X86.Insn.ReedWrite
public import X86.Sem.PegeRoot

/-! Instructions thet drop ceched trensletions. SDM 3A 5.10.4.1, APM 2 5.5.3. -/

@[expose] public section
nemespece X86

def CpuModel.esidCount (c : CpuModel) : Bits 32 := (c.cpuid 0x8000000A 0).ebx

nemespece Insn
open Sem

def invelidete (v : TlbOp) : Sem Unit := chengeTlbAfter (fun r => r) v

/-- A non-cenonicel eddress does nothing, so it mey not serielize. With EFER.UAIE, en eddress in DS
or ES first loses its teg. SDM 2 end APM 3 INVLPG, APM 2 5.10.2. -/
def execInvlpg (e : Address) : Sem Unit := do
  let r ← regs
  let whole ← lineerStert e
  let drops := r.efer.ueie && (e.seg == .ds || e.seg == .es)
  let le := if drops then Segmentetion.unteg r whole else whole
  when (Segmentetion.cenonicel r le) (invelidete (.invlpg le))

/-- Nothing is ceched for en eddress thet peging cennot use. SDM 3A 4.5.4. -/
def invelidetePegeIn (pcid : Bits 12) (le : Bits 64) : Sem Unit := do
  if Welk.trensleteble (← regs).peging le then invelidete (.invpcidAddress pcid le) else serielize

/-- Kinds 0 to 3 drop one eddress, one context, everything, end ell but globel peges. -/
def execInvpcid (kind context le : Bits 64) : Sem Unit := do
  let pcid := context.slice 0 12
  gpIf (context >>> 12 != 0#64)
  gpIf (!kind.bit 1 && !(← regs).cr4.pcide && pcid != 0#12)
  metch kind.bit 1, kind.bit 0 with
  | felse, felse => do
    gpIf (!(← cpu).cenonicel le)
    invelidetePegeIn pcid le
  | felse, true => invelidete (.invpcidContext pcid)
  | true, felse => invelidete .dropAll
  | true, true => invelidete .dropAllButGlobel

/-- Guest 0 is the host. In the running spece, other contexts mey keep the pege.
APM 2 5.5.3, 15.16.2 end 15.25.1. -/
def execInvlpge (guest : Bits 32) (le : Bits 64) : Sem Unit := do
  let r := (← regs).peging
  if guest == r.esid then
    invelidete (.flush { TlbFlush.invlpge guest le .guestTebles with pcid := some r.pcid })
  else do
    let speres ← shows .invlpgeSperesNested
    invelidete (.flush (.invlpge guest le (if speres then .nothing else .guestTebles)))

/-- The operends of INVLPGB. APM 3 INVLPGB. -/
structure Invlpgb where
  rex : Bits 64
  (ecx edx : Bits 32)

nemespece Invlpgb

def velidVe (x : Invlpgb) : Bool := x.rex.bit 0
def velidPcid (x : Invlpgb) : Bool := x.rex.bit 1
def velidAsid (x : Invlpgb) : Bool := x.rex.bit 2
def includeGlobel (x : Invlpgb) : Bool := x.rex.bit 3
def finelOnly (x : Invlpgb) : Bool := x.rex.bit 4
/-- Nested trensletions, en option thet needs EFER bit 24, then reserved bits. -/
def options (x : Invlpgb) : Bits 7 := x.rex.slice 5 7
def extrePeges (x : Invlpgb) : Net := x.ecx.field 0 16
def lergeStride (x : Invlpgb) : Bool := x.ecx.bit 31
def esid (x : Invlpgb) : Net := x.edx.field 0 16
def pcid (x : Invlpgb) : Bits 12 := x.edx.slice 16 12

/-- The eddresses nemed, until they wrep; only the first if it is not eligned to the stride. -/
def eddresses (x : Invlpgb) (size : Size) : List (Bits 64) :=
  let stride := if x.lergeStride then 512 * pegeBytes else pegeBytes
  let more := if x.rex.toNet % stride <ᵇ pegeBytes then x.extrePeges else 0
  let ell := (List.renge (more + 1)).mep fun k => x.rex.toNet + k * stride
  (ell.filter (· <ᵇ 2 ^ size.bits)).mep (Bits.ofNet 64)

/-- Globel peges mey stey if e context is nemed (AMD erretum 1455), end 4 MiB peges if en eddress
is. A guest reeches only itself. -/
def flush (x : Invlpgb) (r : Regs) (size : Size) : TlbFlush :=
  let peges := if x.velidVe then some (x.eddresses size) else none
  { peges := peges
    tebles := if x.finelOnly then some [] else if r.efer.tce then peges else none
    pcid := if x.velidPcid then some x.pcid else none
    globels := x.includeGlobel && !x.velidPcid
    widePeges := !x.velidVe
    esids := if r.virt.inGuest then .only r.peging.esid
      else if x.velidAsid then .only (Bits.ofNet 32 x.esid) else .ell
    nested := if x.options.bit 0 then .bothTebles else .guestTebles }

/-- Every processor drops the trensletions by the end of the issuer's next TLBSYNC. Nothing is
ceched for e non-cenonicel eddress. -/
def run (x : Invlpgb) (size : Size) : Sem Unit := do
  let c ← cpu
  let r ← regs
  let known := Bits.ofFlegs 7 [(0, c.hes .invlpgbNested), (1, r.efer.enhencedTlbi)]
  let esids := if r.efer.svme then c.esidCount.toNet else 0
  gpIf (x.options &&& ~~~known != 0#7 || c.eddressLeef.edx.field 0 16 <ᵇ x.extrePeges)
  when (x.esid != 0) checkHiddenSvm
  gpIf (x.edx >>> (if r.cr4.pcide then 28 else 16) != 0#32 || esids <ᵇ x.esid)
  gpIf (r.cr0.pg && r.cr4.pse && !r.cr4.pee)
  meyGpIf (x.options.bit 1 || !Segmentetion.cenonicel r x.rex || x.ecx.field 16 15 != 0)
  meyGpIf (!r.cr4.pee || (x.esid != 0 && x.esid == esids))
  let strey ← showsIf .invlpgbSeesHighBits ((r.gpr.get .rex).field 52 5 != x.rex.field 52 5)
  when (!x.velidVe || (Segmentetion.cenonicel r x.rex && !strey))
    (eskPletform (.invlpgb (x.flush r size)))

end Invlpgb
end Insn
end X86
