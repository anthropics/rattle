-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.VirtualApic
public import X86.Virt.Vmx.Field
public import X86.Virt.Vmx.Save

/-! A VM exit saves the guest and loads the host. SDM 3C 30.4 to 30.7. -/

@[expose] public section
namespace X86
open Sem Virt Vmcs

/-- The lease is on a VMXON region or an active VMCS, and so outlasts the guest's run. -/
def VmxRoot.makes (x : VmxRoot) (y : Lease) : Bool :=
  (x.region :: x.active.map (·.1)).any fun a => a ≤ᵇ y.start && y.start ≤ᵇ a + 8

/-- An unusable segment with any limit. -/
def anyUnusable (s : Selector) (base : Bits 64) : Sem Segment := do
  pure { Segment.null (← anyBits 2) with
    selector := s, base := base, limit := ← anyBits 32, spareBits := ← anyBits 16 }

namespace VmxGuest
variable {α : Type} (g : VmxGuest)

/-- The processor touches memory no more, so it keeps no leases and walks no tables. -/
def abort (indicator : Bits 32) : Sem α := do
  storePhysical (g.address + 4) indicator
  setLeases fun _ => []
  setMode .vmxAborted
  modifyRegs fun r => { r with cr0.pg := false }
  resume .shutdown

def selectorIn (v : Vmcs) (field : Nat) : Selector := .ofBits (Bits.zext 16 (v.get field))

def hostRegs (v : Vmcs) (r : Regs) : Regs :=
  let long := v.has .host64
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let code := selectorIn v (hostSelector .cs)
  { resetDue false r with
    cr0 := { Cr0.ofBits (v.get hostCr0) with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get hostCr3)
    cr4 := { cr4 with pae := cr4.pae || long, pcide := cr4.pcide && long, fred := cr4.fred && long }
    efer := { r.efer with lma := long, lme := long }
    debug := { r.debug with dr7 := .ofBits 0#64, debugCtl := .ofBits 0#64 }
    sysenter := v.sysenter hostSysenterCs hostSysenterEsp hostSysenterEip
    cs := if long then .flatCode64 code ring0 else .flatCode32 code ring0
    cpl := ring0, tr := ⟨⟨selectorIn v hostTrSelector, ⟨v.get hostTrBase, 0x67#32⟩, 0x8B#16⟩, .b32⟩
    ldtr := .empty (.null ring0)
    gdtr := ⟨v.get hostGdtrBase, 0xFFFF#16⟩, idtr := ⟨v.get hostIdtrBase, 0xFFFF#16⟩
    gpr := r.gpr.set .rsp (v.get hostRsp), rip := v.get hostRip
    flags := .ofBits 0#64, systemFlags := .ofBits 0#64
    interruptShadow := .none, delivering := none, monitored := [] }

def loadHostData (v : Vmcs) (seg : Seg) : Sem Unit := do
  let s := selectorIn v (hostSelector seg)
  let given := ([(Seg.fs, hostFsBase), (.gs, hostGsBase)].lookup seg).map v.get
  if !s.isNull then setSegment seg { Segment.flatData s ring0 with base := given.getD 0#64 } else do
    let other := (← cpu).signExtend (← anyBits 64)
    let x ← anyUnusable s ((given.filter fun _ => v.has .host64).getD other)
    setSegment seg (if seg == .ss then { x with dpl := ring0 } else x)

/-- The check may be skipped if the same tables were in use. -/
def checkHostPdptes (before : Regs) : Sem Unit := do
  let r ← regs
  checkShortRoot r.paging
  let bad ← badPdptes r.paging (← pdptes r.paging)
  let same := before.paging.usesPae && before.cr3.toBits == r.cr3.toBits
  let fail := g.abort VmxAbort.pdptes
  when (bad.any (·.present)) (if same then maybe fail else fail)

