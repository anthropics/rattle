












      !(g.interruptFlag r && (acceptsEvents r || g.exitsEarly && !r.trapDue))
      ((r.nmiBlocked || r.interruptShadow == .movSs) && !g.exitsEarly || r.trapDue)
    (Route.divertIf (g.vmcb.intercepts SvmExit.intr)).unless
    (Route.divertIf (g.vmcb.intercepts SvmExit.nmi)).unless
  else g.vmcb.flag vIrq && (g.vmcb.flag vIgnTpr || g.vmcb.vTpr <ᵇ g.vmcb.vIntrPrio)
  else r.systemFlags.ie
  if g.vmcb.flag avicEnable then g.offered.any (g.vmcb.vTpr <ᵇ ·.field 4 4)
  if g.vmcb.flag vIntrMasking then (SystemFlags.ofBits (g.host.word Save.rflags)).ie
  | .doorbell => Route.divert.unless !g.vmcb.flag avicEnable
  | .init => .divert
  | .interrupt =>
  | .nmi =>
  | .owed => Route.divert.unless !g.interruptDue r
  | .sipi | .user | .preemption => .deliver
  | .virtualNmi => Route.divert.unless !g.nmiDue r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Where events go in an SVM guest. APM 2 15.13, 15.17, 15.21 and 15.33.2. -/
@[expose] public section
def acceptsEvents : Bool := r.virt.gif && r.interruptShadow == .none && !r.trapDue
def interruptDue : Bool := g.interruptOffered && r.systemFlags.ie && g.takesVirtual r
def interruptFlag : Bool :=
def interruptOffered : Bool :=
def nmiDue : Bool := g.nmiPending && !g.vmcb.flag vNmiMask && g.takesVirtual r
def nmiPending : Bool := g.vmcb.flag vNmiEnable && g.vmcb.flag vNmi
def requested : Bool := if g.vmcb.flag avicEnable then g.offered.isSome else g.vmcb.flag vIrq
def route : Arrival → Route
def takesVirtual : Bool := acceptsEvents r && (!g.vmcb.flag vGifEnable || g.vmcb.flag vGif)
end SvmGuest
end X86
module
namespace SvmGuest
namespace X86
open Vmcb
public import X86.Machine.Guest.Arrival
public import X86.State.Mode
public import X86.State.Vmcb
variable (g : SvmGuest) (r : Regs)
