-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Vmcb
public import X86.Machine.Guest.Arrival
public import X86.State.Mode

/-! Where events go in an SVM guest. APM 2 15.13, 15.17, 15.21 and 15.33.2. -/

@[expose] public section
namespace X86
namespace SvmGuest
open Vmcb
variable (g : SvmGuest) (r : Regs)

def interruptFlag : Bool :=
  if g.vmcb.flag vIntrMasking then (SystemFlags.ofBits (g.host.word Save.rflags)).ie
  else r.systemFlags.ie

def acceptsEvents : Bool := r.virt.gif && r.interruptShadow == .none && !r.trapDue

def takesVirtual : Bool := acceptsEvents r && (!g.vmcb.flag vGifEnable || g.vmcb.flag vGif)

def nmiPending : Bool := g.vmcb.flag vNmiEnable && g.vmcb.flag vNmi

