-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserConfig

/-! What entering and leaving the kernel keeps, sets and loses. -/

@[expose] public section
namespace X86.User

def inBreakpointGate (la : Bits 64) : Bool := la.toNat / 16 == idtBase / 16 + 3

/-- INT3 and INT 3 read gate 3. In a space that does not grant it, they arrive as a page fault. -/
def readsBreakpointGate (la : Bits 64) (acc : Access) : Bool :=
  acc.privilege == .implicit && inBreakpointGate la

def atUserCodeEntry (la : Bits 64) : Bool := isGdtBase (la.toNat - 8 * 6)

/-- IRET to 64-bit user code reads descriptor 6, and arrives in the same way. -/
def readsUserCodeEntry (la : Bits 64) (acc : Access) : Bool :=
  acc.privilege == .implicit && atUserCodeEntry la

/-- The data segments are unusable, with zero selectors, which entering the kernel keeps. -/
def nullDataSegments (u : UserRegs) : Bool :=
  [u.ds, u.es, u.fs, u.gs].all fun s => s.selector.toBits == 0#16 && !(s.readable || s.isCode)

/-- No trap, delivery or interrupt shadow is pending. -/
def NothingPending (x : HiddenRegs) : Prop :=
  x = { HiddenRegs.initial with xrstorInfo := x.xrstorInfo, monitored := x.monitored }

/-- SYSCALL left the return address in RCX. Its switch to the kernel is undone. -/
def syscallContext (saved r : Regs) : UserRegs :=
  { r.user with
    rip := r.gpr.get .rcx, flags := saved.flags, cs := saved.cs, ss := saved.ss, ssp := saved.ssp
