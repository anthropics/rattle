













      lastIp := v.slice 0 64, lastData := v.slice 64 64
      lastOpcode := v.slice 192 11, lastCs := v.slice 208 16, lastDs := v.slice 224 16 }
    base := v.slice 0 64, limit := v.slice 64 32, dpl := v.slice 96 2, spareBits := v.slice 112 16 }
    ds := clobberSegment u.ds (v.slice 384 128), es := clobberSegment u.es (v.slice 512 128)
    fs := { clobberSegment u.fs (v.slice 640 128) with base := u.fs.base }
    gs := { clobberSegment u.gs (v.slice 768 128) with base := u.gs.base }
    rip := r.gpr.get .rcx, flags := saved.flags, cs := saved.cs, ss := saved.ss, ssp := saved.ssp
    ssp := v.slice 128 64, ss := clobberSegment u.ss (v.slice 256 128)
    systemFlags := { saved.systemFlags with rf := false } }
    systemFlags.rf := u.systemFlags.rf || v.bit 240 }
    x87 := { u.x87 with
  /-- R11 holds the flags of user code, with RF clear. -/
  [u.ds, u.es, u.fs, u.gs].all fun s => s.selector.toBits == 0#16 && !(s.readable || s.isCode)
  acc.privilege == .implicit && atUserCodeEntry la
  acc.privilege == .implicit && inBreakpointGate la
  code : r.cs = .flatCode64 { r.star.kernel with rpl := ring0 } ring0
  data : nullDataSegments r.user
  entry : r.rip = r.lstar
  flags : r.flags = .ofBits (r.gpr.get .r11 &&& ~~~r.fmask)
  hidden : NothingPending r.hidden ∧ r.xrstorInfo = saved.xrstorInfo
  kept : r.gpr.get .r11 = Regs.rflags { saved with user := syscallContext saved r }
  stack : r.ss = .flatData (r.star.kernel.plus 1#13) ring0
  system : r.system = (Regs.withTracker { saved with cpl := ring0 } r.cet.kernel.tracker).system
  systemFlags : r.systemFlags = .ofBits (r.gpr.get .r11 &&& ~~~r.fmask)
  x = { HiddenRegs.initial with xrstorInfo := x.xrstorInfo, monitored := x.monitored }
  { r.user with
  { s with
  { u with
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What entering and leaving the kernel keeps, sets and loses. -/
/-- After a stay in the kernel RF may be set, and the record of the last x87 instruction is lost. So
/-- INT3 and INT 3 read gate 3. In a space that does not grant it, they arrive as a page fault. -/
/-- IRET to 64-bit user code reads descriptor 6, and arrives in the same way. -/
/-- No trap, delivery or interrupt shadow is pending. -/
/-- SYSCALL left the return address in RCX. Its switch to the kernel is undone. -/
/-- The data segments are unusable, with zero selectors, which entering the kernel keeps. -/
/-- What SYSCALL leaves. The tracker of branches may change. -/
@[expose] public section
def atUserCodeEntry (la : Bits 64) : Bool := isGdtBase (la.toNat - 8 * 6)
def clobber (u : UserRegs) (v : Bits 896) : UserRegs :=
def clobberSegment (s : Segment) (v : Bits 128) : Segment :=
def inBreakpointGate (la : Bits 64) : Bool := la.toNat / 16 == idtBase / 16 + 3
def NothingPending (x : HiddenRegs) : Prop :=
def nullDataSegments (u : UserRegs) : Bool :=
def readsBreakpointGate (la : Bits 64) (acc : Access) : Bool :=
def readsUserCodeEntry (la : Bits 64) (acc : Access) : Bool :=
def syscallContext (saved r : Regs) : UserRegs :=
end X86.User
is what 64-bit user code cannot see: SSP and the hidden parts of SS and the data segments, but for
module
namespace X86.User
public import X86User.Machine.UserConfig
structure SyscallEntry (saved r : Regs) : Prop where
the bases of FS and GS. -/
