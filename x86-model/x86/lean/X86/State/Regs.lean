































           tiles := m.tiles, pkru := m.pkru, pasid := m.pasid, cet := m.cet, uintr := m.uintr }
     r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
    [rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15,
    delivering := none, xrstorInfo := none, monitored := [] }
    x.toNat rax
  (es cs ss ds fs gs : Segment)
  (xcompBv components : Bits 64)
  (xfd xfdErr : Bits 64)
  /-- A debug trap is owed for a breakpoint. -/
  /-- A debug trap is owed for a bus lock. -/
  /-- A number the kernel gives this processor, which user code can read. -/
  /-- As `pkru`, for the kernel's pages. -/
  /-- Interrupts whose priority class is this or lower wait. -/
  /-- NMIs wait until the handler of the last one returns. -/
  /-- Rights that user code can withdraw from groups of pages. -/
  /-- State components whose use faults, and those behind the last such fault. SDM 1 13.14. -/
  /-- The address of the bitmap that grants MSRs to user code; bit 0 enables it. -/
  /-- The base that SWAPGS exchanges with that of GS. -/
  /-- The class of the interrupt being delivered, until its delivery ends. -/
  /-- The entry points of SYSCALL from 64-bit and from 32-bit code. -/
  /-- The flags that SYSCALL clears. -/
  /-- The global descriptor table and the interrupt descriptor table. -/
  /-- The kernel's own state components that XSAVES may save. -/
  /-- The layout word of the area, and the components that a save to it may skip. The upper half of
  /-- The line of memory that MONITOR watches, or nothing. -/
  /-- The local descriptor table and the task-state segment. -/
  /-- The name of the running process in commands to devices; bit 31 says that it is valid. -/
  /-- The privilege level: 0 is the kernel, 3 is user code. -/
  /-- The rest of RFLAGS, of which user code can change only some bits. -/
  /-- The selectors that SYSCALL and SYSRET load. -/
  /-- The six segments. 64-bit code uses just the bases of FS and GS, for thread-local storage. -/
  /-- The table of memory types that page entries index. -/
  /-- The top of the shadow stack. -/
  /-- What the time-stamp counter adds to the processor's clock. -/
  /-- Where the most recent page fault struck. -/
  /-- Who ran it. -/
  `components` lists them for code outside 64-bit mode, which saves fewer registers. -/
  address : Bits 64
  breakpointDue : PendingBreakpoint
  busLockDue : Bool
  cet : Cet
  cet : Cet
  cpl : Bits 2
  cpl : Bits 2
  cr0 : Cr0
  cr2 : Bits 64
  cr3 : Cr3
  cr4 : Cr4
  cr8 : Bits 4
  cstar : Bits 64
  debug : Debug
  delivering : Option ExceptionClass
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq, Hashable
  deriving DecidableEq, Hashable
  efer : Efer
  flags : Flags
  fmask : Bits 64
  fred : Fred
  gdtr : TableRegister
  gpr : Table Gpr (Bits 64)
  gpr : Table Gpr (Bits 64)
  idtr : TableRegister
  if time <ᵇ 2 ^ 64 then (r.timeStamp time).toNat else time
  inGuest : Bool
  interruptShadow : InterruptShadow
  kernelGsBase : Bits 64
  ldtr : SystemSegment
  List.getD
  lstar : Bits 64
  mask : Table KReg (Bits 64)
  mask : Table KReg (Bits 64)
  monitored : Loc
  mxcsr : Mxcsr
  mxcsr : Mxcsr
  nmiBlocked : Bool
  number : Bits 3
  number : Bits 3
  pasid : Bits 64
  pasid : Bits 64
  pat : Bits 64
  pkrs : Bits 32
  pkru : Bits 32
  pkru : Bits 32
  result : XsaveState
  rip : Bits 64
  ssp : Bits 64
  star : Star
  sysenter : Sysenter
  systemFlags : SystemFlags
  tiles : Tiles
  tiles : Tiles
  tr : Tss
  tscAdjust : Bits 64
  tscAux : Bits 32
  uintr : Uintr
  uintr : Uintr
  userMsrCtl : Bits 64
  vec : Table VReg (Bits 512)
  vec : Table VReg (Bits 512)
  virt : Virt
  x87 : X87
  x87 : X87
  xcr0 : Xcr0
  xrstorInfo : Option XrstorInfo
  xss : Bits 64
  { interruptShadow := .none, nmiBlocked := false, breakpointDue := .no, busLockDue := false
  { r with gpr := m.gpr, vec := m.vec, mask := m.mask, x87 := m.x87, mxcsr := m.mxcsr
  | .cs => r.cs
  | .cs, x => { r with cs := x }
  | .ds => r.ds
  | .ds, x => { r with ds := x }
  | .es => r.es
  | .es, x => { r with es := x }
  | .fs => r.fs
  | .fs, x => { r with fs := x }
  | .gs => r.gs
  | .gs, x => { r with gs := x }
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15
  | .r16 => 16
  | .r17 => 17
  | .r18 => 18
  | .r19 => 19
  | .r20 => 20
  | .r21 => 21
  | .r22 => 22
  | .r23 => 23
  | .r24 => 24
  | .r25 => 25
  | .r26 => 26
  | .r27 => 27
  | .r28 => 28
  | .r29 => 29
  | .r30 => 30
  | .r31 => 31
  | .r8 => 8
  | .r9 => 9
  | .rax => 0
  | .rbp => 5
  | .rbx => 3
  | .rcx => 1
  | .rdi => 7
  | .rdx => 2
  | .rsi => 6
  | .rsp => 4
  | .ss => r.ss
  | .ss, x => { r with ss := x }
  | benign | contributory | pageFault | doubleFault
  | es | cs | ss | ds | fs | gs
  | none | sti | movSs
  | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  ⟨r.gpr, r.vec, r.mask, r.x87, r.mxcsr, r.tiles, r.pkru, r.pasid, r.cet, r.uintr⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The registers of one logical processor. -/
/-- A copy of the registers that XSAVE manages. Of `gpr`, only R16 to R31 count. SDM 1 13.5,
/-- A mask register. -/
/-- A vector register number. -/
/-- An MMX register: the low 64 bits of the x87 register with the same physical number. -/
/-- The classes of interrupt that decide what a fault during a delivery turns into. -/
/-- The instruction that holds back interrupts until the next one completes. SDM 2 STI and MOV. -/
/-- The kernel's registers. User code changes them only by changing level, switching tasks
/-- The registers that instructions change at every privilege level. SDM 1 3.2. -/
/-- The state an instruction computes on. A fault restores it. -/
/-- The time-stamp counter when the clock shows `time`. SDM 3B 20.17.3. -/
/-- What a deadline is compared with: the counter, which may wrap, until the clock outgrows 64
/-- What the processor remembers of the last XRSTOR or XRSTORS. SDM 1 13.6. -/
/-- What the processor remembers outside the registers that instructions name. -/
@[expose] public section
abbrev VReg := Bits 5
APX 3.1.4.3.3. -/
bits. From then on every deadline is past, so none is missed forever. -/
def Gpr.number : Gpr → Nat
def Gpr.ofBits (x : Bits 5) : Gpr :=
def Gpr.ofNumber (n : Nat) : Gpr := ofBits (Bits.ofNat 5 n)
def HiddenRegs.initial : HiddenRegs :=
def Regs.pasidValid (r : Regs) : Bool := r.pasid.bit 31
def Regs.rflags (r : Regs) : Bits 64 := r.flags.toBits ||| r.systemFlags.toBits
def Regs.segment (r : Regs) : Seg → Segment
def Regs.setSegment (r : Regs) : Seg → Segment → Regs
def Regs.timerTime (r : Regs) (time : Nat) : Nat :=
def Regs.timeStamp (r : Regs) (time : Nat) : Bits 64 := Bits.ofNat 64 time + r.tscAdjust
def Regs.userMsrsEnabled (r : Regs) : Bool := r.userMsrCtl.bit 0
def Regs.withXsaveState (r : Regs) (m : XsaveState) : Regs :=
def Regs.xsaveState (r : Regs) : XsaveState :=
def Seg.all : List Seg := [es, cs, ss, ds, fs, gs]
def Seg.number (s : Seg) : Nat := all.idxOf s
end X86
inductive ExceptionClass
inductive Gpr
inductive InterruptShadow
inductive Seg
module
namespace X86
or taking an interrupt, except for the tracker in `cet` and the enable flag in `uintr`. -/
public import X86.Base.Address
public import X86.Base.Size
public import X86.Base.Table
public import X86.State.Cet
public import X86.State.Debug
public import X86.State.Fred
public import X86.State.Paging
public import X86.State.Segment
public import X86.State.Tiles
public import X86.State.Uintr
public import X86.State.Virt
public import X86.State.X87
structure HiddenRegs where
structure KReg where
structure MReg where
structure Regs extends user : UserRegs, system : SystemRegs, hidden : HiddenRegs
structure SystemRegs where
structure UserRegs where
structure XrstorInfo where
structure XsaveState where
