-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.State.Cet
public import X86.State.Debug
public import X86.State.Fred
public import X86.State.Paging
public import X86.State.X87
public import X86.State.Tiles
public import X86.State.Uintr
public import X86.State.Segment
public import X86.Base.Size
public import X86.State.Virt
public import X86.Base.Table

/-! The registers of one logical processor. -/

@[expose] public section
namespace X86

inductive Gpr
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  deriving DecidableEq, Hashable

def Gpr.ofBits (x : Bits 5) : Gpr :=
  List.getD
    [rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15,
     r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
    x.toNat rax

def Gpr.ofNumber (n : Nat) : Gpr := ofBits (Bits.ofNat 5 n)

def Gpr.number : Gpr → Nat
  | .rax => 0
  | .rcx => 1
  | .rdx => 2
  | .rbx => 3
  | .rsp => 4
  | .rbp => 5
  | .rsi => 6
  | .rdi => 7
  | .r8 => 8
  | .r9 => 9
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

/-- A vector register number. -/
abbrev VReg := Bits 5

/-- A mask register. -/
structure KReg where
  number : Bits 3
  deriving DecidableEq, Hashable

/-- An MMX register: the low 64 bits of the x87 register with the same physical number. -/
structure MReg where
  number : Bits 3

inductive Seg
  | es | cs | ss | ds | fs | gs
  deriving DecidableEq

def Seg.all : List Seg := [es, cs, ss, ds, fs, gs]

def Seg.number (s : Seg) : Nat := all.idxOf s

/-- The registers that instructions change at every privilege level. SDM 1 3.2. -/
structure UserRegs where
  gpr : Table Gpr (Bits 64)
  rip : Bits 64
  flags : Flags
  /-- The rest of RFLAGS, of which user code can change only some bits. -/
  systemFlags : SystemFlags
  /-- The six segments. 64-bit code uses just the bases of FS and GS, for thread-local storage. -/
  (es cs ss ds fs gs : Segment)
  vec : Table VReg (Bits 512)
  mask : Table KReg (Bits 64)
  x87 : X87
  mxcsr : Mxcsr
  tiles : Tiles
  /-- Rights that user code can withdraw from groups of pages. -/
  pkru : Bits 32
  /-- The top of the shadow stack. -/
  ssp : Bits 64

/-- The kernel's registers. User code changes them only by changing level, switching tasks
or taking an interrupt, except for the tracker in `cet` and the enable flag in `uintr`. -/
structure SystemRegs where
  /-- The local descriptor table and the task-state segment. -/
  ldtr : SystemSegment
  tr : Tss
  /-- The global descriptor table and the interrupt descriptor table. -/
  gdtr : TableRegister
  idtr : TableRegister
  /-- The privilege level: 0 is the kernel, 3 is user code. -/
  cpl : Bits 2
  cr0 : Cr0
  /-- Where the most recent page fault struck. -/
  cr2 : Bits 64
  cr3 : Cr3
  cr4 : Cr4
  /-- Interrupts whose priority class is this or lower wait. -/
  cr8 : Bits 4
  xcr0 : Xcr0
  /-- The kernel's own state components that XSAVES may save. -/
