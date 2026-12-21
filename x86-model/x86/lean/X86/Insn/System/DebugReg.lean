-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Msr.Masks
public import X86.Sem.Access

/-! MOV to and from debug registers. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive DebugReg
  | address (i : Bits 2)
  | dr6 | dr7

namespace DebugReg

/-- Numbers 4 and 5 are old names for 6 and 7. -/
def isAlias (n : Bits 3) : Bool := n.slice 1 2 == 2#2

def checkGuard : Sem Unit := do
  raiseIf (← regs).debug.dr7.gd (.debug .registerAccess)

def named (n : Bits 3) : Sem DebugReg := do
  checkGuard
  pure (if !n.bit 2 then address (n.slice 0 2) else if n.bit 0 then dr7 else dr6)

def read (d : Debug) : DebugReg → Bits 64
  | address i => d.address.get i
  | dr6 => d.dr6.toBits
  | dr7 => d.dr7.toBits

def assign (c : CpuModel) (v : Bits 64) (d : Debug) : DebugReg → Debug
