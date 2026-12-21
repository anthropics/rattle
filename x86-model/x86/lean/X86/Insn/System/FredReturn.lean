-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.FarTransfer

/-! ERETS and ERETU return from an event delivered with FRED. Neither serializes. SDM 3A 8.4,
2A ERETS and ERETU. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- `cs` and `ss` carry more bits above the selectors. -/
structure EventFrame where
  (rip cs rflags rsp ss : Bits 64)

namespace EventFrame

def level (f : EventFrame) : StackLevel := f.cs.slice 16 2
def awaitsEndbranch (f : EventFrame) : Bool := f.cs.bit 18
def followsSti (f : EventFrame) : Bool := f.ss.bit 16
def endsCall (f : EventFrame) : Bool := f.ss.bit 17
def endsNmi (f : EventFrame) : Bool := f.ss.bit 18

/-- Word `i` above the error code. -/
def word (i : Nat) (valid : Bits 64 → Bool) : Sem (Bits 64) := do
  let x ← stackWord .b64 (8 * i)
  gpIf (!valid x)
  pure x

def validFlags (x : Bits 64) : Bool :=
  (Flags.ofBits x).toBits ||| { SystemFlags.ofBits x with vm := false }.toBits == x

/-- Each word may be checked before the others are read. -/
def read (rip cs rflags ss : Bits 64 → Bool) : Sem EventFrame := do
  stuckUnless (← quirk .fredDocumented)
  let flags := word 3 fun x => validFlags x && rflags x
  let stack := par (word 4 fun _ => true) (word 5 fun x => x.slice 19 13 == 0#13 && ss x)
  let ((rip, cs), rflags, rsp, ss) ← par (par (word 1 rip) (word 2 cs)) (par flags stack)
  pure ⟨rip, cs, rflags, rsp, ss⟩

/-- The single-step trap of a system call or INT n comes after the return. -/
def finish (f : EventFrame) : Sem Unit := do
  setRflags f.rflags
  modifyRegs fun r => { r with nmiBlocked := r.nmiBlocked && !f.endsNmi }
  when (f.endsCall && (← regs).systemFlags.tf) singleStepTrap

end EventFrame

/-- A return to a lower level must leave this level's shadow stack empty. -/
def resumeShadow (f : EventFrame) : Sem Unit := do
