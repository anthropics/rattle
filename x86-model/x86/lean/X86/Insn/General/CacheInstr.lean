-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Sem.Breakpoint

/-! Fences and cache control. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The translation a store would make, without its faults. -/
def touchForWrite (a : Address) : Sem Unit := void (toOption (locateMem a 1 .write))

/-- A byte load's checks and breakpoints, but execute-only code passes in CS, and may pass in
another segment register, where only a host can put it. -/
def checkLine (a : Address) : Sem Unit := do
  let r ← regs
  let s := r.segment a.seg
  let code := a.seg == .cs || (← anyBoolIf (!r.in64BitMode && s.isCode && !s.readable))
  let la ← linearAddress a.seg (← effectiveAddress a) 1 (if code then .execute else .read)
  checkLass a.seg la 1 .read
  void (translateLinear la .read)
  watchAsRead la

/-- A page fault names the start of the line, or the addressed byte under `clzeroFaultsInLine`. -/
