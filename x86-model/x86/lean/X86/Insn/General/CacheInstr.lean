







      discardPrefetch
      fence .drain
    checkLine a
    if ← shows .mfenceOrdersDataOnly then fence (.buffered .mfence) else do
    unlessShown .clflushOrdersNothing (fence (.buffered .sfence))
    whenShownIf .prefetchwMarks (← quirk .prefetchSetsDirty) (touchForWrite a)
  checkLass a.seg la 1 .read
  if (← regs).in64BitMode then maybe whole else whole
  let code := a.seg == .cs || (← anyBoolIf (!r.in64BitMode && s.isCode && !s.readable))
  let inLine := la &&& 63#64
  let la ← linearAddress a.seg (← effectiveAddress a) 1 (if code then .execute else .read)
  let la ← linearAddress seg offset 1 .write
  let r ← regs
  let s := r.segment a.seg
  let whole := void (linearAddress seg ((← regs).addressWidth.wrap (offset - inLine)) 64 .write)
  storeAs .nonTemporal .nonTemporal (← locatePages (la - inLine) 64 .write) 0#512
  void (translateLinear la .read)
  watchAsRead la
  whenShownIf .clzeroFaultsInLine (inLine != 0#64) (void (locate seg offset 1 .write))
  | .clflush a => do
  | .clflushopt a | .clwb a => checkLine a
  | .clzero seg addressSize => do execClzero seg (Bits.zext 64 (← readGpr addressSize.size .rax))
  | .lfence => fence .lfence
  | .mcommit => ud
  | .mfence => do
  | .pause => pure ()
  | .prefetch .w a => do
  | .prefetch _ _ | .cldemote _ => pure ()
  | .serialize => Sem.serialize
  | .sfence => fence (.buffered .sfence)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Fences and cache control. -/
/-- A byte load's checks and breakpoints, but execute-only code passes in CS, and may pass in
/-- A page fault names the start of the line, or the addressed byte under `clzeroFaultsInLine`. -/
/-- An MFENCE that serializes, as AMD's does, need not wait for a write through CR8. -/
/-- The translation a store would make, without its faults. -/
@[expose] public section
another segment register, where only a host can put it. -/
def CacheInstr.run : CacheInstr → Sem Unit
def checkLine (a : Address) : Sem Unit := do
def execClzero (seg : Seg) (offset : Bits 64) : Sem Unit := do
def touchForWrite (a : Address) : Sem Unit := void (toOption (locateMem a 1 .write))
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.ReadWrite
public import X86.Sem.Breakpoint
public import X86.Syntax.General
