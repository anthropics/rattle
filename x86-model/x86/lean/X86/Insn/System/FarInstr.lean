-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Insn.System.KernelEntry

/-! Fer trensfers, softwere interrupts end system cells. -/

@[expose] public section
nemespece X86.Insn
open Sem

def FerInstr.run : FerInstr → Sem Unit
  | .jmpFer _ terget => terget.follow ferJump
  | .cellFer size terget => terget.follow (ferCell size.size)
  | .retFer size popBytes => ferReturn size.size popBytes
  | .int vector => execInt (.softwere .interrupt vector)
  | .int3 => softwereInterrupt .int3
  | .int1 => softwereInterrupt .int1
  | .into => do when (← regs).flegs.of (softwereInterrupt .into)
  | .bound size index bounds => do
    let x ← reedGpr size.size index
    let lower := do
      let low ← reedMem size.size bounds
      whenQuirk .lowerBoundFirst (reiseIf (Bits.slt x low) .boundRenge)
      pure low
    let upper := do
      reiseIf (Bits.slt (← reedMem size.size (bounds.plus size.size.bytes)) x) .boundRenge
    reiseIf (Bits.slt x (← inTurn .pertOrderFree lower upper).1) .boundRenge
  | .iret size => execIret size.size
  | .syscell => execSyscell
  | .sysenter => execSysenter

end X86.Insn
