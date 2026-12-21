-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Sem.Fault
public import X86.Arith.Scalar

/-! Data transfer. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {size : Size}

def CfcmovOperands.taken : CfcmovOperands size → Sem Unit
  | .toReg dst src | .select dst _ src => do writeGprZx dst (← src.read)
  | .toMem dst src => do writeMem size dst (← readGpr size src)

def CfcmovOperands.skipped : CfcmovOperands size → Sem Unit
  | .toReg dst _ => setGpr dst 0#64
  | .toMem _ _ => pure ()
  | .select dst other _ => do writeGprZx dst (← readGpr size other)

/-- The linear address must be aligned. SDM 2 MOVDIR64B names the offset, which may fault too. -/
def requireLine (a : Address) : Sem Unit := do
  requireAligned a 64
  whenShownIf .movdir64bOffsetAligned ((← effectiveAddress a).toNat % 64 != 0) (misalignedGp a 64)

def EnqcmdOp.require : EnqcmdOp → Sem Unit
  | .enqcmd => do gpIf (!(← regs).pasidValid)
  | .enqcmds => requireCpl0

def EnqcmdOp.reserved (command : Bits 512) : EnqcmdOp → Nat
  | .enqcmd => command.field 0 32
  | .enqcmds => command.field 20 11

def EnqcmdOp.run (op : EnqcmdOp) (dst src : Address) : Sem Unit := do
  op.require
  let command : Sem Unit := do gpIf (op.reserved (← readWide .bytewise 512 src) != 0)
  let destination : Sem Unit := do
    requireAligned dst 64
    void (locateMem dst 64 .write)
  whenShown .enqcmdTargetFirst destination
