-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Gate
public import X86.Delivery.Tss

/-! Delivery in long mode. SDM 3A 7.14, APM 2 8.9. -/

@[expose] public section
namespace X86
open Sem

namespace Delivery

def gateHalf (e : Interrupt) (k : Nat) : Sem Descriptor := do
  let outside := Exception.generalProtection (e.faultCode (.gate e.vector))
  return ⟨← (← regs).idtr.table.read 64 (16 * e.vector.toNat + 8 * k) outside⟩

/-- The first half may be checked before the second is read. -/
def readGate (e : Interrupt) : Sem (Descriptor × Descriptor) :=
  inTurn .systemChecksReorder
    (do admitGate e (e.faultCode (.gate e.vector)) (← gateHalf e 0)) (gateHalf e 1)

def handlerStack (e : Interrupt) (gate : Gate) (cpl : Bits 2) : Sem (Bits 64) := do
  let r ← regs
  if gate.stack != 0#3 then longModeStack (Tss.dedicatedSlot gate.stack) e.setsExt
  else if cpl == r.cpl then pure (r.gpr.get .rsp)
  else longModeStack (Tss.levelSlot cpl) e.setsExt

/-- The table has eight 8-byte entries, indexed by the number of the dedicated stack. -/
def handlerShadow (gate : Gate) : Sem (Option (Bits 64)) := do
  let r ← regs
  let entry : SystemTable := ⟨r.cet.isstAddr + Bits.zext 64 (gate.stack ++ 0#3), 7#32⟩
  if gate.stack != 0#3 then do pure (some (← entry.read 64 0 (.generalProtection .zero)))
  else pure none
