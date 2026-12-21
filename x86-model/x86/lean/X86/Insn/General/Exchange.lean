-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Exchange, compare-and-exchange and atomic updates. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {size : Size}

/-- A failed compare writes memory back, but usually leaves a register alone. -/
def compareExchange (expected new : Bits size.bits) : RmwDest size → Sem (Bits size.bits)
  | .mem lock a => modifyMem lock a fun old => if old == expected then new else old
  | .reg r => do
    let old ← readReg r
    if old == expected then writeReg r new else do
      whenShownIf .failedCmpxchgWrites (size == .b32) (writeReg r old)
    pure old

/-- Without the feature, APM 3 CMPXCHG16B raises #UD and SDM 2 #GP. -/
def requireCmpxchg16b (a : Address) : Sem Unit := do
  when (!(← cpu).has .cmpxchg16b) do raise (← anyOf .invalidOpcode [.generalProtection .zero])
  requireAligned a 16

/-- Returns the old value. -/
def compareAdd (cond : Cond) (size : Size) (dst : Address) (b addend : Bits size.bits) :
    Sem (Bits size.bits) := do
  let flags := (← regs).flags
  whenShown .cmpccxaddAligned (requireAligned dst size.bytes)
  modifyMem .locked dst fun a => if cond.holds (compareFlags a b flags) then a + addend else a

def Exchange.run : Exchange → Sem Unit
  | .xchg _ left right => do
    let b ← readReg right
