








      whenShownIf .failedCmpxchgWrites (size == .b32) (writeReg r old)
    -- XCHG with a memory operand is always locked.
    dst.flagsFirst fun old => setFlags (compareFlags expected old)
    if old == expected then writeReg r new else do
    let a ← compareAdd cond size.size dst b (← readGpr size.size addend)
    let a ← modifyMem lock dst fun a => a + b
    let a ← readReg dst
    let b ← readGpr size.size compared
    let b ← readReg right
    let b ← readReg src
    let b ← readReg src
    let expected ← readGpr size .rax
    let expected ← readGprPair size.size .rdx .rax
    let new ← readGprPair size.size .rcx .rbx
    let old ← compareExchange expected (← readReg src) dst
    let old ← modifyMem lock dst fun old => if old == expected then new else old
    let old ← readReg r
    memFlagsFirst dst (fun a => setFlags (addFlags a b (a + b))) lock
    memFlagsFirst dst (fun old => setFlag .zf (old == expected)) lock
    pure old
    requireAligned dst size.bytes
    Sem (Bits size.bits) := do
    setFlag .zf (old == expected)
    setFlags (addFlags a b (a + b))
    setFlags (addFlags a b (a + b))
    setFlags (compareFlags a b)
    setFlags (compareFlags expected old)
    stuck .instruction
    void (locateMem dst size.bytes .write)
    when (old != expected) (writeGpr size .rax old)
    when (old != expected) (writeGprPair size.size .rdx .rax old)
    when (size == .b64) (requireCmpxchg16b dst)
    writeGpr size.size compared a
    writeReg dst (a + b)
    writeReg right (← (left.rmwDest .locked).modify fun _ => b)
    writeReg src a
    writeReg src a
  let flags := (← regs).flags
  modifyMem .locked dst fun a => if cond.holds (compareFlags a b flags) then a + addend else a
  requireAligned a 16
  when (!(← cpu).has .cmpxchg16b) do raise (← anyOf .invalidOpcode [.generalProtection .zero])
  whenShown .cmpccxaddAligned (requireAligned dst size.bytes)
  | .cmpccxadd cond size dst compared addend => do
  | .cmpxchg size dst src => do
  | .cmpxchg8b16b size lock dst => do
  | .mem lock a => modifyMem lock a fun old => if old == expected then new else old
  | .rao _ size dst _ => do
  | .reg r => do
  | .xadd _ (.mem lock dst) src => do
  | .xadd _ (.reg dst) src => do
  | .xchg _ left right => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Exchange, compare-and-exchange and atomic updates. -/
/-- A failed compare writes memory back, but usually leaves a register alone. -/
/-- Returns the old value. -/
/-- Without the feature, APM 3 CMPXCHG16B raises #UD and SDM 2 #GP. -/
@[expose] public section
def compareAdd (cond : Cond) (size : Size) (dst : Address) (b addend : Bits size.bits) :
def compareExchange (expected new : Bits size.bits) : RmwDest size → Sem (Bits size.bits)
def Exchange.run : Exchange → Sem Unit
def requireCmpxchg16b (a : Address) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite
variable {size : Size}
