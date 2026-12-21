-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange
public import X86.Arith.Crypto.Galois

/-! Bit tests, scans, counts and fields, SETcc and CRC32. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

def setBitTestFlags (bit : Bool) : Sem Unit := do
  setFlag .cf bit
  undefine .bitTest [Bits.ofBool 1 bit] [.pf, .af, .sf, .of]
  whenShown .bitTestFreesZero do setFlag .zf (← anyBool)

/-- A register holds a signed offset into a bit string; a constant stays inside one word. -/
def bitOffset : RegImm size → Sem (Bits 64)
  | .imm v => pure (Bits.ofNat 64 (v.toNat % size.bits))
  | .reg r => do return Bits.sext 64 (← readReg r)

/-- The word of memory that holds bit `k`. It may be just one byte. -/
def bitAddress (size : Size) (k : Bits 64) (a : Address) : Sem (Size × Address) := do
  let accessed := if ← shows .bitTestByteAccess then Size.b8 else size
  let bytes := Bits.sshiftRight k 3 &&& -Bits.ofNat 64 accessed.bytes
  pure (accessed, { a with disp := a.disp + bytes })

def readBit (k : Bits 64) : RegMem size → Sem Bool
  | .reg r => do return (← readReg r).bit (k.toNat % size.bits)
  | .mem a => do
    let (width, word) ← bitAddress size k a
    pure ((← readMem width word).bit (k.toNat % width.bits))

def BtOp.inWord (op : BtOp) (k : Bits 64) (size : Size) (word : RmwDest size) : Sem Bool := do
  let i := k.toNat % size.bits
  word.flagsFirst fun a => setBitTestFlags (a.bit i)
  pure ((← word.modify fun a => op.apply a i).bit i)

def BtOp.run (op : BtOp) (k : Bits 64) : RmwDest size → Sem Bool
  | .reg r => op.inWord k size (.reg r)
  | .mem lock a => do
    let (width, word) ← bitAddress size k a
    op.inWord k width (.mem lock word)

/-- A zero source usually leaves `dst` alone. -/
def writeIndex (start : Half) (size : Size) (dst : Gpr) (x : Bits size.bits) : Sem Unit := do
  let old ← readGpr size dst
  if x.toNat == 0 then do
    whenShownIf .zeroScanClearsUpperHalf (size == .b32) (writeGpr size dst old)
  else writeGpr size dst (Bits.ofNat size.bits (start.firstSet x))

/-- Intel usually clears the flags other than ZF, but chips and SDM 2A BSF differ on PF. -/
def setScanFlags (u : ChipResult) (x : Bits n) : Sem Unit := do
  let empty := x.toNat == 0
  setFlag .zf empty
  if ← quirk .scanFreesFlags then undefine u [x] [.cf, .pf, .af, .sf, .of]
  else unlessShown .scanKeepsFlags do
