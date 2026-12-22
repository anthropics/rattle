

















      [.pf, .af, .sf, .of] (start.pick .tzcnt .lzcnt) [x])
    (.pf :: .af :: more) u [x]
    (x : Bits size.bits) (carry : Bool) : Sem Unit := do
    effect.write (.exact (Flags.only .zf (x.toNat == 0)))
    effect.write (.leaving (fun f => { f with cf := x.toNat == 0, zf := start.zeros x == 0 })
    effect.write (bitFieldFlags .bextr x false [.sf])
    let (width, word) ← bitAddress size k a
    let (width, word) ← bitAddress size k a
    let c ← gpr control
    let k := (← gpr index).field 0 8
    let x := lowBits ((← src.read) >>> c.field 0 8) (c.field 8 8)
    let x := ~~~(← readGpr size.size left) &&& (← right.read)
    let x ← src.read
    let x ← src.read
    let x ← src.read
    let x ← src.read
    op.inWord k width (.mem lock word)
    pure ((← readMem width word).bit (k.toNat % width.bits))
    setOnlyFlag .zf empty
    setScanFlags (start.pick .bsf .bsr) x
    undefine u [x] [.pf]
    whenShownIf .zeroScanClearsUpperHalf (size == .b32) (writeGpr size dst old)
    writeGpr size.size dst (Bits.pdep (← readGpr size.size src) (← mask.read))
    writeGpr size.size dst (Bits.pext (← readGpr size.size src) (← mask.read))
    writeGpr size.size dst x
    writeIndex start size.size dst x
    writeNat size.size dst (Bits.onePositions x).length
    writeNat size.size dst (start.zeros x)
    writeWithFlags effect .andn size.size dst x false
    writeWithFlags effect .bzhi size.size dst (lowBits (← src.read) k) (size.bits ≤ᵇ k)
    writeWithFlags effect op.undefined size.size dst (op.apply x) (op.carry x)
  .leaving (fun f => { resultFlags x f with cf := carry, of := false })
  effect.write (bitFieldFlags u x carry [])
  else unlessShown .scanKeepsFlags do
  else writeGpr size dst (Bits.ofNat size.bits (start.firstSet x))
  if x.toNat == 0 then do
  if ← quirk .scanFreesFlags then undefine u [x] [.cf, .pf, .af, .sf, .of]
  let accessed := if ← shows .bitTestByteAccess then Size.b8 else size
  let bytes := Bits.sshiftRight k 3 &&& -Bits.ofNat 64 accessed.bytes
  let empty := x.toNat == 0
  let i := k.toNat % size.bits
  let old ← readGpr size dst
  pure ((← word.modify fun a => op.apply a i).bit i)
  pure (accessed, { a with disp := a.disp + bytes })
  setFlag .cf bit
  setFlag .zf empty
  undefine .bitTest [Bits.ofBool 1 bit] [.pf, .af, .sf, .of]
  whenShown .bitTestFreesZero do setFlag .zf (← anyBool)
  word.flagsFirst fun a => setBitTestFlags (a.bit i)
  writeGpr size dst (Bits.ofNat size.bits k)
  writeGpr size dst x
  | .andn size dst left right effect => do
  | .bextr size dst src control effect => do
  | .bitModify op _ base offset => do setBitTestFlags (← op.run (← bitOffset offset) base)
  | .bls op size dst src effect => do
  | .blsi => .blsi
  | .blsmsk => .blsmsk
  | .blsr => .blsr
  | .bt _ base offset => do setBitTestFlags (← readBit (← bitOffset offset) base)
  | .bzhi size dst src index effect => do
  | .countZeros start size dst src effect => do  -- TZCNT LZCNT
  | .crc32 _ dst src => do writeGpr .b32 dst (crc32c (← readGpr .b32 dst) (← src.read))
  | .imm v => pure (Bits.ofNat 64 (v.toNat % size.bits))
  | .mem a => do
  | .mem lock a => do
  | .pdep size dst src mask => do
  | .pext size dst src mask => do
  | .popcnt size dst src effect => do
  | .reg r => do return (← readReg r).bit (k.toNat % size.bits)
  | .reg r => do return Bits.sext 64 (← readReg r)
  | .reg r => op.inWord k size (.reg r)
  | .scan start size dst src => do  -- BSF BSR
  | .setcc cond dst => do dst.write (Bits.ofBool 8 (cond.holds (← regs).flags))
  | .setzucc cond dst => do setGpr dst (Bits.ofBool 64 (cond.holds (← regs).flags))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Bit tests, scans, counts and fields, SETcc and CRC32. -/
/-- A register holds a signed offset into a bit string; a constant stays inside one word. -/
/-- A zero source usually leaves `dst` alone. -/
/-- Intel usually clears the flags other than ZF, but chips and SDM 2A BSF differ on PF. -/
/-- PF and AF are undefined, and so are the flags in `more`. -/
/-- The word of memory that holds bit `k`. It may be just one byte. -/
@[expose] public section
def bitAddress (size : Size) (k : Bits 64) (a : Address) : Sem (Size × Address) := do
def bitFieldFlags (u : ChipResult) (x : Bits n) (carry : Bool) (more : List Flag) : FlagChange :=
def bitOffset : RegImm size → Sem (Bits 64)
def BitOps.run : BitOps → Sem Unit
def BlsOp.undefined : BlsOp → ChipResult
def BtOp.inWord (op : BtOp) (k : Bits 64) (size : Size) (word : RmwDest size) : Sem Bool := do
def BtOp.run (op : BtOp) (k : Bits 64) : RmwDest size → Sem Bool
def readBit (k : Bits 64) : RegMem size → Sem Bool
def setBitTestFlags (bit : Bool) : Sem Unit := do
def setScanFlags (u : ChipResult) (x : Bits n) : Sem Unit := do
def writeIndex (start : Half) (size : Size) (dst : Gpr) (x : Bits size.bits) : Sem Unit := do
def writeNat (size : Size) (dst : Gpr) (k : Nat) : Sem Unit :=
def writeWithFlags (effect : FlagEffect) (u : ChipResult) (size : Size) (dst : Gpr)
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Crypto.Galois
public import X86.Insn.General.FlagChange
variable {n : Nat} {size : Size}
