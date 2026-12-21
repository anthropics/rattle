-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ControlFlow
public import X86.Syntax.Operand
public import X86.Sem.Registers

/-! The meaning of integer operands: reading, writing and updating them. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {sz : Size}

/-! ## Addresses -/

def AddrOrigin.value (r : Regs) : AddrOrigin → Bits 64
  | .rip => r.rip
  | .regs base index =>
    (base.map r.gpr.get).getD 0#64 +
      (index.map fun i => r.gpr.get i.reg <<< i.scale.shift).getD 0#64

abbrev Address.width (a : Address) : Nat := a.addressSize.bits

/-- The address in a register, as some instructions imply it. -/
abbrev Address.inReg (seg : Seg) (base : Gpr) (addressSize : Size16Up) : Address :=
  ⟨seg, .regs (some base) none, 0#64, addressSize⟩

def Address.plus (a : Address) (bytes : Nat) : Address :=
  { a with disp := a.disp + Bits.ofNat 64 bytes }

/-- The offset in the segment. -/
def effectiveAddress (a : Address) : Sem (Bits 64) := do
  pure (Bits.zext 64 (Bits.zext a.width (a.origin.value (← regs) + a.disp)))

/-- The linear address of an operand, before any check. -/
def linearStart (a : Address) : Sem (Bits 64) := do
  pure (Segmentation.start (← regs) a.seg (← effectiveAddress a))

/-! ## Registers -/

def LoadableSeg.seg : LoadableSeg → Seg
  | .es => .es
  | .ss => .ss
  | .ds => .ds
  | .fs => .fs
  | .gs => .gs

def HighByte.gpr : HighByte → Gpr
  | .ah => .rax
  | .ch => .rcx
  | .dh => .rdx
  | .bh => .rbx

def readGpr (sz : Size) (g : Gpr) : Sem (Bits sz.bits) := do return Bits.zext sz.bits (← gpr g)

/-- A 32-bit write clears the upper half; narrower writes keep the other bits. -/
def writeGpr (sz : Size) (g : Gpr) (v : Bits sz.bits) : Sem Unit := do
  let old ← gpr g
  setGpr g (if sz.bits <ᵇ 32 then Bits.splice old 0 v else Bits.zext 64 v)

def writeGprZx {n : Nat} (g : Gpr) (v : Bits n) : Sem Unit := setGpr g (Bits.zext 64 v)

def Ndd.left : Ndd Gpr Gpr → Gpr
  | .inPlace r => r
  | .into _ r => r

def Ndd.write (sz : Size) (v : Bits sz.bits) : Ndd Gpr Gpr → Sem Unit
  | .inPlace r => writeGpr sz r v
  | .into r _ => writeGprZx r v

def readGprPair (sz : Size) (high low : Gpr) : Sem (Bits (sz.bits + sz.bits)) := do
  pure ((← readGpr sz high) ++ (← readGpr sz low))

/-- The high half wins if the registers are the same. -/
def writeGprPair {n : Nat} (sz : Size) (high low : Gpr) (x : Bits n) : Sem Unit := do
  writeGpr sz low (Bits.slice x 0 sz.bits)
  writeGpr sz high (Bits.slice x sz.bits sz.bits)

def readEdxEax : Sem (Bits 64) := readGprPair .b32 .rdx .rax

def writeEdxEax (v : Bits 64) : Sem Unit := writeGprPair .b32 .rdx .rax v

def readReg : {sz : Size} → Reg sz → Sem (Bits sz.bits)
  | sz, .low g => readGpr sz g
  | _, .high r => do return Bits.slice (← gpr r.gpr) 8 8

def writeReg : {sz : Size} → Reg sz → Bits sz.bits → Sem Unit
  | sz, .low g, v => writeGpr sz g v
  | _, .high r, v => do setGpr r.gpr (Bits.splice (← gpr r.gpr) 8 v)

/-! ## Memory -/

def locateMem (a : Address) (bytes : Nat) (kind : AccessKind) : Sem Loc := do
  locate a.seg (← effectiveAddress a) bytes kind

def readMem (sz : Size) (a : Address) : Sem (Bits sz.bits) := do
  load sz.bits (← locateMem a sz.bytes .read)

abbrev writeMem (sz : Size) (a : Address) (v : Bits sz.bits) : Sem Unit := do
  store (← locateMem a sz.bytes .write) v

/-- An operand of any width, whose pieces may be translated one by one. -/
abbrev readWide (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
  loadAt atomicity a.seg (← effectiveAddress a) n

abbrev writeWide {n : Nat} (atomicity : Atomicity) (kind : StoreKind) (a : Address) (v : Bits n) :
    Sem Unit := do
  storeAt atomicity kind a.seg (← effectiveAddress a) v

/-- The linear address of part of an operand that is exempt from alignment checking. -/
def linearPart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem (Bits 64) := do
  linearAddress a.seg ((← effectiveAddress a) + Bits.ofNat 64 offset) bytes kind

def locateRun (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc := do
  if bytes == 0 then pure [] else do locatePages (← linearPart a offset bytes kind) bytes kind

/-- How many of the first `bytes` of an operand lie past the end of a 16-bit or 32-bit address
range. -/
def overhang (a : Address) (bytes : Nat) : Sem Nat := do
  if a.addressSize == .b64 then pure 0
  else do pure ((← effectiveAddress a).toNat + bytes - 2 ^ a.width)

/-- Part of an operand that processors access in pieces, each with its own address. A part wholly
past the end of the address range starts again at offset zero if it `wraps`. Under `wrapFree` any
number of the last bytes past the end may wrap. -/
def locateWrapping (wraps : Bool) (a : Address) (offset bytes : Nat) (kind : AccessKind) :
    Sem Loc := do
  let beyond := min bytes (← overhang a (offset + bytes))
  let wrapped ← if ← usuallyIf .wrapFree wraps (beyond == bytes) then pure bytes
    else do if ← showsIf .wrapFree (beyond != 0) then anyUpTo beyond else pure 0
  let head := locateRun a offset (bytes - wrapped) kind
  if wrapped == 0 then head else do
    let (first, rest) ← par head (locateRun (a.plus (offset + bytes - wrapped)) 0 wrapped kind)
    pure (first ++ rest)

def locatePart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc :=
  locateWrapping true a offset bytes kind

/-- Two translations, in order except under `laterFaultFirst`. -/
def locateBoth {α β : Type} (x : Sem α) (y : Sem β) : Sem (α × β) :=
  parUnder .laterFaultFirst x y

/-- One operand stored as two accesses, neither promised to be atomic. If `careful`, both are
checked first. -/
def storeInTwo {m n : Nat} (careful : Bool) (a : Address) (low : Bits m) (high : Bits n) :
    Sem Unit := do
  let first := locateMem a (m / 8) .write
  let second := locateMem (a.plus (m / 8)) (n / 8) .write
