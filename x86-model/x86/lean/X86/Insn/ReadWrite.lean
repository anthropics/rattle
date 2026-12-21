



































































      (do storeAs .bytewise .plain (← y) high))
      (index.map fun i => r.gpr.get i.reg <<< i.scale.shift).getD 0#64
      flags old
      persistFlags
    (base.map r.gpr.get).getD 0#64 +
    (flags : (old new : Bits sz.bits) → Sem Unit) : Sem Unit := do
    else do if ← showsIf .wrapFree (beyond != 0) then anyUpTo beyond else pure 0
    faultLate a (n / 8) .write do
    let (first, rest) ← par head (locateRun (a.plus (offset + bytes - wrapped)) 0 wrapped kind)
    let a ← src.read
    let locs ← locateBoth first second
    let old ← load n (← locateMem a (n / 8) .write)
    let old ← readReg r
    Ndd (RmwDest sz) (RegMem sz) → (Bits sz.bits → Bits sz.bits) → Sem (Bits sz.bits)
    pure (first ++ rest)
    pure a
    pure old
    Sem Loc := do
    Sem Unit := do
    Sem Unit := do
    storeAs .bytewise .plain (← first) low
    storeAs .bytewise .plain (← second) high
    storeBoth (pure locs.1) (pure locs.2)
    void (inTurn .laterFaultFirst (do storeAs .bytewise .plain (← x) low)
    when careful (void (locateBoth first second))
    writeGprZx dst (f a)
    writeReg r (f old)
  beforeFault (void (locateMem a bytes kind)) keep
  dst.flagsFirst fun a => flags a (f a)
  else do pure ((← effectiveAddress a).toNat + bytes - 2 ^ a.width)
  else if ← shows .partialStoreOnFault then storeBoth first second else do
  else loadThenStore a f
  flags a (f a)
  gp
  if !(← shows .partOrderFree) then do
  if a.addressSize == .b64 then pure 0
  if bytes == 0 then pure [] else do locatePages (← linearPart a offset bytes kind) bytes kind
  if lock == .locked then do lockedRmw (← locateLocked a (n / 8)) f
  if split then do pure (← par (lockingBus loc) checkSplitLock).1 else loc
  if wrapped == 0 then head else do
  let a ← dst.modify f
  let beyond := min bytes (← overhang a (offset + bytes))
  let first := locateMem a (m / 8) .write
  let flags := (← regs).flags
  let head := locateRun a offset (bytes - wrapped) kind
  let loc := locateMem a bytes .write
  let loc ← locateMem a (n / 8) .write
  let old ← gpr g
  let old ← load n loc
  let second := locateMem (a.plus (m / 8)) (n / 8) .write
  let split := crossesLine (← linearStart a).toNat bytes
  let storeBoth := fun (x y : Sem Loc) =>
  let target ← if ← shows .rmwTranslatesTwice then locateMem a (n / 8) .write else pure loc
  let wrapped ← if ← usuallyIf .wrapFree wraps (beyond == bytes) then pure bytes
  let wraps := a.addressSize == .b32 && !(← regs).in64BitMode && 32 ≤ᵇ (← overhang a 64)
  linearAddress a.seg ((← effectiveAddress a) + Bits.ofNat 64 offset) bytes kind
  load sz.bits (← locateMem a sz.bytes .read)
  loadAt atomicity a.seg (← effectiveAddress a) n
  locate a.seg (← effectiveAddress a) bytes kind
  locateWrapping true a offset bytes kind
  parUnder .laterFaultFirst x y
  persist fun r => { r with flags := flags }
  pure ((← readGpr sz high) ++ (← readGpr sz low))
  pure (Bits.zext 64 (Bits.zext a.width (a.origin.value (← regs) + a.disp)))
  pure (Segmentation.start (← regs) a.seg (← effectiveAddress a))
  pure old
  setGpr g (if sz.bits <ᵇ 32 then Bits.splice old 0 v else Bits.zext 64 v)
  store (← locateMem a sz.bytes .write) v
  store target (f old)
  storeAt atomicity kind a.seg (← effectiveAddress a) v
  when ((← linearStart a).toNat % bytes != 0) (misalignedGp a bytes)
  whenShown .segmentBeforeAlignment (void (linearAddress a.seg (← effectiveAddress a) bytes .read))
  whenShownIf .alignedWrapFaults wraps (raise (Segmentation.fault a.seg))
  writeGpr sz high (Bits.slice x sz.bits sz.bits)
  writeGpr sz low (Bits.slice x 0 sz.bits)
  { a with disp := a.disp + Bits.ofNat 64 bytes }
  | .ah => .rax
  | .anyRsp => do if ← shows .evexMisreadsRsp then anyBits sz.bits else readGpr sz .rsp
  | .anyRsp, v => writeGprZx .rsp v
  | .bh => .rbx
  | .ch => .rcx
  | .cl => readGpr .b8 .rcx
  | .dh => .rdx
  | .ds => .ds
  | .es => .es
  | .fs => .fs
  | .gs => .gs
  | .imm k => pure k
  | .imm v => pure v
  | .imm v => pure v
  | .inPlace (.mem _ _ x) => x.read
  | .inPlace (.mem lock a _) => .inPlace (.mem lock a)
  | .inPlace (.reg _ x) => x.read
  | .inPlace (.reg r _) => .inPlace (.reg r)
  | .inPlace r => r
  | .inPlace r => writeGpr sz r v
  | .inPlace t => t.flagsFirst flags
  | .inPlace t, f => t.modify f
  | .inPlace x => .inPlace (x.rmwDest .unlocked)
  | .into _ _ => pure ()
  | .into _ operands => operands.readRight
  | .into _ r => r
  | .into dst operands => .into dst operands.left
  | .into dst src => .into dst src
  | .into dst src, f => do
  | .into r _ => writeGprZx r v
  | .locked => pure ()
  | .mem _ x => x.read
  | .mem a => .mem lock a
  | .mem a => readMem sz a
  | .mem a => readMem sz a
  | .mem a => readMem sz a
  | .mem a _ => .mem a
  | .mem a, v => writeMem sz a v
  | .mem a, v => writeMem sz a v
  | .mem lock a => memFlagsFirst a flags lock
  | .mem lock a, f => modifyMem lock a f
  | .reg _ => pure ()
  | .reg _ x => x.read
  | .reg r => .reg r
  | .reg r => readGpr sz r
  | .reg r => readReg r
  | .reg r => readReg r
  | .reg r => readReg r
  | .reg r _ => .reg r
  | .reg r, f => do
  | .reg r, v => writeGprZx r v
  | .reg r, v => writeReg r v
  | .regs base index =>
  | .rip => r.rip
  | .ss => .ss
  | .unlocked => whenShown .flagsBeforeStore do
  | _, .high r => do return Bits.slice (← gpr r.gpr) 8 8
  | _, .high r, v => do setGpr r.gpr (Bits.splice (← gpr r.gpr) 8 v)
  | sz, .low g => readGpr sz g
  | sz, .low g, v => writeGpr sz g v
  ⟨seg, .regs (some base) none, 0#64, addressSize⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses -/
/-! ## Memory -/
/-! ## Operands -/
/-! ## Read-modify-write operands -/
/-! ## Registers -/
/-! The meaning of integer operands: reading, writing and updating them. -/
/-- A 32-bit write clears the upper half; narrower writes keep the other bits. -/
/-- A load and then a store, which other processors may come between. -/
/-- A segment fault may be reported first. -/
/-- An operand of any width, whose pieces may be translated one by one. -/
/-- An unlocked update may fault with the `flags` for the value it loaded. -/
/-- Apply `f` and set the flags from the old and new values. -/
/-- Apply `f` to the operand and return its old value; one indivisible step if locked. -/
/-- How many of the first `bytes` of an operand lie past the end of a 16-bit or 32-bit address
/-- Locate an operand again. If that faults now, `keep` runs before the fault. -/
/-- Make the current flags survive a fault. -/
/-- One operand stored as two accesses, neither promised to be atomic. If `careful`, both are
/-- Part of an operand that processors access in pieces, each with its own address. A part wholly
/-- The address in a register, as some instructions imply it. -/
/-- The high half wins if the registers are the same. -/
/-- The linear address of an operand, before any check. -/
/-- The linear address of part of an operand that is exempt from alignment checking. -/
/-- The offset in the segment. -/
/-- Two translations, in order except under `laterFaultFirst`. -/
@[expose] public section
abbrev Address.inReg (seg : Seg) (base : Gpr) (addressSize : Size16Up) : Address :=
abbrev Address.width (a : Address) : Nat := a.addressSize.bits
abbrev Ndd.modifyWithFlags (dst : Ndd (RmwDest sz) (RegMem sz)) (f : Bits sz.bits → Bits sz.bits)
abbrev readWide (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
abbrev writeMem (sz : Size) (a : Address) (v : Bits sz.bits) : Sem Unit := do
abbrev writeWide {n : Nat} (atomicity : Atomicity) (kind : StoreKind) (a : Address) (v : Bits n) :
checked first. -/
def Address.plus (a : Address) (bytes : Nat) : Address :=
def AddrOrigin.value (r : Regs) : AddrOrigin → Bits 64
def checkAlignedWrap (a : Address) : Sem Unit := do
def effectiveAddress (a : Address) : Sem (Bits 64) := do
def faultLate (a : Address) (bytes : Nat) (kind : AccessKind) (keep : Sem Unit) : Sem Unit :=
def GprMem.read (sz : Size) : GprMem → Sem (Bits sz.bits)
def GprMem.write (sz : Size) : GprMem → Bits sz.bits → Sem Unit
def HighByte.gpr : HighByte → Gpr
def linearPart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem (Bits 64) := do
def linearStart (a : Address) : Sem (Bits 64) := do
def LoadableSeg.seg : LoadableSeg → Seg
def loadThenStore {n : Nat} (a : Address) (f : Bits n → Bits n) : Sem (Bits n) := do
def locateBoth {α β : Type} (x : Sem α) (y : Sem β) : Sem (α × β) :=
def locateLocked (a : Address) (bytes : Nat) : Sem Loc := do
def locateMem (a : Address) (bytes : Nat) (kind : AccessKind) : Sem Loc := do
def locatePart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc :=
def locateRun (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc := do
def locateWrapping (wraps : Bool) (a : Address) (offset bytes : Nat) (kind : AccessKind) :
def memFlagsFirst {n : Nat} (a : Address) (flags : Bits n → Sem Unit) : Lock → Sem Unit
def misalignedGp (a : Address) (bytes : Nat) : Sem Unit := do
def modifyMem {n : Nat} (lock : Lock) (a : Address) (f : Bits n → Bits n) : Sem (Bits n) := do
def Ndd.dest : Ndd (RmwOperands sz) (TwoOperands sz) → Ndd (RmwDest sz) (RegMem sz)
def Ndd.flagsFirst (flags : Bits sz.bits → Sem Unit) : Ndd (RmwDest sz) (RegMem sz) → Sem Unit
def Ndd.left : Ndd Gpr Gpr → Gpr
def Ndd.modify :
def Ndd.readSource : Ndd (RmwOperands sz) (TwoOperands sz) → Sem (Bits sz.bits)
def Ndd.unlocked : Ndd (RegMem sz) (RegMem sz) → Ndd (RmwDest sz) (RegMem sz)
def Ndd.write (sz : Size) (v : Bits sz.bits) : Ndd Gpr Gpr → Sem Unit
def overhang (a : Address) (bytes : Nat) : Sem Nat := do
def persistFlags : Sem Unit := do
def readEdxEax : Sem (Bits 64) := readGprPair .b32 .rdx .rax
def readGpr (sz : Size) (g : Gpr) : Sem (Bits sz.bits) := do return Bits.zext sz.bits (← gpr g)
def readGprPair (sz : Size) (high low : Gpr) : Sem (Bits (sz.bits + sz.bits)) := do
def readMem (sz : Size) (a : Address) : Sem (Bits sz.bits) := do
def readReg : {sz : Size} → Reg sz → Sem (Bits sz.bits)
def RegImm.read : RegImm sz → Sem (Bits sz.bits)
def RegMem.read : RegMem sz → Sem (Bits sz.bits)
def RegMem.rmwDest (lock : Lock) : RegMem sz → RmwDest sz
def RegMem.write : RegMem sz → Bits sz.bits → Sem Unit
def RegMemImm.read : RegMemImm sz → Sem (Bits sz.bits)
def requireAligned (a : Address) (bytes : Nat) : Sem Unit := do
def RmwDest.flagsFirst (flags : Bits sz.bits → Sem Unit) : RmwDest sz → Sem Unit
def RmwDest.modify : RmwDest sz → (Bits sz.bits → Bits sz.bits) → Sem (Bits sz.bits)
def ShiftCount.read : ShiftCount → Sem (Bits 8)
def storeInTwo {m n : Nat} (careful : Bool) (a : Address) (low : Bits m) (high : Bits n) :
def TwoOperands.left : TwoOperands sz → RegMem sz
def TwoOperands.readRight : TwoOperands sz → Sem (Bits sz.bits)
def writeEdxEax (v : Bits 64) : Sem Unit := writeGprPair .b32 .rdx .rax v
def writeGpr (sz : Size) (g : Gpr) (v : Bits sz.bits) : Sem Unit := do
def writeGprPair {n : Nat} (sz : Size) (high low : Gpr) (x : Bits n) : Sem Unit := do
def writeGprZx {n : Nat} (g : Gpr) (v : Bits n) : Sem Unit := setGpr g (Bits.zext 64 v)
def writeReg : {sz : Size} → Reg sz → Bits sz.bits → Sem Unit
end X86.Insn
module
namespace X86.Insn
number of the last bytes past the end may wrap. -/
open Sem
past the end of the address range starts again at offset zero if it `wraps`. Under `wrapFree` any
public import X86.Sem.ControlFlow
public import X86.Sem.Registers
public import X86.Syntax.Operand
range. -/
variable {sz : Size}
