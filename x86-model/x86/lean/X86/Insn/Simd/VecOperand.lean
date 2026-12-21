




























    (f : (old left right : Bits length.bits) → Bits length.bits) : Sem Unit := do
    -- If `kept` has no new exception, all are kept, so MXCSR soon stops changing.
    checkElementRange s.lane a s.masking
    let enabled := if r.xcr0.zmmHi256 then 512 else 256
    let kept := start.mxcsr.toBits ||| (r.mxcsr.toBits &&& (← anyBits 6).zext 32)
    loadVec s .ordinary n a
    pure 0#s.lane.bits
    readMem s.lane a
    restart
    Sem Unit := do
    touchMasked s.lane.bits a .read
    when (kept != start.mxcsr.toBits) (modifyRegs fun s => { s with mxcsr := .ofBits kept })
    when (s.encoding == .legacy && n == 128) (requireSseAligned a)
    when start.systemFlags.rf setResumeFlag
    { r with vec := r.vec.set v ((r.vec.get v).splice 0 (Bits.zext enabled x)) }
    | .evex => .evexNeedsSse
    | .evex => avx && r.xcr0.opmask && r.xcr0.zmmHi256 && r.xcr0.hi16Zmm
    | .legacy => sse
    | .legacy | .vex => .vexNeedsSse
    | .vex => avx
  checkAlignment (← linearPart a 0 8 .read) 16
  else do
  else finish
  if (← activeLanes s).contains 0 then do
  if (← regs).in64BitMode then maybe whole else whenShown .halfReadChecksWhole whole
  if ← showsIf .legacyFormRestarts (encoding == .legacy && changed) then do
  let active := (← activeLanes s).contains 0
  let avx := r.cr4.osxsave && r.xcr0.sse && r.xcr0.avx
  let changed := r.flags.toBits != start.flags.toBits || r.mxcsr.toBits != start.mxcsr.toBits
  let doubt : Choice := match encoding with
  let enabled := match encoding with
  let lanes ← activeWithin s n
  let merged := setLanes rest (lanes.map fun i => (i, x.lane s.lane.bits i))
  let n := v.shape.bits
  let r ← regs
  let r ← regs
  let rest ← inactiveLanes n dst s.masking
  let rest ← inactiveLanes s.lane.bits dst s.masking
  let right ← readSource (source v.shape) (source v.shape).bits v.right
  let right ← readUnaligned (if ← shows .unpackReadsHalf then 64 else 128) (.mem a)
  let sse := r.cr4.osfxsr && !r.cr0.em
  let start ← startRegs
  let upper ← if encoding == .legacy then readVec 512 v else pure 0#512
  let whole := void (linearPart a 0 16 .read)
  let y ← readSource (.whole encoding length .b64) length.bits right.source
  modifyRegs fun r =>
  nmIf r.cr0.ts
  pure (← readVec s.bits left, ← readSource s s.bits right)
  requireSseAligned a
  setVec v (upper.splice 0 x)
  udIf (!enabled)
  udIf (← showsIf doubt (!sse && (← quirk .avxMayNeedSse)))
  when (!(← regs).mxcsr.allowsMisaligned) (requireAligned a 16)
  writeLanes v.shape v.dst (f n (← readVec n v.dst) (← readVec n v.left) (Bits.zext n right))
  writeMask dst (Bits.ofFlags 64 ((← activeLanes s).map fun i => (i, bit i)))
  writeVec .legacy dst (f (← readVec 128 dst) (Bits.zext 128 right))
  writeVec encoding dst (f (← readVec length.bits dst) (← readVec length.bits left) y)
  writeVec s.encoding dst (Bits.zext (max n 128) merged)
  writeVec s.encoding dst (if active then x else x.splice 0 rest)
  { s.noFaultSuppression with lane := lane }
  | .broadcast a => do loadBroadcast n s.lane a s.masking (← activeWithin s n)
  | .mem _ dst _ => storeVec s .ordinary dst x
  | .mem a => do
  | .mem a => loadUnmasked .ordinary n a
  | .mem a | .broadcast a => loadScalar s a
  | .none | .merge _ => readVec n dst
  | .reg _ dst _ => writeLanes s dst x
  | .reg v => readVec n v
  | .reg v => readVec n v
  | .reg v => readVec s.lane.bits v
  | .zero _ => pure 0#n
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Reading and writing vector operands. -/
/-- `n` bits in lanes of `s.lane`. -/
/-- `source` gives the shape of the right source, such as `Shape.faultSuppression` or
/-- A function of the old destination and the two sources, at any vector width. -/
/-- A legacy form may start again before `finish` writes its result. It keeps the flags and some of
/-- A result narrower than 128 bits is padded with zeros. -/
/-- An instruction with one vector length. -/
/-- An SSE instruction that uses only the low half of its memory operand may read no more, yet
/-- Clear all but the low `n` bits. -/
/-- Fault suppression, the usual case, leaves the shape as it is: only active lanes of memory are
/-- Legacy encodings keep the upper bits of the register; the others clear them. -/
/-- No fault suppression: all of memory is read, and may fault. Classes such as E4NF. -/
/-- Only the lowest lane is masked. -/
/-- The operating system must have enabled the register state. SDM 2A 2.5, 2.8. -/
/-- The upper half is untouched while XCR0 disables it (SDM 1 13.3); see `setXcr0` for AMD. -/
/-- What inactive lanes of a destination register hold afterwards. -/
/-- Without fault suppression, and with lanes of size `lane`. -/
@[expose] public section
`Shape.noFaultSuppression`. -/
abbrev keepLowBits (n : Nat) (v : VReg) : Sem Unit := do writeVec .vex v (← readVec n v)
abbrev loadScalar (s : Shape) (a : Address) : Sem (Bits s.lane.bits) := do
abbrev Shape.allLanesOf (lane : Size) (s : Shape) : Shape :=
abbrev Shape.faultSuppression (s : Shape) : Shape := s
abbrev VecFn := (n : Nat) → (old left right : Bits n) → Bits n
check the range of the whole. -/
def inactiveLanes (n : Nat) (dst : VReg) : Masking → Sem (Bits n)
def Operands.run (v : Operands) (source : Shape → Shape) (f : VecFn) : Sem Unit := do
def readPair (s : Shape) (left : VReg) (right : VecSource) : Sem (Bits s.bits × Bits s.bits) := do
def readScalar (s : Shape) : VecSource → Sem (Bits s.lane.bits)
def readSource (s : Shape) (n : Nat) : VecSource → Sem (Bits n)
def readUnaligned (n : Nat) : VecMem → Sem (Bits n)
def readVec (n : Nat) (v : VReg) : Sem (Bits n) := do return Bits.zext n ((← regs).vec.get v)
def requireSimd (encoding : Encoding) : Sem Unit := do
def requireSseAligned (a : Address) : Sem Unit := do
def runAt (encoding : Encoding) (length : Length) (dst left : VReg) (right : VecMem)
def runOnLowHalf (dst : VReg) (a : Address) (f : (left right : Bits 128) → Bits 128) :
def setVec (v : VReg) (x : Bits 512) : Sem Unit :=
def Shape.noFaultSuppression (s : Shape) : Shape := { s with masking := .none }
def VecDest.write (s : Shape) (x : Bits n) : VecDest → Sem Unit
def writeBits (s : Shape) (dst : KReg) (bit : Nat → Bool) : Sem Unit := do
def writeLanes (s : Shape) (dst : VReg) (x : Bits n) : Sem Unit := do
def writeOrRestart (encoding : Encoding) (finish : Sem Unit) : Sem Unit := do
def writeScalar (s : Shape) (dst : VReg) (x : Bits 128) : Sem Unit := do
def writeVec (encoding : Encoding) (v : VReg) (x : Bits n) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.Simd.VecMemory
public import X86.Sem.Progress
read. SDM 2A 2.8, classes such as E4. -/
the MXCSR exceptions it has set, so this shows only if it has set any. -/
variable {n : Nat}
