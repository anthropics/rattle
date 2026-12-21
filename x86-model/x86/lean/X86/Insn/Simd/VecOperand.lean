-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Progress
public import X86.Insn.Simd.VecMemory

/-! Reading and writing vector operands. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- The operating system must have enabled the register state. SDM 2A 2.5, 2.8. -/
def requireSimd (encoding : Encoding) : Sem Unit := do
  let r ← regs
  let sse := r.cr4.osfxsr && !r.cr0.em
  let avx := r.cr4.osxsave && r.xcr0.sse && r.xcr0.avx
  let enabled := match encoding with
    | .legacy => sse
    | .vex => avx
    | .evex => avx && r.xcr0.opmask && r.xcr0.zmmHi256 && r.xcr0.hi16Zmm
  udIf (!enabled)
  let doubt : Choice := match encoding with
    | .legacy | .vex => .vexNeedsSse
    | .evex => .evexNeedsSse
  udIf (← showsIf doubt (!sse && (← quirk .avxMayNeedSse)))
  nmIf r.cr0.ts

def readVec (n : Nat) (v : VReg) : Sem (Bits n) := do return Bits.zext n ((← regs).vec.get v)

/-- The upper half is untouched while XCR0 disables it (SDM 1 13.3); see `setXcr0` for AMD. -/
def setVec (v : VReg) (x : Bits 512) : Sem Unit :=
  modifyRegs fun r =>
    let enabled := if r.xcr0.zmmHi256 then 512 else 256
    { r with vec := r.vec.set v ((r.vec.get v).splice 0 (Bits.zext enabled x)) }

/-- Legacy encodings keep the upper bits of the register; the others clear them. -/
def writeVec (encoding : Encoding) (v : VReg) (x : Bits n) : Sem Unit := do
  let upper ← if encoding == .legacy then readVec 512 v else pure 0#512
  setVec v (upper.splice 0 x)

/-- Clear all but the low `n` bits. -/
abbrev keepLowBits (n : Nat) (v : VReg) : Sem Unit := do writeVec .vex v (← readVec n v)

/-- A legacy form may start again before `finish` writes its result. It keeps the flags and some of
the MXCSR exceptions it has set, so this shows only if it has set any. -/
def writeOrRestart (encoding : Encoding) (finish : Sem Unit) : Sem Unit := do
  let start ← startRegs
  let r ← regs
  let changed := r.flags.toBits != start.flags.toBits || r.mxcsr.toBits != start.mxcsr.toBits
  if ← showsIf .legacyFormRestarts (encoding == .legacy && changed) then do
    let kept := start.mxcsr.toBits ||| (r.mxcsr.toBits &&& (← anyBits 6).zext 32)
    -- If `kept` has no new exception, all are kept, so MXCSR soon stops changing.
    when (kept != start.mxcsr.toBits) (modifyRegs fun s => { s with mxcsr := .ofBits kept })
    when start.systemFlags.rf setResumeFlag
    restart
  else finish

/-- Fault suppression, the usual case, leaves the shape as it is: only active lanes of memory are
read. SDM 2A 2.8, classes such as E4. -/
abbrev Shape.faultSuppression (s : Shape) : Shape := s

/-- No fault suppression: all of memory is read, and may fault. Classes such as E4NF. -/
def Shape.noFaultSuppression (s : Shape) : Shape := { s with masking := .none }

/-- Without fault suppression, and with lanes of size `lane`. -/
abbrev Shape.allLanesOf (lane : Size) (s : Shape) : Shape :=
  { s.noFaultSuppression with lane := lane }

def requireSseAligned (a : Address) : Sem Unit := do
  when (!(← regs).mxcsr.allowsMisaligned) (requireAligned a 16)

/-- `n` bits in lanes of `s.lane`. -/
def readSource (s : Shape) (n : Nat) : VecSource → Sem (Bits n)
  | .reg v => readVec n v
