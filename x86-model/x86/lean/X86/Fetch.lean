-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Extent
public import X86.Sem.ControlFlow
public import X86.Syntax.Instr

/-! Feeding the decoder from memory, and how invalid bytes fault. -/

@[expose] public section
namespace X86.Decode
open Sem

/-- Move RIP past the next byte. The answer has it, and the bytes fetched so far from its aligned 8
bytes, latest first. They are read at once, and the answer is `none` if those in `held` have
changed. APM 2 7.6.1. -/
def nextByte (held : Bytes) : Sem (Option (Byte × Bytes)) := do
  let a ← locateCode (← regs).rip
  let block : Bytes := if Physical.aligned a 8 then [] else held
  let bytes ← fetchCode (a :: block.loc)
  modifyRegs fun r => { r with rip := r.rip + 1#64 }
  let b := bytes.headD 0#8
  pure (if bytes.drop 1 == block.map (·.2) then some (b, (a, b) :: block) else none)

/-! ## Bytes that are not an instruction -/

/-- #UD, after the fault for a missing ENDBR. #NM has the same priority. SDM 3A 7.9, Intel erratum
GNR83. -/
def rejectOpcode {α : Type} : Sem α := do
  checkEndbranch
  when ((← regs).cr0.ts || (← regs).cr0.em) (maybe (raise .deviceNotAvailable))
  ud

/-- As `rejectOpcode` without #NM, for UD0, UD1 and reserved fields. -/
def undefinedOpcode : Sem Unit := do
  checkEndbranch
  ud

def fetchAhead : (left : Nat) → Sem Unit
  | .zero => pure ()
  | .succ left => maybe do
    void (nextByte [])
    fetchAhead left

/-- Up to 32 bytes in all may be fetched, and fault first. SDM 3A 7.9; Intel erratum SPR60. -/
def tooLong {α : Type} : Sem α := do
  if ← shows .overlongFetchesOn then fetchAhead (32 - maxLength)
  else whenShown .overlongFetchesNext (void (nextByte []))
  whenShown .endbranchBeforeLength checkEndbranch
  gp

def mayBePrefix (b : Byte) : Bool :=
  b.field 4 4 == 4
    || [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3].contains b.toNat

/-- No instruction that starts this way is longer: prefixes, 3 bytes of escape and opcode (5 with
VEX, EVEX or XOP), ModRM, SIB and two 4-byte constants. SDM 2A 2.1, APM 3 1.1, APX 3.1.2. -/
def longestLength (seen : List Byte) : Nat :=
  let prefixes := (seen.takeWhile mayBePrefix).length
  let vector := [0x62, 0x8F, 0xC4].contains (seen.getD prefixes 0#8).toNat
  prefixes + (if vector then 5 else 3) + 10

def rejectWithin {α : Type} (mayOverrun : Bool) : (left : Nat) → Sem α
