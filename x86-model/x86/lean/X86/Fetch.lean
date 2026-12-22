



















         allSegments := allSegments }
      rejectWithin mayOverrun left
      void (nextByte [])
    fetch allowed seen held rest
    fetch allowed seen held rest
    fetchAhead left
    if r.efer.uaie && r.in64BitMode then shows .taggedPrefixesCount else pure false
    let asBound ← showsIf .evexReadAsBound (!d.cpu.has .avx512f)
    match ← anyBool with
    match ← nextByte [] with
    match ← nextByte held with
    Parser Instr → Sem (Option Instr)
    rejectAfter seen (seen.foldl Parser.step (invalidLength d asBound))
    rejectOpcode
    unlessShown d (within (allowed seen none) (reject seen))
    void (nextByte [])
    when mayOverrun (maybe tooLong)
    whenShown d (within (allowed seen none) undefinedOpcode)
    { cpu := ← cpu, mode := (← regs).mode, apxEnabled := false, allSegments := false }
    | false => rejectOpcode
    | none => pure none
    | none => rejectOpcode
    | some x => fetch allowed (seen ++ [x.1]) x.2 (k x.1)
    | some x => rejectAfter (seen ++ [x.1]) (k x.1)
    | true => do
    || [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3].contains b.toNat
  b.field 4 4 == 4
  checkEndbranch
  checkEndbranch
  else whenShown .overlongFetchesNext (void (nextByte []))
  gp
  if allowed then m else stuck .instruction
  if ← shows .invalidLengthFree then rejectAny seen else do
  if ← shows .overlongFetchesOn then fetchAhead (32 - maxLength)
  let a ← locateCode (← regs).rip
  let allSegments ←
  let b := bytes.headD 0#8
  let block : Bytes := if Physical.aligned a 8 then [] else held
  let bytes ← fetchCode (a :: block.loc)
  let d : Dialect :=
  let longest := longestLength seen
  let prefixes := (seen.takeWhile mayBePrefix).length
  let vector := [0x62, 0x8F, 0xC4].contains (seen.getD prefixes 0#8).toNat
  modifyRegs fun r => { r with rip := r.rip + 1#64 }
  prefixes + (if vector then 5 else 3) + 10
  pure (if bytes.drop 1 == block.map (·.2) then some (b, (a, b) :: block) else none)
  pure { cpu := ← cpu, mode := r.mode, apxEnabled := r.cr4.osxsave && r.xcr0.apx
  rejectWithin (maxLength <ᵇ longest) (min longest maxLength - seen.length)
  ud
  ud
  when ((← regs).cr0.ts || (← regs).cr0.em) (maybe (raise .deviceNotAvailable))
  whenShown .endbranchBeforeLength checkEndbranch
  | .invalid => within (allowed seen none) (reject seen)
  | .invalid | .unmodelled | .mayReject _ _ | .reserved _ _ => rejectAny seen
  | .mayReject d rest => do
  | .next k => do
  | .next k => do
  | .reserved d rest => do
  | .ret _ => rejectOpcode
  | .ret i => within (allowed seen (some i)) (pure (some i))
  | .succ left => do
  | .succ left => maybe do
  | .tooLong => tooLong
  | .tooLong => within (allowed seen none) tooLong
  | .unmodelled => stuck .instruction
  | .zero => do
  | .zero => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Bytes that are not an instruction -/
/-! ## Fetching an instruction -/
/-! Feeding the decoder from memory, and how invalid bytes fault. -/
/-- #UD, after the fault for a missing ENDBR. #NM has the same priority. SDM 3A 7.9, Intel erratum
/-- As `rejectOpcode` without #NM, for UD0, UD1 and reserved fields. -/
/-- Feed the parser bytes, advancing the instruction pointer past each. `none` if the code
/-- Fetch what the parser wants, where it knows the length. -/
/-- Move RIP past the next byte. The answer has it, and the bytes fetched so far from its aligned 8
/-- No instruction that starts this way is longer: prefixes, 3 bytes of escape and opcode (5 with
/-- The length of invalid bytes is not defined, so fetching may go on and fault first. -/
/-- Up to 32 bytes in all may be fetched, and fault first. SDM 3A 7.9; Intel erratum SPR60. -/
/-- With AMD's address tags on, more segment prefixes may count. APM 2 2.5.2, AMD erratum 1453. -/
@[expose] public section
bytes, latest first. They are read at once, and the answer is `none` if those in `held` have
changed meanwhile. -/
changed. APM 2 7.6.1. -/
def dialectOf (r : Regs) : Sem Dialect := do
def fetch (allowed : List Byte → Option Instr → Bool) (seen : List Byte) (held : Bytes) :
def fetchAhead : (left : Nat) → Sem Unit
def longestLength (seen : List Byte) : Nat :=
def mayBePrefix (b : Byte) : Bool :=
def nextByte (held : Bytes) : Sem (Option (Byte × Bytes)) := do
def reject {α : Type} (seen : List Byte) : Sem α := do
def rejectAfter {α : Type} (seen : List Byte) : Parser Unit → Sem α
def rejectAny {α : Type} (seen : List Byte) : Sem α :=
def rejectOpcode {α : Type} : Sem α := do
def rejectWithin {α : Type} (mayOverrun : Bool) : (left : Nat) → Sem α
def tooLong {α : Type} : Sem α := do
def undefinedOpcode : Sem Unit := do
def within {α : Type} (allowed : Bool) (m : Sem α) : Sem α :=
end X86.Decode
GNR83. -/
module
namespace X86.Decode
open Sem
public import X86.Decode.Extent
public import X86.Sem.ControlFlow
public import X86.Syntax.Instr
VEX, EVEX or XOP), ModRM, SIB and two 4-byte constants. SDM 2A 2.1, APM 3 1.1, APX 3.1.2. -/
