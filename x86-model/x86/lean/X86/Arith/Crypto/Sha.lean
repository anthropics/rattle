-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Words
public import X86.Arith.Lanes
public import X86.Syntax.Simd

/-! SHA-1, SHA-256 and SHA-512, FIPS 180-4. -/

@[expose] public section
namespace X86.Insn

variable {w : Nat}

/-! SHA-1. The first word of a register is in the highest lane. -/

def Sha1Stage.mix (x y z : Bits 32) : Sha1Stage → Bits 32
  | .first => selectBits x y z
  | .third => majority x y z
  | .second | .fourth => x ^^^ y ^^^ z

def Sha1Stage.constant : Sha1Stage → Bits 32
  | .first => 0x5A827999#32
  | .second => 0x6ED9EBA1#32
  | .third => 0x8F1BBCDC#32
  | .fourth => 0xCA62C1D6#32

structure Sha1State where
  (a b c d e : Bits 32)

def Sha1.round (stage : Sha1Stage) (s : Sha1State) (word : Bits 32) : Sha1State :=
  { a := rotateLeft 5 s.a + stage.mix s.b s.c s.d + s.e + stage.constant + word
    b := s.a, c := rotateLeft 30 s.b, d := s.c, e := s.d }

/-- The variable `e` is already added to the first word. -/
def Sha1.fourRounds (stage : Sha1Stage) (abcd words : Bits 128) : Bits 128 :=
  let start : Sha1State := ⟨abcd.lane 32 3, abcd.lane 32 2, abcd.lane 32 1, abcd.lane 32 0, 0#32⟩
  let s := ([3, 2, 1, 0].map (words.lane 32)).foldl (Sha1.round stage) start
  Bits.ofList 128 [s.d, s.c, s.b, s.a]

/-- Add to the first word the `e` that four rounds from `abcd` leave. -/
def Sha1.addNextE (abcd words : Bits 128) : Bits 128 :=
  setLanes words [(3, words.lane 32 3 + rotateLeft 30 (abcd.lane 32 3))]

/-- `msg1` combines the words 16 and 14 places back; `msg2` brings in the word 3 places back. -/
def Sha1.schedule (old src : Bits 128) : ScheduleStep → Bits 128
