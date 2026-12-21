-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config
public import X86.Machine.Prog
public import X86.Sem.Interleave

/-! From a linear address to memory requests. An access is translated to the physical address of
each byte, split into the pieces that are atomic, and issued piece by piece. Nothing here reads
or writes registers, so these computations may be interleaved. -/

@[expose] public section
namespace X86

/-- Which atomicity promise covers an access. SDM 3A 11.1.1, APM 2 7.3.2. -/
inductive Atomicity
  /-- Atomic inside an aligned 8 bytes. Intel also promises up to 8 bytes inside a cache line, and
  AMD, with AVX, 16 aligned bytes. -/
  | ordinary
  /-- As `ordinary`, for a vector move of 16 bytes or more that need not be aligned. -/
  | move
  /-- Atomic if 16 aligned bytes, on a processor with AVX. -/
  | alignedMove
  /-- Atomic inside an aligned 8 bytes. -/
  | nonTemporal
  /-- Atomic if aligned to its size, else two parts. SDM 2 and APM 3 MOVDIRI. -/
  | direct
  /-- A lane of a masked vector, for which nothing is promised. -/
  | lane
  /-- Only single bytes are atomic. -/
  | bytewise

/-- A vector move or non-temporal store. -/
def Atomicity.isMove : Atomicity → Bool
  | .move | .alignedMove | .nonTemporal => true
  | .ordinary | .direct | .lane | .bytewise => false

/-- All but `bytewise`, which may be cut between any bytes and land in any order. -/
def Atomicity.isSingle : Atomicity → Bool
  | .bytewise => false
  | _ => true

/-- The bytes at `loc` are those of an operand from byte `offset` on. -/
structure Piece where
  offset : Nat
  loc : Loc

inductive MoveSource (n : Nat)
  | value (v : Bits n)
  | memory (loc : Loc)

/-- One element of an instruction that stores several values. -/
structure DataMove (n : Nat) where
  src : MoveSource n
  dst : Loc

/-- Which accesses of a move may go ahead of older moves. -/
inductive MoveOrder
  /-- None. -/
  | inOrder
  /-- Its loads. -/
  | loadsFree
  /-- Its loads and stores. -/
  | free
  deriving DecidableEq

/-- One atomic access of the move numbered `move`. -/
structure MovePart where
  move : Nat
  isStore : Bool
  piece : Piece

namespace Physical
open Prog
variable {n : Nat}

/-! ## Translation -/

def translate (address : Bits 64) (acc : Access) : Prog PAddr := do
  let la := acc.width.wrap address
  match ← request (.translate la acc) with
  | .ok a => pure a
  | .pageFault cause => .exit (.raise (.pageFault la acc cause))
  | .unmodelled => .exit (.stuck .memory)

def translatePhysical (a : PAddr) (kind : AccessKind) : Prog PAddr := do
  match ← request (.translatePhysical a kind) with
  | .ok b => pure b
  | .pageFault cause => .exit (.raise (.pageFault 0#64 ⟨kind, .implicit, .b64⟩ cause))
  | .unmodelled => .exit (.stuck .memory)

def locateInPage (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  pure (List.range' (← translate la acc) size)

/-- An access in one page. The bytes after its first cache line may be translated on their own. -/
def locateLines (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  let first := lineBytes - la.toNat % lineBytes
  if size ≤ᵇ first then locateInPage la size acc
  else if ← shows .linesTranslatedApart then do
    let head ← locateInPage la first acc
    pure (head ++ (← locateInPage (la + Bits.ofNat 64 first) (size - first) acc))
  else locateInPage la size acc

/-- An access may translate its pages twice and use the second result. The first may have set
flags. -/
def retried (pages : Prog (List Loc)) : Prog (List Loc) := do
  let first ← pages
  if ← shows .pagesTranslatedTwice then pages else pure first

/-- Translate each page of an access, lowest first, except under `laterFaultFirst`, or under
`accessesReorder` for implicit and shadow-stack accesses. -/
def locate (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  let first := min size (pageBytes - la.toNat % pageBytes)
  if first == size then locateLines la size acc else do
    let starts := (List.range ((size - first - 1) / pageBytes + 1)).map (first + pageBytes * ·)
    let later := fun k => locateInPage (la + Bits.ofNat 64 k) (min pageBytes (size - k)) acc
    let system := acc.privilege == .implicit || acc.isShadow
    let d := if system then Choice.accessesReorder else .laterFaultFirst
    pure (← retried (parAll d (locateInPage la first acc :: starts.map later))).flatten

/-! ## Tearing -/

def within (block start size : Nat) : Bool := start % block + size ≤ᵇ block

/-- Whether `start` is a multiple of `size`, which divides 64. -/
def aligned (start size : Nat) : Bool := start % 64 % size == 0

/-- The choice under which an access tears, if any. -/
def tearing (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Option Choice :=
  let aligned16 := size == 16 && within 16 start size && cpu.has .avx
  match atomicity with
  | .ordinary =>
    if within 8 start size then none
    else if size ≤ᵇ 8 && within lineBytes start size then some .tearInLine
    else if aligned16 then some .tearAligned16 else some .tearUnpromised
  | .move => if aligned16 then some .tearAligned16 else some .tearUnpromised
  | .alignedMove => if aligned16 then none else some .tearUnpromised
  | .nonTemporal => if within 8 start size then none else some .tearUnpromised
  | .direct => if aligned start size then none else some .tearUnpromised
  | .lane | .bytewise => if size ≤ᵇ 1 then none else some .tearUnpromised

def tears (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Prog Bool :=
  match tearing cpu atomicity start size with
  | none => pure false
  | some d => shows d

def lineOffset (start : Nat) : Nat := start % lineBytes

/-- Cut at addresses that are multiples of 8, or under `d` everywhere. -/
def words (d : Choice) (skew : Nat) : Prog (Nat → Bool) := do
  let bytes ← shows d
  pure fun k => bytes || (skew + k) % 8 == 0

