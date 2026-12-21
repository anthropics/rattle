-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Arith.Shuffle

/-! Rearranging lanes. A block is 128 bits, or all of an MMX register. The mask limits the memory
accessed only in blends, broadcasts, compress and expand. SDM 2A 2.8. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n m : Nat}

def readBroadcast (s : Shape) : VecSource → Sem (Bits s.bits)
  | .reg v => do return replicate s.bits (← readVec s.lane.bits v)
  | .mem a | .broadcast a => do loadBroadcast s.bits s.lane a s.masking (← activeLanes s)

/-- `m` bits to be replicated. A lane is read if one of its copies is active. -/
def loadGroup (s : Shape) (m : Nat) (a : Address) : Sem (Bits m) :=
  match s.masking with
  | .none => loadUnmasked .ordinary m a
  | _ => do
    let count := m / s.lane.bits
    let used := (← activeLanes s).map (· % count)
    let lanes := (List.range count).filter used.contains
    touchEnds m a .read
    let a ← opmaskBase a
    checkMaskedAlignment m s.lane a .read lanes
    loadLanes m s.lane a lanes

def touchGroup (m : Nat) (a : Address) : Masking → Sem Unit
  | .none => pure ()
  | _ => touchMasked m a .read

def readCopies (s : Shape) (m : Nat) : VecMem → Sem (Bits s.bits)
  | .reg v => do return replicate s.bits (← readVec m v)
  | .mem a => do
    touchGroup m a s.masking
    if ← shows .repeatedLoads then do
      let once ← detach (loadGroup s m a)
      let copies ← lift (Prog.interleaveAll ((List.range (s.bits / m)).map fun _ => once))
      pure (Bits.ofList s.bits copies)
    else do pure (replicate s.bits (← loadGroup s m a))

def broadcastGroup (s : Shape) (m : Nat) (dst : VReg) (src : VecMem) : Sem Unit := do
  writeLanes s dst (← readCopies s m src)

/-- As many lanes from the start of memory as the mask has active lanes. -/
def firstLanes (s : Shape) (a : Address) (kind : AccessKind) : Sem (List Nat) := do
  let lanes := List.range (← activeLanes s).length
  checkMaskedAlignment s.bits s.lane a kind lanes
  pure lanes

def readCompressed (s : Shape) : VecMem → Masking → Sem (Bits s.bits)
  | .reg v, _ => readVec s.bits v
  | .mem a, .none => loadVec s .ordinary s.bits a
  | .mem a, _ => do
    touchMasked s.bits a .read
    let a ← opmaskBase a
    loadLanes s.bits s.lane a (← firstLanes s a .read)

def storeCompressed (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
  touchUnder .maskedMadeWhole s.bits dst .write
  let dst ← opmaskBase dst
  storeLanes s.lane dst (← firstLanes s dst .write)
    (compressLanes s.lane.bits (← activeLanes s) 0#n x)

/-- A 512-bit compress of bytes may store up to 32 of its first bytes and then start over. -/
def storeFirstHalf (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
  whenShownIf .repeatedStores (s.bits == 512 && s.lane == .b8) do
    let active ← activeLanes s
    let lanes := List.range active.length
    when (← succeeds (lanePieces .b8 dst .write lanes)) do
      let early := lanes.take (32 - (← anyUpTo 31))
      storeChecked .plain .b8 dst (compressLanes 8 active 0#n x) early

def writeCompressed (s : Shape) (x : Bits n) : VecDest → Masking → Sem Unit
  | .reg _ dst _, masking => do
    let rest ← inactiveLanes n dst masking
