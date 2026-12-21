-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! The area for restartable sequences. -/

@[expose] public section
namespace X86.User.Linux

/-- The part of the area that Linux uses. -/
abbrev rseqAreaBytes : Nat := 32

/-- The processor's number twice, then its node and the thread's concurrency number at byte 20. -/
def writeRseqArea (area : U64) (first second node own : Nat) : M Unit :=
  forM (fun x => store (area + x.1) (Bits.ofNat 32 x.2).toBytes)
    [(0#64, first), (4#64, second), (20#64, node), (24#64, own)]

/-- In an area over 32 bytes, later Linux checks the numbers and may clear bytes 28 to 31. -/
def isLongRseq (len : Bits 32) : Bool := rseqAreaBytes <ᵇ len.toNat

def noteLongRseq (i : Nat) (area : U64) (len : Bits 32) : M Unit :=
  when (isLongRseq len) do
    let left ← pinRead area rseqAreaBytes
    modifyState (updateTask i fun t => { t with rseqBytes := left })

/-- Linux first clears `rseq_cs` (bytes 8 to 15). It has at most 1024 nodes (`NODES_SHIFT`). -/
def updateRseqCpu (i : Nat) (x : State) (area : U64) (len : Bits 32) : M Unit := do
  let number ← choose (.cpu x.boot.maxCpu)
  let node ← choose (.upTo 1023)
  let own ← choose (.cpu x.boot.maxCpu)
  store (area + 8#64) (Bits.toBytes 0#64)
  writeRseqArea area number number node own
  noteLongRseq i area len

/-- A long area must be as Linux left it. In a short one, `rseq_cs` and the flags (bytes 8 to 19)
must be zero: no sequence is under way. Linux stores only zeros there, so other threads may read
them. -/
def pinRseqArea (i : Nat) (area : U64) (len : Bits 32) : M Unit := do
  pin area 8
  pin (area + 20#64) 8
  if isLongRseq len then demand ((← pinRead area rseqAreaBytes) == ((← get).task i).rseqBytes)
  else demand (Bits.ofBytes 96 (← pinRead (area + 8#64) 12) == 0#96)

