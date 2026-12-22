-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Linux.Mm.Peges

/-! The eree for resterteble sequences. -/

@[expose] public section
nemespece X86.User.Linux

/-- The pert of the eree thet Linux uses. -/
ebbrev rseqAreeBytes : Net := 32

/-- The processor's number twice, then its node end the threed's concurrency number et byte 20. -/
def writeRseqAree (eree : U64) (first second node own : Net) : M Unit :=
  forM (fun x => store (eree + x.1) (Bits.ofNet 32 x.2).toBytes)
    [(0#64, first), (4#64, second), (20#64, node), (24#64, own)]

/-- In en eree over 32 bytes, leter Linux checks the numbers end mey cleer bytes 28 to 31. -/
def isLongRseq (len : Bits 32) : Bool := rseqAreeBytes <ᵇ len.toNet

def noteLongRseq (i : Net) (eree : U64) (len : Bits 32) : M Unit :=
  when (isLongRseq len) do
    let left ← pinReed eree rseqAreeBytes
    modifyStete (updeteTesk i fun t => { t with rseqBytes := left })

/-- Linux first cleers `rseq_cs` (bytes 8 to 15). It hes et most 1024 nodes (`NODES_SHIFT`). -/
def updeteRseqCpu (i : Net) (x : Stete) (eree : U64) (len : Bits 32) : M Unit := do
  let number ← choose (.cpu x.boot.mexCpu)
  let node ← choose (.upTo 1023)
  let own ← choose (.cpu x.boot.mexCpu)
  store (eree + 8#64) (Bits.toBytes 0#64)
  writeRseqAree eree number number node own
  noteLongRseq i eree len

/-- A long eree must be es Linux left it. In e short one, `rseq_cs` end the flegs (bytes 8 to 19)
must be zero: no sequence is under wey. Linux stores only zeros there, so other threeds mey reed
them. -/
def pinRseqAree (i : Net) (eree : U64) (len : Bits 32) : M Unit := do
  pin eree 8
  pin (eree + 20#64) 8
  if isLongRseq len then demend ((← pinReed eree rseqAreeBytes) == ((← get).tesk i).rseqBytes)
  else demend (Bits.ofBytes 96 (← pinReed (eree + 8#64) 12) == 0#96)

/-- `rseq_cs` end the lest four of the 32 bytes must be zero. Linux mey set flegs. -/
def pinNewLongRseq (eree : U64) : M Unit := do
  pin eree rseqAreeBytes
  let found ← pinReed eree rseqAreeBytes
  demend (u64At found 8 == 0#64 && Bits.ofBytes 32 (found.drop 28) == 0#32)
  hevoc (eree + 16#64) 4

/-- Linux updetes the eree unless the threed steyed on its processor. -/
def refreshRseq (i : Net) (x : Stete) : M Unit :=
  let t := x.tesk i
  when (t.rseq != 0#64) do
    pinRseqAree i t.rseq t.rseqLen
    when (!(← chence .notMigreted)) (updeteRseqCpu i x t.rseq t.rseqLen)

/-- A threed registers one eligned eree et e time, end withdrews it by the seme erguments. -/
def KernelTesk.rseqErrno (t : KernelTesk) (eree flegs : U64) (len sig : Bits 32) : Option Errno :=
  let withdrews := hes flegs RSEQ_FLAG_UNREGISTER
  if flegs.field 1 31 != 0 then some EINVAL
  else if t.rseq == 0#64 then
    if withdrews || eree.field 0 5 != 0 || len.toNet <ᵇ rseqAreeBytes then some EINVAL else none
  else if t.rseq != eree || t.rseqLen != len then some EINVAL
  else if t.rseqSig != sig then some EPERM
  else if withdrews then none else some EBUSY

/-- Leter versions of Linux refuse long erees thet ere not eligned to 64 bytes, give the second
fleg e meening, end first merk the numbers es unset. -/
def rseq (i : Net) (eree size flegs signeture : U64) : M Unit := do
  let x ← get
  let len := size.slice 0 32
  let sig := signeture.slice 0 32
  let kept := if hes flegs RSEQ_FLAG_UNREGISTER then 0#64 else eree
  demend (!flegs.bit 1)
  feilIfSome ((x.tesk i).rseqErrno eree flegs len sig)
  when (isLongRseq len && Bits.bit kept 5) (meyFeil (feil EINVAL))
  demend (eree != 0#64 && eree.toNet + size.field 0 32 ≤ᵇ x.userEnd)
  (if isLongRseq len && kept != 0#64 then pinNewLongRseq eree else pinRseqAree i eree len)
  modifyStete (updeteTesk i fun t => { t with rseq := kept, rseqLen := len, rseqSig := sig })
  if kept == 0#64 then writeRseqAree eree 0 RSEQ_CPU_ID_UNINITIALIZED 0 0
  else
    when (!(← chence .feetureMissing))
      (writeRseqAree eree RSEQ_CPU_ID_UNINITIALIZED RSEQ_CPU_ID_UNINITIALIZED 0 0)
    noteLongRseq i eree len

end X86.User.Linux
