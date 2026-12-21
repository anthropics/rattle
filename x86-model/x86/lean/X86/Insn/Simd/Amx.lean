
















        pure (DataMove.mk (.value (value i)) (← locateRun (← dst.row i) 0 t.rowBytes.toNat .write)))
      (fun _ => storeRows)
      (fun i => do
      -- AVX-512 state is checked with the tile, so not by `Instr.unit`.
      fun _ => pure ()
      fun i => do storeBytes (← dst.row i) t.rowBytes.toNat (value i)
      requireSimd .evex
      udIf (!t.usable)
      when (← regs).cr0.ts (maybe (raise .deviceNotAvailable))
    (leftover : Nat → Sem Unit) : Sem Unit := do
    commitProgress
    forRows t
    forRows t (fun i => do loadBytes (← src.row i) t.rowBytes.toNat) (writeRows dst)
    gpIf (!configures && x.lane 8 0 != 0#8)
    if i.toNat <ᵇ first then old.get i else rows.getD (i.toNat - first) 0#512)
    leftover
    let a ← readTile left
    let b ← readTile right
    let configures := Tiles.configures x
    let old ← readTile dst
    let repeated := dst == left || dst == right || left == right
    let t ← readTile dst
    let t ← readTile src
    let t ← readTile src
    let value := fun i => t.row.get (Bits.ofNat 4 i)
    let waits ← showsIf .gatherDefersFault (next != start)
    let x ← loadBytes src 64
    pure (if ← follows .tileSumKeepsDenormal then .initial else .flushing)
    raise e
    setStartRow 0
    setStartRow 0
    setStartRow 0
    setTiles fun _ => if configures then Tiles.initial.withConfig x else Tiles.initial
    suspendAt next (leftover next) (if waits then none else firstFault results)
    useTileData (udIf ((← readTile dst).rowCount == 0#8))
    useTileData (udIf (repeated || !multipliable old a b))
    useTileData do
    writeRows dst 0 ((List.range old.rowCount.toNat).map (product.row (← product.control) old a b))
    writeRows dst 0 []
    writeVec .evex dst (conversion.row t ((← row.read).field 0 4))
  checks
  checkXfd tileDataOnly
  finish start ready
  if next == rows then setStartRow 0 else do
  let next := start + ready.length
  let old := (← readTile t).row
  let postponed ← anyUpTo (if stops then rows - start - 1 else 0)
  let ready := (results.takeWhile (·.2.isRight)).filterMap (·.2.getRight?)
  let results ← attemptLanes .loadsReorder prepare (List.range' start (rows - start - postponed))
  let rows := t.rowCount.toNat
  let start := (← regs).tiles.startRow.toNat
  let stops ← showsIf .tileStopsForInterrupt (start + 1 <ᵇ rows)
  let stride := (AddrOrigin.regs none a.stride).value (← regs)
  match fault with
  pure ((← loadLinear .bytewise (← linearPart a 0 bytes .read) (8 * bytes)).zext 512)
  pure ⟨a.seg, .regs a.base none, a.disp + Bits.ofNat 64 i * stride, a.addressSize⟩
  setStartRow next
  setTiles fun s => s.withRows t (Table.ofFn fun i =>
  storeLinear .bytewise .plain (← linearPart a 0 bytes .write) (x.zext (8 * bytes))
  transfer .ordinary .plain (if ← shows .storesReorder then .free else .inOrder) moves
  useTileData (udIf (!t.usable || rows ≤ᵇ start))
  when (Bits.subsetOf tileDataOnly (← regs).xfd) (maybe checks)
  | .fp8 _ _ => do
  | .int8 _ _ | .tdpbf16ps | .tdpfp16ps | .tcmmrlfp16ps | .tcmmimfp16ps => pure Mxcsr.flushing
  | .ldtilecfg src => do
  | .multiplyAdd product dst left right => do  -- TDPBSSD TCMMRLFP16PS and so on
  | .rowToVector conversion dst src row => do  -- TILEMOVROW TCVTROW
  | .sttilecfg dst => do storeBytes dst 64 (← regs).tiles.config
  | .tileloadd _ dst src => do
  | .tilerelease => setTiles fun _ => Tiles.initial
  | .tilestored dst src => do
  | .tilezero dst => do
  | none => suspendInstruction
  | some e => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! AMX tiles. Writing a tile clears whatever lies outside its configured shape. Loads and stores
/-- `prepare` the remaining rows, or some of them, and `finish` those before the first fault,
/-- How a product reads the old result. -/
/-- Replace the rows from `first` on with `rows` and then zeros. -/
/-- Stop before row `next`, for a fault or an interrupt. -/
/-- Tile data may be found disabled before or after the other checks. -/
@[expose] public section
def Amx.run : Amx → Sem Unit
def forRows (t : Tile) (prepare : Nat → Sem α) (finish : Nat → List α → Sem Unit)
def loadBytes (a : Address) (bytes : Nat) : Sem (Bits 512) := do
def readTile (t : TReg) : Sem Tile := do return (← regs).tiles.tile.get t
def setStartRow (i : Nat) : Sem Unit := setTiles fun s => { s with startRow := Bits.ofNat 8 i }
def setTiles (f : Tiles → Tiles) : Sem Unit := modifyRegs fun r => { r with tiles := f r.tiles }
def storeBytes (a : Address) (bytes : Nat) (x : Bits 512) : Sem Unit := do
def storeRows (moves : List (DataMove 512)) : Sem Unit := do
def suspendAt (next : Nat) (leftover : Sem Unit) (fault : Option Exception) : Sem Unit := do
def TileAddress.row (a : TileAddress) (i : Nat) : Sem Address := do
def TileProduct.control : TileProduct → Sem Mxcsr
def useTileData (checks : Sem Unit) : Sem Unit := do
def writeRows (t : TReg) (first : Nat) (rows : List (Bits 512)) : Sem Unit := do
end X86.Insn
go row by row and can resume. No access is checked for alignment. SDM 1 19.1, SDM 2A 2.10,
ISE ch. 3. -/
module
namespace X86.Insn
open Sem
public import X86.Arith.Matrix
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.MaskedMove
public import X86.Msr.XsaveOffsets
row. -/
variable {α : Type}
which after some progress may wait for the next attempt. `leftover` may do part of the faulting
