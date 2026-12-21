-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Matrix
public import X86.Msr.XsaveOffsets
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.MaskedMove

/-! AMX tiles. Writing a tile clears whatever lies outside its configured shape. Loads and stores
go row by row and can resume. No access is checked for alignment. SDM 1 19.1, SDM 2A 2.10,
ISE ch. 3. -/

@[expose] public section
namespace X86.Insn
open Sem
variable {α : Type}

/-- How a product reads the old result. -/
def TileProduct.control : TileProduct → Sem Mxcsr
  | .fp8 _ _ => do
    pure (if ← follows .tileSumKeepsDenormal then .initial else .flushing)
  | .int8 _ _ | .tdpbf16ps | .tdpfp16ps | .tcmmrlfp16ps | .tcmmimfp16ps => pure Mxcsr.flushing

/-- Tile data may be found disabled before or after the other checks. -/
def useTileData (checks : Sem Unit) : Sem Unit := do
  when (Bits.subsetOf tileDataOnly (← regs).xfd) (maybe checks)
  checkXfd tileDataOnly
  checks

def readTile (t : TReg) : Sem Tile := do return (← regs).tiles.tile.get t

def setTiles (f : Tiles → Tiles) : Sem Unit := modifyRegs fun r => { r with tiles := f r.tiles }

/-- Replace the rows from `first` on with `rows` and then zeros. -/
def writeRows (t : TReg) (first : Nat) (rows : List (Bits 512)) : Sem Unit := do
  let old := (← readTile t).row
  setTiles fun s => s.withRows t (Table.ofFn fun i =>
    if i.toNat <ᵇ first then old.get i else rows.getD (i.toNat - first) 0#512)

def setStartRow (i : Nat) : Sem Unit := setTiles fun s => { s with startRow := Bits.ofNat 8 i }

def TileAddress.row (a : TileAddress) (i : Nat) : Sem Address := do
  let stride := (AddrOrigin.regs none a.stride).value (← regs)
  pure ⟨a.seg, .regs a.base none, a.disp + Bits.ofNat 64 i * stride, a.addressSize⟩

def loadBytes (a : Address) (bytes : Nat) : Sem (Bits 512) := do
  pure ((← loadLinear .bytewise (← linearPart a 0 bytes .read) (8 * bytes)).zext 512)

def storeBytes (a : Address) (bytes : Nat) (x : Bits 512) : Sem Unit := do
  storeLinear .bytewise .plain (← linearPart a 0 bytes .write) (x.zext (8 * bytes))

/-- Stop before row `next`, for a fault or an interrupt. -/
def suspendAt (next : Nat) (leftover : Sem Unit) (fault : Option Exception) : Sem Unit := do
  setStartRow next
  match fault with
  | some e => do
    commitProgress
    leftover
    raise e
  | none => suspendInstruction

/-- `prepare` the remaining rows, or some of them, and `finish` those before the first fault,
