















      ⟨x.lane 8 (48 + t.number.toNat), x.lane 16 (8 + t.number.toNat), (s.tile.get t).row⟩ }
    (List.range 8).all fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).fits
    (t.rowCount == 0#8) == (t.rowBytes == 0#16)
    tile := Table.ofFn fun t =>
  ((Bits.zext 512 (s.startRow ++ s.palette)).splice 128 widths).splice 384 heights
  (t.row.get (Bits.ofNat 4 row)).lane 32 column
  /-- Where an interrupted load or store resumes. -/
  /-- Zero when tiles are not configured. -/
  Bits.ule t.rowCount 16#8 && Bits.ule t.rowBytes 64#16 &&
  deriving DecidableEq, Hashable
  let heights := Bits.ofLanes 64 8 fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).rowCount
  let s := Tiles.initial.withConfig x
  let widths := Bits.ofLanes 128 16 fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).rowBytes
  number : Bits 3
  palette : Bits 8
  row : Table (Bits 4) (Bits 512)
  rowBytes : Bits 16
  rowCount : Bits 8
  s.palette == 1#8 && s.config == x &&
  startRow : Bits 8
  tile : Table TReg Tile
  { palette := 0#8, startRow := 0#8, tile := Table.const ⟨0#8, 0#16, Table.const 0#512⟩ }
  { palette := x.lane 8 0, startRow := x.lane 8 1
  { s with tile := s.tile.set t { s.tile.get t with row := rows } }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! AMX tiles: eight matrices of up to 16 rows of 64 bytes. SDM 1 ch. 19. -/
/-- A tile register. -/
/-- Configured, with rows of whole 32-bit elements. -/
/-- The configuration as it is laid out in memory. SDM 2A LDTILECFG. -/
/-- Whether `x` is a valid configuration for palette 1, the only one with tiles. -/
@[expose] public section
def Tile.columns (t : Tile) : Nat := t.rowBytes.toNat / 4
def Tile.element (t : Tile) (row column : Nat) : Bits 32 :=
def Tile.fits (t : Tile) : Bool :=
def Tile.usable (t : Tile) : Bool := t.rowCount != 0#8 && t.rowBytes.toNat % 4 == 0
def Tiles.config (s : Tiles) : Bits 512 :=
def Tiles.configures (x : Bits 512) : Bool :=
def Tiles.initial : Tiles :=
def Tiles.withConfig (s : Tiles) (x : Bits 512) : Tiles :=
def Tiles.withRows (s : Tiles) (t : TReg) (rows : Table (Bits 4) (Bits 512)) : Tiles :=
end X86
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Table
structure Tile where
structure Tiles where
structure TReg where
