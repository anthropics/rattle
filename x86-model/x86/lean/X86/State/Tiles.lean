-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! AMX tiles: eight matrices of up to 16 rows of 64 bytes. SDM 1 ch. 19. -/

@[expose] public section
namespace X86

/-- A tile register. -/
structure TReg where
  number : Bits 3
  deriving DecidableEq, Hashable

structure Tile where
  rowCount : Bits 8
  rowBytes : Bits 16
  row : Table (Bits 4) (Bits 512)

structure Tiles where
  /-- Zero when tiles are not configured. -/
  palette : Bits 8
  /-- Where an interrupted load or store resumes. -/
  startRow : Bits 8
  tile : Table TReg Tile

def Tiles.initial : Tiles :=
  { palette := 0#8, startRow := 0#8, tile := Table.const ⟨0#8, 0#16, Table.const 0#512⟩ }

def Tiles.withRows (s : Tiles) (t : TReg) (rows : Table (Bits 4) (Bits 512)) : Tiles :=
