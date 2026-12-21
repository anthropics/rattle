
























  (old new : Byte)
  addr : PAddr
  Bits.zext 64 (Bits.zext width.size.bits x)
  bytes.foldl (fun b x => if a == x.1 then x.2 else b) b
  bytes.foldl (fun t x => t.set x.1 x.2) t
  la >>> (width - 1) == 0#64 || ~~~la >>> (width - 1) == 0#64
  loc.zipIdx.map fun x => ⟨x.1, old.lane 8 x.2, new.lane 8 x.2⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Addresses, and values laid out in memory. -/
/-- A value as wide as a location. -/
/-- Bits `width - 1` to 63 are all equal, as in a linear address of `width` bits. -/
/-- Bytes with their addresses. -/
/-- One byte of a read-modify-write. -/
/-- The address of each byte of an access. Data accesses list the lowest byte first. -/
/-- The byte at `a` after writing `bytes` over `b`. -/
/-- The size of a cache line. -/
@[expose] public section
abbrev Bytes := List (PAddr × Byte)
abbrev canonicalAt (width : Nat) (la : Bits 64) : Bool :=
abbrev Contents := Table PAddr Byte
abbrev lineBytes : Nat := 64
abbrev Loc := List PAddr
abbrev Loc.Value (loc : Loc) := Bits (8 * loc.length)
abbrev PAddr := Nat
abbrev pageBytes : Nat := 4096
def byteAfter (a : PAddr) (b : Byte) (bytes : Bytes) : Byte :=
def Bytes.loc (bytes : Bytes) : Loc := bytes.map (·.1)
def Contents.holds (t : Contents) (bytes : Bytes) : Bool := bytes.all fun x => t.get x.1 == x.2
def Contents.read (t : Contents) (n : Nat) (loc : Loc) : Bits n := Bits.ofBytes n (loc.map t.get)
def Contents.write (t : Contents) (bytes : Bytes) : Contents :=
def Loc.change (loc : Loc) (old new : Bits n) : List ByteUpdate :=
def Loc.place (loc : Loc) (v : Bits n) : Bytes := loc.zipIdx.map fun x => (x.1, v.lane 8 x.2)
def newBytes (changes : List ByteUpdate) : Bytes := changes.map fun c => (c.addr, c.new)
def oldBytes (changes : List ByteUpdate) : Bytes := changes.map fun c => (c.addr, c.old)
def overlap (l m : Loc) : Bool := l.any (m.contains ·)
def Size32Up.wrap (width : Size32Up) (x : Bits 64) : Bits 64 :=
end X86
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Size
public import X86.Base.Table
structure ByteUpdate where
variable {n : Nat}
