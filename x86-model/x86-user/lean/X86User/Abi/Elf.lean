-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86User.Abi.ElfNumbers
public import X86User.Abi.Limits

/-! Executable files, as Linux loads them. -/

@[expose] public section
namespace X86.User

structure File where
  size : Nat
  byte : Nat → Byte

def File.ofList (bytes : List Byte) : File := ⟨bytes.length, fun i => bytes.getD i 0#8⟩

/-- Zero past the end. -/
def File.get (f : File) (i : Nat) : Byte := if i <ᵇ f.size then f.byte i else 0#8

def File.bytes (f : File) (offset len : Nat) : List Byte := (List.range' offset len).map f.get

/-- The little-endian number in `len` bytes, at most eight. -/
def File.uint (f : File) (offset len : Nat) : Nat := (Bits.ofBytes 64 (f.bytes offset len)).toNat

/-- `fileSize` bytes of the file from `offset`, then zeros up to `memSize`. -/
structure Elf.Segment where
  addr : Nat
  memSize : Nat
  offset : Nat
  fileSize : Nat
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq

/-- Whether addresses are final (ET_EXEC) or relative to a page the kernel picks (ET_DYN). -/
inductive Elf.Kind
  | exec
  | dyn
  deriving DecidableEq

structure Elf where
  kind : Elf.Kind
  entry : Nat
  /-- What stays mapped (`mappings`), in address order, sharing no page. -/
  segments : List Elf.Segment
  /-- Segments of no size, but for the first. They count when Linux looks for room. -/
  emptySegments : List Elf.Segment
  /-- What the segments, empty ones too, ask of the address of the first one. -/
  alignments : List Nat
  /-- Where the last segment with the program headers puts them; zero if there is none. -/
  phdr : Nat
  phnum : Nat
  executableStack : Bool
  /-- The path of the program that runs first and links this one. -/
  interpreter : Option (List Byte)
  deriving DecidableEq

namespace Elf

/-- The start of the first page. -/
def Segment.pageStart (s : Segment) : Nat := s.addr / pageBytes * pageBytes

/-- The end of the last page. -/
def Segment.pageEnd (s : Segment) : Nat :=
  (s.addr + s.memSize + pageBytes - 1) / pageBytes * pageBytes

def Segment.contains (s : Segment) (a : Nat) : Bool := s.pageStart ≤ᵇ a && a <ᵇ s.pageEnd

/-- The byte at a covered address. Whole pages of the file are mapped, so the segment's neighbours
in the file show around it, except that zeros, if there are any, run to the end of the page. -/
def Segment.byte (s : Segment) (f : File) (a : Nat) : Byte :=
  let zeroed := s.fileSize <ᵇ s.memSize && s.addr + s.fileSize ≤ᵇ a
  if s.fileSize == 0 || zeroed then 0#8 else f.get (s.offset + a - s.addr)

def start (e : Elf) : Nat := (e.segments.map (·.pageStart)).headD 0

def stop (e : Elf) : Nat := e.segments.foldl (fun a g => max a g.pageEnd) 0

/-- The bytes from the lowest segment to the highest, empty ones too. -/
def totalSize (e : Elf) : Nat :=
  e.emptySegments.foldl (fun a g => max a g.pageEnd) e.stop
    - e.emptySegments.foldl (fun a g => min a g.pageStart) e.start

/-- The largest alignment asked for. Only powers of two from a page up count. -/
def maxAlignment (e : Elf) : Nat :=
  (e.alignments.filter fun a => 2 ^ 63 % a == 0 && a % pageBytes == 0).foldl max pageBytes

/-- The bytes below a base that a movable file needs, so that it never lands below its own
addresses. -/
def needs (e : Elf) : Nat := e.start + e.totalSize + e.maxAlignment + hugePage

/-- Movable files and the vDSO fit below the lowest `mmap_base`. A fixed file, with these above it,
ends no higher than a movable one can. -/
def fitsWith (e : Elf) (interpreter : Nat) : Bool :=
  let more := interpreter + vdsoRoom
  (if e.kind == .dyn then e.needs else 0) + more + maxShift ≤ᵇ taskSize / 6
    && e.stop + more ≤ᵇ taskSize / 6 * 5

/-- The movable interpreter `i` finds room from its own addresses up. A fixed program leaves it
below itself, or between itself and the lowest `mmap_base`. -/
def leavesRoom (e i : Elf) : Bool :=
  e.kind == .dyn || i.start == 0 || i.needs ≤ᵇ e.start
    || e.stop + i.needs + maxShift ≤ᵇ taskSize / 6 + i.start

/-! ## Parsing -/

structure ProgramHeader where
  type : Nat
  alignment : Nat
  segment : Segment

abbrev phentsize : Nat := 56

/-- What may be written may be read. -/
def ProgramHeader.parse (f : File) (offset : Nat) : ProgramHeader where
  type := f.uint offset 4
  alignment := f.uint (offset + 48) 8
  segment :=
    { addr := f.uint (offset + 16) 8
      memSize := f.uint (offset + 40) 8
      offset := f.uint (offset + 8) 8
      fileSize := f.uint (offset + 32) 8
      readable := (f.get (offset + 4)).bit 2 || (f.get (offset + 4)).bit 1
      writable := (f.get (offset + 4)).bit 1
      executable := (f.get (offset + 4)).bit 0 }

def ProgramHeader.isLoad (h : ProgramHeader) : Bool := h.type == PT_LOAD
def ProgramHeader.isInterpreter (h : ProgramHeader) : Bool := h.type == PT_INTERP
def ProgramHeader.isStack (h : ProgramHeader) : Bool := h.type == PT_GNU_STACK

/-- It asks for a power of two above a page. -/
def ProgramHeader.isAligned (h : ProgramHeader) : Bool :=
  2 ^ 63 % h.alignment == 0 && pageBytes <ᵇ h.alignment

/-- The magic number, 64-bit, little-endian, x86-64. -/
def isElf (f : File) : Bool :=
  64 ≤ᵇ f.size && f.uint 0 6 == 0x0102464C457F && f.uint 18 2 == EM_X86_64

def Kind.parse (f : File) : Option Kind :=
  if f.uint 16 2 == ET_EXEC then some .exec
  else if f.uint 16 2 == ET_DYN then some .dyn else none

def phoff (f : File) : Nat := f.uint 32 8

/-- The program headers, at most 64 KiB of them. -/
def programHeaders (f : File) : Option (List ProgramHeader) :=
  let count := f.uint 56 2
  let size := count * phentsize
  if f.uint 54 2 == phentsize && size ≤ᵇ 2 ^ 16 && phoff f + size ≤ᵇ f.size then
    some ((List.range count).map fun i => ProgramHeader.parse f (phoff f + i * phentsize))
  else none

def Kind.lowest : Kind → Nat
  | .exec => pageBytes
  | .dyn => 0

def Segment.inFile (s : Segment) (f : File) : Bool := s.offset + s.fileSize ≤ᵇ f.size

/-- Offset and address agree within a page. -/
def Segment.valid (s : Segment) (f : File) : Bool :=
