































































        alignments := all.map (·.alignment)
        emptySegments := ((all.drop 1).map (·.segment)).filter (·.isEmpty)
        entry := entry
        executableStack := (headers.reverse.find? ProgramHeader.isStack).any (·.segment.executable)
        interpreter := interpreter.map (·.segment.path f) }
        phdr := (segments.reverse.findSome? (·.addrOfOffset (phoff f))).getD 0
        phnum := headers.length
        segments := mappings segments
      && (heapApart || all.all fun h => segments.any (h.segment.pageEnd ≤ᵇ ·.pageEnd)) then
      && (mappings segments).any (entry <ᵇ ·.pageEnd)
      && firstSegmentOk heapApart aligned segments && interpreter.all (·.segment.isPath f)
      && tag DT_STRTAB + tag DT_STRSZ <ᵇ f.size then
      addr := limit, memSize := s.addr + s.memSize - limit
      executable := (f.get (offset + 4)).bit 0 }
      fileSize := f.uint (offset + 32) 8
      memSize := f.uint (offset + 40) 8
      offset := f.uint (offset + 8) 8
      offset := s.offset + limit - s.addr, fileSize := s.addr + s.fileSize - limit }
      readable := (f.get (offset + 4)).bit 2 || (f.get (offset + 4)).bit 1
      writable := (f.get (offset + 4)).bit 1
      { kind := kind
    && (!searched || ((s.addr % pageBytes == 0 || aligned) && rest.all (s.pageStart ≤ᵇ ·.addr)))
    && e.stop + more ≤ᵇ taskSize / 6 * 5
    && f.get s.offset != 0#8 && f.get (s.offset + s.fileSize - 1) == 0#8
    (((programHeaders f).map pages).bind (ofHeaders f kind)).filter (·.fitsWith 0) else none
    ((List.range (s.fileSize / 16)).map pair).takeWhile (·.1 != DT_NULL)
    ((programHeaders f).bind (ofHeaders f kind)).filter (·.fitsWith 0) else none
    (headers.filter ProgramHeader.isLoad).map fun h => { h with segment := h.segment.widened }
    (List.range count).map fun k => symbol (tag DT_SYMTAB + 24 * k)
    - e.emptySegments.foldl (fun a g => min a g.pageStart) e.start
    addr := s.addr - more, memSize := s.memSize + more
    let pair := fun k => (f.uint (s.offset + 16 * k) 8, f.uint (s.offset + 16 * k + 8) 8)
    offset := s.offset - more, fileSize := s.fileSize + more }
    some
    some ((List.range count).map fun i => ProgramHeader.parse f (phoff f + i * phentsize))
    { addr := f.uint (offset + 16) 8
    { s with
    || e.stop + i.needs + maxShift ≤ᵇ taskSize / 6 + i.start
  (((programHeaders f).bind (·.find? ProgramHeader.isLoad)).map (·.segment.addr)).getD 0
  ((found.map (·.segment)).filter fun s => s.inFile f && s.addr == s.offset).toList.flatMap fun s =>
  (e.alignments.filter fun a => 2 ^ 63 % a == 0 && a % pageBytes == 0).foldl max pageBytes
  (f.bytes s.offset s.fileSize).takeWhile (· != 0#8)
  (firstAddr f - inside + pageBytes - 1) / pageBytes * pageBytes - e.start
  (if e.kind == .dyn then e.needs else 0) + more + maxShift ≤ᵇ taskSize / 6
  (old.map (·.below s.pageStart) ++ s.parts ++ old.map (·.above s.pageEnd)).filter (·.memSize != 0)
  (s.addr + s.memSize + pageBytes - 1) / pageBytes * pageBytes
  /-- Segments of no size, but for the first. They count when Linux looks for room. -/
  /-- The path of the program that runs first and links this one. -/
  /-- What stays mapped (`mappings`), in address order, sharing no page. -/
  /-- What the segments, empty ones too, ask of the address of the first one. -/
  /-- Where the last segment with the program headers puts them; zero if there is none. -/
  2 ^ 63 % h.alignment == 0 && pageBytes <ᵇ h.alignment
  64 ≤ᵇ f.size && f.uint 0 6 == 0x0102464C457F && f.uint 18 2 == EM_X86_64
  addr : Nat
  alignment : Nat
  alignment := f.uint (offset + 48) 8
  alignments : List Nat
  base : Nat
  byte : Nat → Byte
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  e.emptySegments.foldl (fun a g => max a g.pageEnd) e.stop
  e.kind == .dyn || i.start == 0 || i.needs ≤ᵇ e.start
  elf : Elf
  else
  else []
  else [file, ⟨zeros, s.pageEnd - zeros, 0, 0, true, true, s.executable⟩]
  else if f.uint 16 2 == ET_DYN then some .dyn else none
  else none
  else none
  else none
  else { s with memSize := limit - s.addr, fileSize := min s.fileSize (limit - s.addr) }
  emptySegments : List Elf.Segment
  entry : Nat
  executable : Bool
  executableStack : Bool
  file : File
  fileSize : Nat
  i.base ≤ᵇ a && i.elf.segments.any (·.contains (a - i.base))
  if f.uint 16 2 == ET_EXEC then some .exec
  if f.uint 54 2 == phentsize && size ≤ᵇ 2 ^ 16 && phoff f + size ≤ᵇ f.size then
  if isElf f && tag DT_HASH + 8 ≤ᵇ f.size && tag DT_SYMTAB + 24 * count ≤ᵇ f.size
  if isElf f then (Kind.parse f).bind fun kind =>
  if isElf f then (Kind.parse f).bind fun kind =>
  if limit ≤ᵇ s.addr then s
  if loads.all (·.segment.valid f) && ordered kind.lowest (mappings segments)
  if s.fileSize == 0 || zeroed then 0#8 else f.get (s.offset + a - s.addr)
  if s.offset ≤ᵇ offset && offset <ᵇ s.offset + s.fileSize then some (s.addr + offset - s.offset)
  if s.pageEnd ≤ᵇ limit then s
  if s.writable || s.memSize ≤ᵇ s.fileSize then [s]
  interpreter : Option (List Byte)
  kind : Elf.Kind
  let aligned := all.any ProgramHeader.isAligned
  let all := headers.filter ProgramHeader.isLoad
  let count := f.uint (tag DT_HASH + 4) 4
  let count := f.uint 56 2
  let entry := f.uint 24 8
  let file := { s with memSize := s.fileSize }
  let found := (programHeaders f).bind (·.find? (·.type == PT_DYNAMIC))
  let heapApart := kind == .dyn && interpreter.isNone
  let high := if e.kind == .dyn then ELF_ET_DYN_BASE + maxShift + e.stop - e.start else e.stop
  let inside := if e.alignments.any (2 ^ 63 % · == 0) then 0 else taskSize / 3 * 2 % pageBytes
  let interpreter := headers.find? ProgramHeader.isInterpreter
  let loads := all.take 1 ++ (all.drop 1).filter (!·.segment.isEmpty)
  let low := if e.kind == .dyn then ELF_ET_DYN_BASE - e.maxAlignment - e.skew f else e.start
  let mappable := s.inFile f && s.offset % pageBytes == s.addr % pageBytes
  let more := if s.fileSize == 0 then 0 else min (s.addr % pageBytes) (s.offset % pageBytes)
  let more := interpreter + vdsoRoom
  let name := fun n => (f.bytes (tag DT_STRTAB + n) (tag DT_STRSZ - n)).takeWhile (· != 0#8)
  let pages := fun (headers : List ProgramHeader) =>
  let reach := max i.stop (firstAddr g / pageBytes * pageBytes + i.totalSize)
  let segments := loads.map (·.segment)
  let size := count * phentsize
  let symbol := fun a => (name (f.uint a 4), f.uint (a + 8) 8)
  let tag := fun t => ((dynamic f).lookup t).getD f.size
  let zeroed := s.fileSize <ᵇ s.memSize && s.addr + s.fileSize ≤ᵇ a
  let zeros := if s.fileSize == 0 then s.pageStart else file.pageEnd
  memSize : Nat
  offset : Nat
  phdr : Nat
  phnum : Nat
  reach ≤ᵇ low || (high ≤ᵇ i.start && reach ≤ᵇ taskSize / 6 * 5)
  readable : Bool
  s.inFile f && 2 ≤ᵇ s.fileSize && s.fileSize ≤ᵇ PATH_MAX
  s.memSize != 0 && s.fileSize ≤ᵇ s.memSize && (s.fileSize == 0 || mappable)
  segment : Segment
  segment :=
  segments : List Elf.Segment
  size : Nat
  type : Nat
  type := f.uint offset 4
  writable : Bool
  { s with
  | .dyn => 0
  | .exec => pageBytes
  | [] => false
  | [] => true
  | dyn
  | exec
  | s :: rest => low ≤ᵇ s.pageStart && ordered s.pageEnd rest
  | s :: rest => s.fileSize != 0
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Parsing -/
/-! ## Symbols of a library whose addresses are offsets in the file -/
/-! Executable files, as Linux loads them. -/
/-- `fileSize` bytes of the file from `offset`, then zeros up to `memSize`. -/
/-- `none` for files not described here. Linux may still refuse to start the others. -/
/-- A file in memory, `base` bytes above the addresses it names. -/
/-- A segment replaces what was on its pages. -/
/-- As `parse`, but only the pages of loaded segments count. -/
/-- How far a movable program starts below its place. Linux subtracts the first address from the
/-- It asks for a power of two above a page. -/
/-- Linkers leave such headers for empty sections. They map nothing. -/
/-- Linux cannot zero the last page of the file unless it is writable. Pages of zeros always are. -/
/-- Linux puts the fixed interpreter `i` over whatever is there, and first clears `totalSize` bytes
/-- Movable files and the vDSO fit below the lowest `mmap_base`. A fixed file, with these above it,
/-- Names with their addresses, if the tables lie in the file. The hash table has the count. -/
/-- Offset and address agree within a page. -/
/-- The address of a byte of the file, if the segment has it. -/
/-- The address of the segment that Linux maps first. -/
/-- The address that Linux aligned for a movable program. -/
/-- The byte at a covered address. Whole pages of the file are mapped, so the segment's neighbours
/-- The bytes below a base that a movable file needs, so that it never lands below its own
/-- The bytes from the lowest segment to the highest, empty ones too. -/
/-- The end of the last page. -/
/-- The first interpreter header counts, and the last stack header. Without one the stack is not
/-- The first segment places the program and maps the file. If Linux searches for room, the segment
/-- The first symbol of that name. -/
/-- The largest alignment asked for. Only powers of two from a page up count. -/
/-- The little-endian number in `len` bytes, at most eight. -/
/-- The magic number, 64-bit, little-endian, x86-64. -/
/-- The movable interpreter `i` finds room from its own addresses up. A fixed program leaves it
/-- The part below `limit`, the start of a page. -/
/-- The part from `limit`, the start of a page. -/
/-- The program headers, at most 64 KiB of them. -/
/-- The same pages of the file, from the start of the first. -/
/-- The segments lie in order from `low` up, on pages of their own. -/
/-- The start of the first page. -/
/-- The tags and values of the dynamic section. -/
/-- What may be written may be read. -/
/-- Whether addresses are final (ET_EXEC) or relative to a page the kernel picks (ET_DYN). -/
/-- Zero past the end. -/
@[expose] public section
abbrev phentsize : Nat := 56
addresses. -/
below itself, or between itself and the lowest `mmap_base`. -/
could go past 47 bits. -/
def dynamic (f : File) : List (Nat × Nat) :=
def File.bytes (f : File) (offset len : Nat) : List Byte := (List.range' offset len).map f.get
def File.get (f : File) (i : Nat) : Byte := if i <ᵇ f.size then f.byte i else 0#8
def File.ofList (bytes : List Byte) : File := ⟨bytes.length, fun i => bytes.getD i 0#8⟩
def File.uint (f : File) (offset len : Nat) : Nat := (Bits.ofBytes 64 (f.bytes offset len)).toNat
def findSymbol (f : File) (name : List Byte) : Option Nat := (symbols f).lookup name
def firstAddr (f : File) : Nat :=
def firstSegmentOk (searched aligned : Bool) : List Segment → Bool
def fitsWith (e : Elf) (interpreter : Nat) : Bool :=
def Image.contains (i : Image) (a : Nat) : Bool :=
def Image.entry (i : Image) : Nat := i.base + i.elf.entry
def Image.place (i : Image) : Nat := i.start + i.elf.skew i.file
def Image.start (i : Image) : Nat := i.base + i.elf.start
def Image.stop (i : Image) : Nat := i.base + i.elf.stop
def isElf (f : File) : Bool :=
def Kind.lowest : Kind → Nat
def Kind.parse (f : File) : Option Kind :=
def leavesRoom (e i : Elf) : Bool :=
def mappings (segments : List Segment) : List Segment := segments.foldl (fun old s => s.over old) []
def maxAlignment (e : Elf) : Nat :=
def needs (e : Elf) : Nat := e.start + e.totalSize + e.maxAlignment + hugePage
def ofHeaders (f : File) (kind : Kind) (headers : List ProgramHeader) : Option Elf :=
def ordered (low : Nat) : List Segment → Bool
def parse (f : File) : Option Elf :=
def parseInterpreter (f : File) : Option Elf :=
def phoff (f : File) : Nat := f.uint 32 8
def ProgramHeader.isAligned (h : ProgramHeader) : Bool :=
def ProgramHeader.isInterpreter (h : ProgramHeader) : Bool := h.type == PT_INTERP
def ProgramHeader.isLoad (h : ProgramHeader) : Bool := h.type == PT_LOAD
def ProgramHeader.isStack (h : ProgramHeader) : Bool := h.type == PT_GNU_STACK
def ProgramHeader.parse (f : File) (offset : Nat) : ProgramHeader where
def programHeaders (f : File) : Option (List ProgramHeader) :=
def Segment.above (s : Segment) (limit : Nat) : Segment :=
def Segment.addrOfOffset (s : Segment) (offset : Nat) : Option Nat :=
def Segment.below (s : Segment) (limit : Nat) : Segment :=
def Segment.byte (s : Segment) (f : File) (a : Nat) : Byte :=
def Segment.contains (s : Segment) (a : Nat) : Bool := s.pageStart ≤ᵇ a && a <ᵇ s.pageEnd
def Segment.inFile (s : Segment) (f : File) : Bool := s.offset + s.fileSize ≤ᵇ f.size
def Segment.isEmpty (s : Segment) : Bool := s.memSize == 0 && s.fileSize == 0
def Segment.isPath (s : Segment) (f : File) : Bool :=
def Segment.over (s : Segment) (old : List Segment) : List Segment :=
def Segment.pageEnd (s : Segment) : Nat :=
def Segment.pageStart (s : Segment) : Nat := s.addr / pageBytes * pageBytes
def Segment.parts (s : Segment) : List Segment :=
def Segment.path (s : Segment) (f : File) : List Byte :=
def Segment.valid (s : Segment) (f : File) : Bool :=
def Segment.widened (s : Segment) : Segment :=
def skew (e : Elf) (f : File) : Nat :=
def sparedBy (e : Elf) (f : File) (i : Elf) (g : File) : Bool :=
def start (e : Elf) : Nat := (e.segments.map (·.pageStart)).headD 0
def stop (e : Elf) : Nat := e.segments.foldl (fun a g => max a g.pageEnd) 0
def symbols (f : File) : List (List Byte × Nat) :=
def totalSize (e : Elf) : Nat :=
empty segment lies above the others. -/
end Elf
end X86.User
ends no higher than a movable one can. -/
executable. The entry point is below the end of the last page. Where the heap follows the file, no
from its first segment up. True if that spares the stack, and the program wherever it may be. -/
has the lowest page, and starts at its first byte unless the place is then `aligned`: the search
in the file show around it, except that zeros, if there are any, run to the end of the page. -/
inductive Elf.Kind
module
namespace Elf
namespace X86.User
place, then rounds down. If no power of two is asked for, the place is inside a page. -/
public import X86.Base.Address
public import X86User.Abi.ElfNumbers
public import X86User.Abi.Limits
structure Elf where
structure Elf.Segment where
structure File where
structure Image where
structure ProgramHeader where
