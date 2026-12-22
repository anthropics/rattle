
































      (Load.processImage p (Load.interpreter p boot launch x) boot launch x).machine boot launch
      ++ boot.vdsoFile.toList.map fun _ => (AT_SYSINFO_EHDR, vdso p l boot launch x)
      let p := Load.program boot launch x f e
     (AT_PAGESZ, pageBytes), (AT_BASE, (l.map (·.base)).getD 0), (AT_ENTRY, p.entry)]
    (boot.vdsoFile.map (·.image.get (a - library.first * pageBytes))).getD 0#8
    (Elf.parse f).map fun e =>
    (vdsoPages p l boot launch x)
    1 + count ≤ᵇ stop && stop ≤ᵇ down && free (stop - count)
    [(AT_PHDR, p.base + p.elf.phdr), (AT_PHENT, Elf.phentsize), (AT_PHNUM, p.elf.phnum),
    auxv := described.map (fun y => (y.1, Bits.ofNat 64 y.2)) ++ launch.auxvOn boot.fsgsbase }
    else (mappingAt p page).or (l.bind (mappingAt · page))
    else if library.contains page then some ⟨page, true, false, false, .normal⟩
    if promised.contains page then some ⟨page, true, true, p.elf.executableStack, .normal⟩
    let start := place boot launch x [p] ((i.stop - i.start) / pageBytes)
    nowhere
    Option (UserMachine interface State) :=
    ⟨launch.interpreter, i, if i.kind == .exec then 0 else start - i.start⟩
    ⟨page, g.readable, g.writable, g.executable, .normal⟩
  (boot.vdsoFile.map fun v => ⟨vdso p l boot launch x / pageBytes, pagesFor v.image.size⟩).getD
  (image p l boot launch x).write (pieces.flatMap fun y => (List.range' y.1 y.2.length).zip y.2)
  (segmentAt p (page * pageBytes)).map fun g =>
  .ofFn fun page =>
  altStackFlags := SS_DISABLE
  auxv := (stack p l boot launch x).fullAuxv (stackTop launch x)
  brk := minBrk p + if launch.fixedLayout then 0 else pageBytes + slide x % brkShift
  contents := contents p l boot launch x
  cs := .flatCode64 (.ofBits USER_CS) ring3
  ds := .null ring0
  else (Elf.parseInterpreter launch.interpreter).map fun i =>
  else (l.map (byteOf · a)).getD 0#8
  else below.foldl max 0 - count
  else if library.contains (a / pageBytes) then
  else none
  else place boot launch x [] ((e.stop - e.start) / pageBytes)
  es := .null ring0
  findRoom (taken.map imageSpan) (mmapBase boot launch) (legacyBase launch x) count * pageBytes
  flags := .ofBits 0#64
  frames := userPages
  fs := .null ring0
  gpr := (Table.const 0#64).set .rsp (Bits.ofNat 64 (rsp p l boot launch x))
  gs := .null ring0
  if below.isEmpty then above.foldl min ((taken.map (·.stop)).foldl max up)
  if e.interpreter.isSome then ELF_ET_DYN_BASE + if launch.fixedLayout then 0 else slide x * 64
  if launch.fixedLayout then taskSize else taskSize - x.random.toNat / 2 ^ 64 % 2 ^ 22 * pageBytes
  if loadable f launch && boot.settings.valid && isTaskId x.pid then
  if main.contains (a / pageBytes) then byteOf p a
  if p.base ≤ᵇ a then p.elf.segments.find? (·.contains (a - p.base)) else none
  if p.elf.interpreter.isNone then none
  interpreter := l
  legacyBase := legacyBase launch x
  let above := (up :: taken.map (·.stop)).filter fun first => up ≤ᵇ first && free first
  let below := (down :: taken.map (·.first)).filter fun stop =>
  let described :=
  let free := fun first => taken.all (·.disjoint ⟨first, count⟩)
  let pieces := (stack p l boot launch x).pieces (stackTop launch x)
  let start := wanted boot launch x e / e.maxAlignment * e.maxAlignment - e.skew f
  mask := .const 0#64
  min (rsp p l boot launch x / pageBytes) (stackTop launch x / pageBytes - launch.mappedPages)
  mmapBase := mmapBase boot launch
  mxcsr := .initial
  pages := pages p l boot launch x
  pagesWith p l (.span (stackLow p l boot launch x) (stackTop launch x / pageBytes))
  pid : U64
  pid := x.pid
  pkru := 0#32
  program := p
  random : Bits 128
  regs := regs p l boot launch x
  rip := Bits.ofNat 64 (l.getD p).entry
  ss := .flatData (.ofBits USER_DS) ring3
  ssp := 0#64
  stackLow := stackLow p l boot launch x
  stackTop := stackTop launch x
  systemFlags := .ofBits X86_EFLAGS_IF
  TASK_UNMAPPED_BASE / pageBytes + if launch.fixedLayout then 0 else x.random.toNat / 2 ^ 96
  tiles := .initial
  vdso := vdsoPages p l boot launch x
  vdsoEntries := boot.vdsoFile.toList.flatMap (·.entriesAt (vdso p l boot launch x))
  vec := .const 0#512
  x87 := .initial
  xsaveSize := 512
  { path := launch.path, args := launch.args, env := launch.env, random := x.random
  ⟨f, e, if e.kind == .exec then 0 else start - e.start⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! One way to load a file. Searches for room go up if `mmapBase` is zero. Only what
/-- A random shift of under 16 GiB. -/
/-- The first of `count` free pages: the highest below `down`, or else the lowest from `up`. -/
/-- The inputs of this loader. -/
/-- Where a movable file starts, before it is aligned. -/
/-- Zero if searches only go up. -/
@[expose] public section
`Loaded` promises is mapped, and each page has the frame of the same number. -/
def byteOf (a : Nat) : Byte := ((segmentAt p a).map (·.byte p.file (a - p.base))).getD 0#8
def contents : Contents :=
def findRoom (taken : List PageRange) (down up count : Nat) : Nat :=
def image : Contents := imageWith p l boot (imageSpan p) (vdsoPages p l boot launch x)
def imageWith (main library : PageRange) : Contents := .ofFn fun a =>
def interpreter : Option Image :=
def legacyBase : Nat :=
def load (boot : Boot) (f : File) (launch : Launch) (x : LoaderChoices) :
def mappingAt (page : Nat) : Option UserPage :=
def mmapBase : Nat := if launch.fixedLayout then launch.fixedBase boot.settings else 0
def pages : PageMap :=
def pagesWith (promised library : PageRange) : PageMap :=
def place (taken : List Image) (count : Nat) : Nat :=
def processImage : ProcessImage where
def program (f : File) (e : Elf) : Image :=
def regs : UserRegs where
def rsp : Nat := (stack p l boot launch x).rsp (stackTop launch x)
def segmentAt (a : Nat) : Option Elf.Segment :=
def slide : Nat := x.random.toNat % 2 ^ 22 * pageBytes
def stack : Stack.Args :=
def stackLow : Nat :=
def stackTop : Nat :=
def vdso : Nat := place boot launch x (p :: l.toList) (vdsoCount boot)
def vdsoCount : Nat := (boot.vdsoFile.map (pagesFor ·.image.size)).getD 0
def vdsoPages : PageRange :=
def wanted (e : Elf) : Nat :=
end Load
end X86.User.Linux
module
namespace Load
namespace X86.User.Linux
public import X86User.Exec.Stack
public import X86User.Linux.Execve.Loaded
structure LoaderChoices where
variable (p : Image) (l : Option Image) (boot : Boot) (launch : Launch) (x : LoaderChoices)
