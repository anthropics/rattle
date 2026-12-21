-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages
public import X86User.Linux.Signal.Pending
public import X86User.Machine.UserMachine
public import X86User.Linux.Execve.Stack

/-! A process just after `execve` of a file. -/

@[expose] public section
namespace X86.User.Linux

def Vdso.entriesAt (v : Vdso) (start : Nat) : List (U64 × Sysno) :=
  v.entries.map fun x => (Bits.ofNat 64 (start + x.1), x.2)

/-- What the process is given, as it sees it. -/
structure Launch where
  /-- The name by which the program was started (`AT_EXECFN`). -/
  path : List Byte
  (args env : List (List Byte))
  /-- The soft limit (`RLIMIT_STACK`), in bytes. -/
  stackLimit : U64
  /-- The entries for users, groups, secure mode and features (see `auxvOn`). -/
  auxv : Auxv
  /-- Sets of signals. -/
  (blocked ignored : U64)
  seccomp : SeccompFilter
  /-- The interpreter that Linux loads. Not used if the program names none. -/
  interpreter : File
  /-- No ASLR and not the legacy layout, so that `ProcessImage.Fixed` holds. False says nothing. -/
  fixedLayout : Bool
  /-- The descriptors that are open. -/
  descriptors : List Nat
  /-- New ones are the lowest, free numbers are known, and `openFiles` are followed. False says
  nothing. -/
  lowestFds : Bool
  /-- The soft limit on new ones (`RLIMIT_NOFILE`), if it is to be followed. -/
  fdLimit : Option U64
  /-- Errors that a call with a row may get, as from a filter or a kernel built without it. -/
  refusals : List Errno
  /-- Users and groups are followed (`Linux/Attr`). False says nothing. -/
  keepsIds : Bool

/-- No optional promise about replies is asked, and EPERM may refuse a call. -/
def Launch.loose (l : Launch) : Bool :=
  !l.lowestFds && l.fdLimit.isNone && l.refusals.contains EPERM && !l.keepsIds

/-- The bytes of the arguments, the environment and the path. -/
def Launch.strings (l : Launch) : Nat := (Stack.cStrings (l.args ++ l.env ++ [l.path])).length

/-- The most that lies above the first stack pointer: a word, the strings, a random gap, the
platform name and the random bytes, the vectors, and two alignments. -/
def Launch.aboveRsp (l : Launch) : Nat :=
  8 + l.strings + (stackJitter - 1) + 23 + 8 * ((l.args ++ l.env).length + 3)
    + 16 * (loaderAuxKeys.length + l.auxv.length) + 2 * 15

/-- The stack that `AT_MINSIGSTKSZ` asks for holds a signal frame with this XSAVE area. The rest of
the frame has 440 bytes, and alignment takes up to 78. -/
def Launch.minSigstackFits (l : Launch) (xsaveSize : Nat) : Bool :=
  l.auxv.all fun y => y.1 != AT_MINSIGSTKSZ || xsaveSize + 518 ≤ᵇ y.2.toNat

/-- The entries as the process finds them. Bit 1 of `AT_HWCAP2` says whether FSGSBASE is on. -/
def Launch.auxvOn (l : Launch) (fsgsbase : Bool) : Auxv :=
  l.auxv.map fun y => (y.1, if y.1 == AT_HWCAP2 then y.2.setBit 1 fsgsbase else y.2)

/-- The pages to which the stack can grow, counted from its top, while nothing takes the room. -/
def Launch.stackPages (l : Launch) (c : Settings) : Nat :=
  min l.stackLimit.toNat c.stackRoom / pageBytes

/-- The pages of stack that `execve` is sure to map. -/
def Launch.mappedPages (l : Launch) : Nat :=
  min (l.stackLimit.toNat / pageBytes) (pagesFor (8 + l.strings) + stackExpand)

/-- The bytes below the first stack pointer that are sure to be mapped. With many arguments there
are none. -/
def Launch.stackBytes (l : Launch) : Nat := l.mappedPages * pageBytes - l.aboveRsp

/-- The bytes below the first stack pointer to which the stack can grow. -/
def Launch.stackDepth (l : Launch) (c : Settings) : Nat := l.stackPages c * pageBytes - l.aboveRsp

/-- The room for strings and pointers (`bprm_stack_limits`). In secure mode the limit may have been
capped since. -/
def Launch.argRoom (l : Launch) : Nat :=
  let most := STK_LIM.toNat / 4 * 3
  if l.auxv.contains (AT_SECURE, 1#64) && l.stackLimit == STK_LIM then most
  else max (min most (l.stackLimit.toNat / 4)) ARG_MAX

/-- Linux counts pointers before it adds up to `addedArgs` arguments. -/
def Launch.argsFit (l : Launch) : Bool :=
  l.strings + 8 * ((l.args ++ l.env).length - addedArgs) ≤ᵇ l.argRoom
    && l.auxv.length <ᵇ auxvEntries

/-- The launches that the model covers: the limit leaves room below the first stack pointer. Linux
meets the other conditions. -/
def Launch.valid (l : Launch) : Bool :=
  l.aboveRsp <ᵇ l.stackLimit.toNat / pageBytes * pageBytes
    && l.argsFit && l.minSigstackFits 512 && !l.path.contains 0#8
    && !l.args.isEmpty && !(l.args ++ l.env).any (·.contains 0#8)
    && l.auxv.all (!loaderAuxKeys.contains ·.1)

/-- The page of `mmap_base` before ASLR lowers it. Linux keeps room for the limit, the gap and
`shift`, from 128 MiB to five sixths of the space. -/
def Launch.baseBelow (l : Launch) (c : Settings) (shift : Nat) : Nat :=
  let room := l.stackLimit.toNat + c.guard * pageBytes + shift
  pagesFor (taskSize - min (max room minStackRoom) (taskSize / 6 * 5))

abbrev Launch.fixedBase (l : Launch) (c : Settings) : Nat := l.baseBelow c 0

/-- The address of the random bytes without ASLR. The strings end a word below the top, and below
them lie the platform name (7 bytes) and the 16 random bytes. -/
def Launch.fixedRandom (l : Launch) : Nat := (taskSize - 8 - l.strings) / 16 * 16 - 23

def Launch.actions (l : Launch) : Table Signo Sigaction :=
  .ofFn fun signo => .initial (sigismember (blockable l.ignored) signo)

def Launch.task (l : Launch) (c : Settings) (id : U64) (flags : Bits 32) : KernelTask :=
  { KernelTask.new 0 id 0#64 (blockable l.blocked) with
    altStack := ⟨0#64, flags, 0#64⟩, seccomp := l.seccomp
    attrs := if l.keepsIds then .atStart c l.auxv else [] }

/-- The file parses, as does its interpreter if it names one, they fit, and the launch is valid. -/
def loadable (f : File) (launch : Launch) : Bool :=
  (Elf.parse f).any (fun e => e.interpreter.isNone
      || (Elf.parseInterpreter launch.interpreter).any fun i =>
        if i.kind == .exec then e.sparedBy f i launch.interpreter
        else e.fitsWith i.needs && e.leavesRoom i)
    && launch.valid

/-- The interpreter that is loaded for `e`. -/
def Launch.InterpreterFor (l : Launch) (e : Elf) : Option Image → Prop
  | none => e.interpreter = none
  | some i => e.interpreter.isSome ∧ i.file = l.interpreter ∧
    Elf.parseInterpreter l.interpreter = some i.elf

structure EntryRegs (entry : Nat) (u : UserRegs) : Prop where
  rip : u.rip = Bits.ofNat 64 entry
  zeroed : ∀ g, g ≠ .rsp → u.gpr.get g = 0#64
  flags : u.flags = .ofBits 0#64
  systemFlags : u.systemFlags = .ofBits X86_EFLAGS_IF
  cs : u.cs = .flatCode64 (.ofBits USER_CS) ring3
  ss : u.ss = .flatData (.ofBits USER_DS) ring3
  data : nullDataSegments u ∧ u.fs.base = 0#64 ∧ u.gs.base = 0#64
  floats : u.x87 = .initial ∧ u.mxcsr = .initial
  vectors : u.vec = .const 0#512 ∧ u.mask = .const 0#64 ∧ u.tiles = .initial
  pkru : u.pkru.slice 0 2 = 0#2

/-- The heap starts up to `brkShift` above this. -/
def minBrk (program : Image) : Nat :=
  if program.elf.kind == .dyn && program.elf.interpreter.isNone then ELF_ET_DYN_BASE + pageBytes
  else program.stop

/-- The pages from the first segment to the last. -/
def imageSpan (i : Image) : PageRange := .between i.start i.stop

/-- The pages that Linux may leave unused when it finds room for a file. It counts empty segments,
and may align a large file. -/
def spareFor (i : Image) : Nat :=
  i.elf.totalSize / pageBytes - (imageSpan i).count
    + if i.elf.totalSize <ᵇ hugePage then 0 else hugePage / pageBytes

/-- `count` pages in a row from `low` up to `high` are outside `taken`. It is enough to try the
places that end at `high` or where a range starts. -/
def roomAmong (taken : List PageRange) (low high count : Nat) : Bool :=
  (high :: taken.map (·.first)).any fun stop =>
    low + count ≤ᵇ stop && stop ≤ᵇ high && taken.all (·.disjoint ⟨stop - count, count⟩)

/-- What Linux chooses when it loads a program. -/
structure ProcessImage where
  program : Image
  interpreter : Option Image
  pages : PageMap
  /-- The number of frames in use. -/
  frames : Nat
  contents : Contents
  regs : UserRegs
  auxv : Auxv
  /-- The address just above the stack. -/
  stackTop : Nat
  /-- The lowest page of the stack. -/
  stackLow : Nat
  brk : Nat
  /-- The pages from which Linux searches for room, first down and then up. The first is zero if it
  only searches up. -/
  (mmapBase legacyBase : Nat)
  vdso : PageRange
  vdsoEntries : List (U64 × Sysno)
  pid : U64
  /-- The flags of the stack for handlers. -/
  altStackFlags : Bits 32
  xsaveSize : Nat

namespace ProcessImage
variable (x : ProcessImage) (boot : Boot) (f : File) (launch : Launch)

/-! ## The process that starts -/

def imagePages : Table Nat Bool := .ofFn fun page =>
  x.program.contains (page * pageBytes) || x.interpreter.any (·.contains (page * pageBytes))

/-- The pages of segments that show nothing of the file. -/
def bss : List PageRange :=
  (x.program :: x.interpreter.toList).flatMap fun i => i.elf.segments.map fun g =>
    .between (i.base + if g.fileSize == 0 then g.pageStart else g.addr + g.fileSize)
      (i.base + g.pageEnd)

def state : State where
