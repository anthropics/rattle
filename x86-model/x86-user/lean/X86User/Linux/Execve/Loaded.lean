






















































          frames := [⟨x.frames, x.stackLow⟩]
          mmapBase := x.mmapBase, legacyBase := x.legacyBase, limit := launch.stackLimit }
        (.of (.const ⟨none, none, some false⟩) (launch.descriptors.foldr max 0 + 1)))
        else e.fitsWith i.needs && e.leavesRoom i)
        if i.kind == .exec then e.sparedBy f i launch.interpreter
        m.writable || (x.imagePages.get p && (m.readable || !m.executable))
        some ⟨frame, g.readable, g.writable, g.executable, .normal⟩ ∧
        { low := x.stackLow, top := pagesFor x.stackTop, seam := pagesFor x.stackTop
      && !room x.legacyBase (p.stop - 1))
      (i.base + g.pageEnd)
      (spareFor x.program + (x.program.elf.maxAlignment + x.program.elf.skew f) / pageBytes - 1)
      addingFilter := [], tileGrant := none, inVfork := false, madeBy := 0#64, unshared := 0#64
      allocHistory := [], boot := boot }
      borrowed := .const false, hasFreed := false
      fds := some (.of (launch.descriptors.foldr (fun n t => t.set n .live) (.const .free))
      files := [], nextMapping := 0, lastMapping := .const 0
      firstThread := 0, parent := none, ending := [], wakeFirst := [], endsLate := false
      forkAdvice := .const ⟨false, false⟩, bss := x.bss
      i.base + a < x.stackLow * pageBytes
      immovable := [⟨x.frames, x.stackLow⟩, ⟨0, x.frames⟩], sealed := .const false
      launch.baseBelow boot.settings stackShift + TASK_UNMAPPED_BASE / pageBytes)
      locked := .const false, locksNew := false
      lowestFds := launch.lowestFds, fdLimit := launch.fdLimit.map (·.toNat)
      nextFrame := x.frames + x.stackLow, initialFrames := ⟨0, x.frames⟩
      openFiles := .empty
      picked := none, wokenFor := [], halting := [], stopped := false
      refusals := launch.refusals, keepsIds := launch.keepsIds, readings := [] }
      remapping := [], expectedFaults := []
      rightsExact := .ofFn fun p => (x.pages.get p).any fun m =>
      savedAuxv := x.auxv, futexQueue := [], piLocks := [], barriers := []
      shared := .const false, pageCache := [], startBrk := x.brk, brk := x.brk
      stack :=
      tasks := [launch.task boot.settings x.pid x.altStackFlags]
      unborn := [], lastMasks := [], lastStacks := [], groupExit := none
      unkillable := x.pid == 1#64, xsaveSize := x.xsaveSize, savedXsave := [] }
      waitingOnMany := [], touched := .const false, mapped := 0, resident := 0
      x.contents.get (frame * pageBytes + (i.base + a) % pageBytes) = g.byte i.file a ∧
      x.program.place < ELF_ET_DYN_BASE + maxShift
      x.stackTop / pageBytes ≤ x.stackLow + launch.mappedPages + boot.extraStack)
      || (Elf.parseInterpreter launch.interpreter).any fun i =>
    && !l.args.isEmpty && !(l.args ++ l.env).any (·.contains 0#8)
    && (i.base == 0 || i.start ≤ᵇ boot.lowestPage * pageBytes)
    && l.argsFit && l.minSigstackFits 512 && !l.path.contains 0#8
    && l.auxv.all (!loaderAuxKeys.contains ·.1)
    && l.auxv.length <ᵇ auxvEntries
    && launch.valid
    (launch.fixedRandom - (Stack.argBlock 0 launch.args launch.env x.auxv).length) / 16 * 16
    (pagesFor (taskSize - taskSize / 6 * 5))
    (x.mmapBase = launch.fixedBase boot.settings ∨ x.mmapBase + x.legacyBase =
    (x.regs.gpr.get .rsp) launch.path launch.args launch.env x.auxv
    (x.stackLow = x.rsp / pageBytes ∨
    + 16 * (loaderAuxKeys.length + l.auxv.length) + 2 * 15
    + if i.elf.totalSize <ᵇ hugePage then 0 else hugePage / pageBytes
    .between (i.base + if g.fileSize == 0 then g.pageStart else g.addr + g.fileSize)
    altStack := ⟨0#64, flags, 0#64⟩, seccomp := l.seccomp
    attrs := if l.keepsIds then .atStart c l.auxv else [] }
    Elf.parseInterpreter l.interpreter = some i.elf
    ELF_ET_DYN_BASE < x.program.place + x.program.elf.maxAlignment ∧
    launch.minSigstackFits x.xsaveSize
    low + count ≤ᵇ stop && stop ≤ᵇ high && taken.all (·.disjoint ⟨stop - count, count⟩)
    m.frame = m'.frame → k = l ∧ p = q ∨ s.kernel.shared.get m.frame
    p + boot.guard + launch.stackPages boot.settings < x.stackTop / pageBytes
    PageRange.valid ⟨p, 1⟩ ∧ m.frame < s.kernel.nextFrame
    s.mem.contents.get a = 0#8 ∧ ∀ i : Nat, s.mem.avoids (.thread i) [a]
    some { frame, readable := false, writable := false, executable := false, state := .normal }
    some { frame, readable := true, writable, executable, state := .normal }
    v.aboveStack ∧ x.stackTop ≤ x.vdso.first * pageBytes)
    x.atHint boot i ∨ x.foundAt boot [x.program] (imageSpan i) (spareFor i)
    x.brk ≤ minBrk x.program + brkShift
    x.byteAt (page * pageBytes + i) = some (v.image.byte i)
    x.foundAt boot (x.program :: x.interpreter.toList) x.vdso 0
    x.foundAt boot [] (imageSpan x.program)
    x.legacyBase * pageBytes < TASK_UNMAPPED_BASE + maxShift
    x.legacyBase = TASK_UNMAPPED_BASE / pageBytes
    x.MappedAs (page * pageBytes + i) (writable := false) (executable := false) ∧
    x.MappedAs a (writable := true) x.program.elf.executableStack
    x.pages.get ((i.base + a) / pageBytes) =
    x.program.place = ELF_ET_DYN_BASE / x.program.elf.maxAlignment * x.program.elf.maxAlignment
    x.stackLow + launch.mappedPages ≤ x.stackTop / pageBytes ∧
    x.stackLow ≤ p ∧ p * pageBytes < x.stackTop
    x.stackTop / pageBytes ≤ x.stackLow + launch.stackPages boot.settings ∧
    { actions := launch.actions, pending := [], timers := .const .once, spuriouslyWoken := []
    { pages := x.pages, maybeMapped := [], runEnds := (x.vdso :: x.bss).map (·.stop - 1)
    { pid := x.pid, isRoot := true, threads := [0]
    || (x.legacyBase ≤ᵇ p.first + spare && !room boot.lowestPage x.mmapBase
    ∀ a, x.frames * pageBytes ≤ a → x.contents.get a = 0#8
  !l.lowestFds && l.fdLimit.isNone && l.refusals.contains EPERM && !l.keepsIds
  (args env : List (List Byte))
  (blocked ignored : U64)
  (Elf.parse f).any (fun e => e.interpreter.isNone
  (high :: taken.map (·.first)).any fun stop =>
  (mmapBase legacyBase : Nat)
  (p.stop ≤ᵇ x.mmapBase && !room (p.first + 1) x.mmapBase)
  (x.program :: x.interpreter.toList).flatMap fun i => i.elf.segments.map fun g =>
  .ofFn fun signo => .initial (sigismember (blockable l.ignored) signo)
  /-- `execve` may have mapped more, as for the vectors. -/
  /-- A movable program is then moved up from `ELF_ET_DYN_BASE` at random, and down to its
  /-- A new program has no tile data. A marker of four bytes may follow the area. -/
  /-- A zero byte and a word follow. -/
  /-- ASLR moves both bases by the same distance. -/
  /-- At its hint or placed like the vDSO, even between segments of the program. -/
  /-- Errors that a call with a row may get, as from a filter or a kernel built without it. -/
  /-- Linux finds room for a movable file with no interpreter, then lowers it to its alignment. -/
  /-- New ones are the lowest, free numbers are known, and `openFiles` are followed. False says
  /-- No ASLR and not the legacy layout, so that `ProcessImage.Fixed` holds. False says nothing. -/
  /-- Nothing else is mapped in `stackPages` or the gap below them. -/
  /-- Sets of signals. -/
  /-- The address just above the stack. -/
  /-- The data comes first, and all is apart from the stack. -/
  /-- The descriptors that are open. -/
  /-- The entries for users, groups, secure mode and features (see `auxvOn`). -/
  /-- The flags of the stack for handlers. -/
  /-- The interpreter that Linux loads. Not used if the program names none. -/
  /-- The lowest page of the stack. -/
  /-- The name by which the program was started (`AT_EXECFN`). -/
  /-- The number of frames in use. -/
  /-- The other frames, with those for the stack to gain, are unused and hold zeros. -/
  /-- The pages from which Linux searches for room, first down and then up. The first is zero if it
  /-- The soft limit (`RLIMIT_STACK`), in bytes. -/
  /-- The soft limit on new ones (`RLIMIT_NOFILE`), if it is to be followed. -/
  /-- Users and groups are followed (`Linux/Attr`). False says nothing. -/
  8 + l.strings + (stackJitter - 1) + 23 + 8 * ((l.args ++ l.env).length + 3)
  aligned : x.program.elf.kind = .dyn → x.program.place % x.program.elf.maxAlignment = 0
  alignment. -/
  altStackFlags : Bits 32
  apart : ∀ a, i.start ≤ a → a < i.stop → x.program.contains a = false
  argBlock : Stack.Initial (fun a => if a.toNat <ᵇ x.stackTop then x.byteAt a.toNat else none)
  auxv : Auxv
  auxv : Auxv
  bases : x.mmapBase = launch.fixedBase boot.settings ∧
  brk : Nat
  contents : Contents
  cs : u.cs = .flatCode64 (.ofBits USER_CS) ring3
  data : nullDataSegments u ∧ u.fs.base = 0#64 ∧ u.gs.base = 0#64
  data : ∀ p, x.vdso.first ≤ p → p < page → x.NoRights p
  describes : x.auxv.Describes x.program x.interpreter
  descriptors : List Nat
  else max (min most (l.stackLimit.toNat / 4)) ARG_MAX
  else program.stop
  entries : x.vdsoEntries = v.entriesAt (page * pageBytes)
  family := .empty
  fdLimit : Option U64
  fixed : launch.fixedLayout → x.Fixed boot launch
  fixedLayout : Bool
  flags : u.flags = .ofBits 0#64
  floats : u.x87 = .initial ∧ u.mxcsr = .initial
  found : i.elf.kind = .dyn →
  found : x.program.elf.kind = .dyn → x.interpreter = none →
  frames : Nat
  givenAuxv : x.auxv.filter (!loaderAuxKeys.contains ·.1) = launch.auxvOn boot.fsgsbase
  group :=
  heap : x.brk % pageBytes = 0 ∧ minBrk x.program ≤ x.brk ∧
  heap : x.brk = minBrk x.program
  i.elf.totalSize / pageBytes - (imageSpan i).count
  if l.auxv.contains (AT_SECURE, 1#64) && l.stackLimit == STK_LIM then most
  if program.elf.kind == .dyn && program.elf.interpreter.isNone then ELF_ET_DYN_BASE + pageBytes
  image : ∀ i, i < v.image.size →
  interpreter : File
  interpreter : launch.InterpreterFor x.program.elf x.interpreter
  interpreter : Option Image
  keepsIds : Bool
  kernel := x.state boot launch
  l.aboveRsp <ᵇ l.stackLimit.toNat / pageBytes * pageBytes
  l.auxv.all fun y => y.1 != AT_MINSIGSTKSZ || xsaveSize + 518 ≤ᵇ y.2.toNat
  l.auxv.map fun y => (y.1, if y.1 == AT_HWCAP2 then y.2.setBit 1 fsgsbase else y.2)
  l.strings + 8 * ((l.args ++ l.env).length - addedArgs) ≤ᵇ l.argRoom
  legacyBase : TASK_UNMAPPED_BASE ≤ x.legacyBase * pageBytes ∧
  let most := STK_LIM.toNat / 4 * 3
  let room := fun low high => roomAmong (taken.map imageSpan) low high (p.count + spare)
  let room := l.stackLimit.toNat + c.guard * pageBytes + shift
  linked : ∀ i, x.interpreter = some i → x.InterpreterAt boot i
  loads : loadable f launch
  low : ∀ p, (x.pages.get p).isSome → p + 1 < userPages
  lowestFds : Bool
  max (x.stackTop / pageBytes - launch.stackLimit.toNat / pageBytes - boot.guard)
  mem := .initial x.contents
  min (l.stackLimit.toNat / pageBytes) (pagesFor (8 + l.strings) + stackExpand)
  min l.stackLimit.toNat c.stackRoom / pageBytes
  mm :=
  mmapBase : x.mmapBase = 0 ∨ x.mmapBase ≤ x.highestBase boot launch ∧
  movable : x.program.elf.kind = .dyn →
  nothing. -/
  only : ∀ p, (x.pages.get p).isSome → x.imagePages.get p ∨ x.vdso.contains p ∨
  only searches up. -/
  otherSpaces := []
  pages : PageMap
  pages : x.vdso.first ≤ page ∧ x.vdso.stop = page + pagesFor v.image.size
  pages : ∀ k p m, s.kernel.pageIn k p = some m →
  pagesFor (taskSize - min (max room minStackRoom) (taskSize / 6 * 5))
  parsed : x.program.file = f ∧ Elf.parse f = some x.program.elf
  path : List Byte
  path : x.auxv.Maps AT_EXECFN (x.stackTop - 9 - launch.path.length)
  pid : isTaskId x.pid
  pid : U64
  pkru : u.pkru.slice 0 2 = 0#2
  placed : i.base % pageBytes = 0 ∧ (i.elf.kind = .exec → i.base = 0)
  placed : page ≤ x.vdso.first + boot.vvar ∧ (x.vdso.stop ≤ x.stackLow ∨
  placed : x.program.base % pageBytes = 0 ∧ (x.program.elf.kind = .exec → x.program.base = 0)
  privateApart : ∀ k l p q m m', s.kernel.pageIn k p = some m → s.kernel.pageIn l q = some m' →
  program : Image
  program : x.program.elf.kind = .dyn → x.interpreter.isSome →
  random : x.auxv.Maps AT_RANDOM launch.fixedRandom
  refusals : List Errno
  regs : EntryRegs (x.interpreter.getD x.program).entry x.regs
  regs : UserRegs
  rip : u.rip = Bits.ofNat 64 entry
  rootStatus := none
  rsp : x.rsp =
  seccomp : SeccompFilter
  segments : x.SegmentsMapped i
  segments : x.SegmentsMapped x.program
  settings : boot.settings.valid
  sharers := []
  signals :=
  ss : u.ss = .flatData (.ofBits USER_DS) ring3
  stack : ∀ a, x.stackLow * pageBytes ≤ a → a < x.stackTop →
  stackAbove : x.stackTop ≤ x.rsp + launch.aboveRsp
  stackHigh : taskSize ≤ x.stackTop + stackShift + stackJitter
  stackLimit : U64
  stackLow : Nat
  stackRoom : ∀ p, (x.pages.get p).isSome → p < x.stackLow →
  stackSize : x.stackTop % pageBytes = 0 ∧ x.stackLow ≤ x.rsp / pageBytes ∧
  stackTop : Nat
  stackTop : x.stackTop = taskSize
  status := none
  systemFlags : u.systemFlags = .ofBits X86_EFLAGS_IF
  threads := [.ready x.regs]
  told : x.auxv.Maps AT_SYSINFO_EHDR (page * pageBytes)
  unused : (∀ p m, x.pages.get p = some m → m.frame < x.frames) ∧
  v.entries.map fun x => (Bits.ofNat 64 (start + x.1), x.2)
  vdso : PageRange
  vdso : x.HasVdso boot boot.vdsoFile
  vdsoApart : ∀ p, x.vdso.contains p → x.imagePages.get p = false
  vdsoEntries : List (U64 × Sysno)
  vdsoFound : ∀ p, x.vdso.contains p → p < x.stackLow →
  vdsoMap := { vdso := x.vdso, vdsoEntries := x.vdsoEntries, interruptedVdso := [], seeds := [] }
  vectors : u.vec = .const 0#512 ∧ u.mask = .const 0#64 ∧ u.tiles = .initial
  x.program.contains (page * pageBytes) || x.interpreter.any (·.contains (page * pageBytes))
  x.program.elf.kind == .exec && i.elf.start != 0
  x.spaces[space]?.bind (·.vm.pages.get page)
  xsaveSize : 512 ≤ x.xsaveSize ∧ x.xsaveSize ≤ tileConfigEnd + 4 ∧
  xsaveSize : Nat
  zeroed : ∀ g, g ≠ .rsp → u.gpr.get g = 0#64
  zeros : ∀ a, s.kernel.nextFrame * pageBytes ≤ a →
  { KernelTask.new 0 id 0#64 (blockable l.blocked) with
  | none => (∀ y, y ∈ x.auxv → y.1 ≠ AT_SYSINFO_EHDR) ∧ x.vdso = nowhere ∧ x.vdsoEntries = []
  | none => e.interpreter = none
  | some i => e.interpreter.isSome ∧ i.file = l.interpreter ∧
  | some v => ∃ page, x.VdsoAt boot v page
  ∀ g a, g ∈ i.elf.segments → g.contains a → ∃ frame,
  ∃ frame, x.pages.get (la / pageBytes) =
  ∃ frame, x.pages.get page =
  ∃ x : ProcessImage, x.Valid boot f launch ∧ s = x.machine boot launch ∧ WellFormed s
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## The choices that Linux may make -/
/-! ## The process that starts -/
/-! A process just after `execve` of a file. -/
/-- `count` pages in a row from `low` up to `high` are outside `taken`. It is enough to try the
/-- Linux counts pointers before it adds up to `addedArgs` arguments. -/
/-- Linux takes the highest room below `mmapBase`, or else the lowest from `legacyBase` up. It may
/-- No optional promise about replies is asked, and EPERM may refuse a call. -/
/-- Private pages have frames of their own, and unused frames hold zeros. -/
/-- The address of the random bytes without ASLR. The strings end a word below the top, and below
/-- The bytes below the first stack pointer that are sure to be mapped. With many arguments there
/-- The bytes below the first stack pointer to which the stack can grow. -/
/-- The bytes of the arguments, the environment and the path. -/
/-- The entries as the process finds them. Bit 1 of `AT_HWCAP2` says whether FSGSBASE is on. -/
/-- The file parses, as does its interpreter if it names one, they fit, and the launch is valid. -/
/-- The heap starts up to `brkShift` above this. -/
/-- The image starts at `page`, just above its data, which the space does not grant. -/
/-- The interpreter that is loaded for `e`. -/
/-- The launches that the model covers: the limit leaves room below the first stack pointer. Linux
/-- The most that lies above the first stack pointer: a word, the strings, a random gap, the
/-- The page of `mmap_base` before ASLR lowers it. Linux keeps room for the limit, the gap and
/-- The pages from the first segment to the last. -/
/-- The pages of segments that show nothing of the file. -/
/-- The pages of stack that `execve` is sure to map. -/
/-- The pages that Linux may leave unused when it finds room for a file. It counts empty segments,
/-- The pages to which the stack can grow, counted from its top, while nothing takes the room. -/
/-- The places without ASLR. -/
/-- The process is one that `execve` of `f` may produce. -/
/-- The room for strings and pointers (`bprm_stack_limits`). In secure mode the limit may have been
/-- The segments are in place, below the stack. -/
/-- The stack can reach its limit above `mmap_base`, unless the room for it is capped. -/
/-- The stack that `AT_MINSIGSTKSZ` asks for holds a signal frame with this XSAVE area. The rest of
/-- Under a fixed program, Linux takes the start of a movable interpreter as a hint, and raises a
/-- What is not bounded here may be anything. -/
/-- What Linux chooses when it loads a program. -/
/-- What the process is given, as it sees it. -/
@[expose] public section
`shift`, from 128 MiB to five sixths of the space. -/
abbrev Launch.fixedBase (l : Launch) (c : Settings) : Nat := l.baseBelow c 0
abbrev NoRights (page : Nat) : Prop :=
and may align a large file. -/
are none. -/
capped since. -/
def atHint (i : Image) : Bool :=
def bss : List PageRange :=
def byteAt (la : Nat) : Option Byte := (x.pages.space.lookup .read la).map x.contents.get
def foundAt (taken : List Image) (p : PageRange) (spare : Nat) : Bool :=
def HasVdso : Option Vdso → Prop
def highestBase : Nat :=
def imagePages : Table Nat Bool := .ofFn fun page =>
def imageSpan (i : Image) : PageRange := .between i.start i.stop
def Launch.aboveRsp (l : Launch) : Nat :=
def Launch.actions (l : Launch) : Table Signo Sigaction :=
def Launch.argRoom (l : Launch) : Nat :=
def Launch.argsFit (l : Launch) : Bool :=
def Launch.auxvOn (l : Launch) (fsgsbase : Bool) : Auxv :=
def Launch.baseBelow (l : Launch) (c : Settings) (shift : Nat) : Nat :=
def Launch.fixedRandom (l : Launch) : Nat := (taskSize - 8 - l.strings) / 16 * 16 - 23
def Launch.InterpreterFor (l : Launch) (e : Elf) : Option Image → Prop
def Launch.loose (l : Launch) : Bool :=
def Launch.mappedPages (l : Launch) : Nat :=
def Launch.minSigstackFits (l : Launch) (xsaveSize : Nat) : Bool :=
def Launch.stackBytes (l : Launch) : Nat := l.mappedPages * pageBytes - l.aboveRsp
def Launch.stackDepth (l : Launch) (c : Settings) : Nat := l.stackPages c * pageBytes - l.aboveRsp
def Launch.stackPages (l : Launch) (c : Settings) : Nat :=
def Launch.strings (l : Launch) : Nat := (Stack.cStrings (l.args ++ l.env ++ [l.path])).length
def Launch.task (l : Launch) (c : Settings) (id : U64) (flags : Bits 32) : KernelTask :=
def Launch.valid (l : Launch) : Bool :=
def loadable (f : File) (launch : Launch) : Bool :=
def Loaded (boot : Boot) (f : File) (launch : Launch) : Prop :=
def machine : UserMachine interface State where
def MappedAs (la : Nat) (writable executable : Bool) : Prop :=
def minBrk (program : Image) : Nat :=
def roomAmong (taken : List PageRange) (low high count : Nat) : Bool :=
def rsp : Nat := (x.regs.gpr.get .rsp).toNat
def SegmentsMapped (i : Image) : Prop :=
def spareFor (i : Image) : Nat :=
def state : State where
def State.pageIn (x : State) (space page : Nat) : Option UserPage :=
def Vdso.entriesAt (v : Vdso) (start : Nat) : List (U64 × Sysno) :=
end ProcessImage
end X86.User.Linux
look for `spare` pages more than it uses. -/
low one. -/
meets the other conditions. -/
module
namespace ProcessImage
namespace X86.User.Linux
places that end at `high` or where a range starts. -/
platform name and the random bytes, the vectors, and two alignments. -/
public import X86User.Linux.Execve.Stack
public import X86User.Linux.Mm.Pages
public import X86User.Linux.Signal.Pending
public import X86User.Machine.UserMachine
structure EntryRegs (entry : Nat) (u : UserRegs) : Prop where
structure Fixed : Prop where
structure InterpreterAt (i : Image) : Prop where
structure Launch where
structure ProcessImage where
structure Valid : Prop where
structure VdsoAt (v : Vdso) (page : Nat) : Prop where
structure WellFormed : Prop where
the frame has 440 bytes, and alignment takes up to 78. -/
them lie the platform name (7 bytes) and the 16 random bytes. -/
variable (s : UserMachine interface State)
variable (x : ProcessImage) (boot : Boot) (f : File) (launch : Launch)
