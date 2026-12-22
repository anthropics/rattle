


































      returning i taken (withSeed u (drawRandom (r .rdi) (r .rsi) (r .rdx)))
      { y with interruptedVdso := y.interruptedVdso.filter (·.address != s.address) }
    !x.sharedAt start.toNat size && buffers.all (disjointFrom start size)
    && !(call == .gettimeofday && buffers.length == 2)
    ([.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] ++ apxGprs)
    (spared : List Nat) (x : State) (signal : UserRegs → M UserRegs) : M UserRegs := do
    ++ apxGprs.map v.gpr.get
    askUninterruptibly .getrandom (row.result.allows [a, size]) args
    copyOutAny low (most - room)
    demand ((← vdsoSnapshot s.regs v (word 0) ((List.range' 2 (word 1)).map word) x) == s.bytes)
    else describeSeed u
    enterVdso i { v with rip := s.regs.rip, gpr := s.regs.gpr } x
    forM (fun b => copyOutAny b.start b.size) (outsidePages spared buffers)
    forM borrowFreed (pages.filter (· == page))
    given [if drawsRandom u call then (.rdi, (u.gpr.get .rsi).toNat) else (.rcx, 64)]
    if drawsRandom u call then
    if s.1 == place then s.2.isNone else PageRange.disjoint ⟨s.1, seedBytes⟩ ⟨place, seedBytes⟩)
    interruptVdso u call buffers room spared y (deliverSignal i)
    interruptVdso u call buffers room spared y (signalPageFault i · la .write y.mm)
    let any ← clobberRegs inside (sigcontextGprs.dropLast ++ apxGprs)
    let bytes ← vdsoSnapshot u v room spared x
    let la := stack.start + Bits.ofNat 64 (← choose (.upTo (x.boot.vdsoStack - above - 1)))
    let lost ← anyBits 1280
    let low := fun (v : VReg) => (u.vec.get v).splice 0 (lost.slice (128 * v.toNat) 128)
    let page := pages.getD (← choose (.index (pages.length - 1))) 0
    let result ← toWord (vdsoBody i u call taken)
    let s ← orUnmodelled (x.interruptedVdso.find? (·.address == v.gpr.get .rsp))
    let used := min depth room
    let v := keepCalleeSaved u any (← pinRead (u.gpr.get .rsp - Bits.ofNat 64 used) used)
    let word := fun k => (u64At s.bytes (8 * k)).toNat
    m.state == .droppable && m.writable && a % pageBytes + seedBytes ≤ᵇ pageBytes
    modifyState fun y =>
    modifyState fun y => { y with interruptedVdso := insertSaved ⟨sp, bytes, u⟩ y.interruptedVdso }
    notify (.vdsoInterrupted call)
    pinOutputs args
    pure most
    pure { u with vec := .ofFn fun v => if v.toNat <ᵇ 10 then low v else u.vec.get v }
    returnWritten taken
    returnWritten taken
    reuseFreed (pageOf low)
    signal v
    some ((sizes.map fun x => Buffer.mk (u.gpr.get x.1) x.2 .write).filter (·.start != 0#64))
    takeFreed (pages.filter (· != page)) left
    vdsoReturn i u rip result
    void (growVdsoStack stack.start room most)
    when (!spared.isEmpty) (void (unlessGroupExit i))
    when (drawsRandom u call) (void (withSeed u (pure 0#64)))
    when (x.unreached stack) do store start (← choose (.bytes above))
    when refused do demand ((← get).mustFault .write stack.start)
    { x with seeds := (place, user) :: x.seeds.filter (·.1 != place) }
    ⟨u.gpr.get .rsp - Bits.ofNat 64 x.boot.vdsoStack, x.boot.vdsoStack + 8, .write⟩
  ((x.pages.get (a / pageBytes)).filter holds).map (·.frame * pageBytes + a % pageBytes)
  (buffers.filter (·.size ≤ᵇ MAX_RW_COUNT)).flatMap x.freedUnder
  avoid stack.start stack.size && avoid area rseqAreaBytes && disjointFrom area rseqAreaBytes stack
  call == .getrandom && (u.gpr.get .r8).toNat == seedBytes
  demand (!refused || y.mustFault .write stack.start)
  demand ((← getModifyState (mark (some a.toNat))).seeds.all fun s =>
  demand ([Sysno.time, .getcpu].contains call || (t.seccomp call.number args).isNone)
  demand (r .rdi == 0#64 && r .rsi == 0#64 && (r .rdx).field 0 32 == 0 && ~~~r .r8 == 0#64)
  demand (x.isUserAddress rip)
  demand (x.vdsoApart stack area buffers && !(u.flags.df || u.systemFlags.tf || u.systemFlags.ac))
  demandUnfiltered call (u.gpr.get .rdi) (y.task i)
  else
  else
  else
  else (buffers.flatMap splitByPage).filter fun r => !pages.contains (pageOf r.start)
  else if refused && (← chance .partialWrite) then
  else if ← chance .partialWrite then
  else pure room
  else pure u
  else { v with gpr := calleeSaved.foldl (fun t g => t.set g (u.gpr.get g)) v.gpr }
  ensuring c (modifyState (mark none))
  forM (fun b => pin b.start b.size) (outsidePages pages buffers)
  if (u.gpr.get .rsp).field 0 3 != 0 || calleeSaved.all found then v
  if (x.vdsoEntries.lookup rip).isSome then signal u
  if (x.vdsoEntries.lookup v.rip).isSome then enterVdso i v x
  if (← boundedChance i call .insideVdso) && y.signalPending i then
  if drawsRandom u call then
  if pages.isEmpty then buffers
  if pages.isEmpty then pure [] else takeFreed pages (← choose (.upTo pages.length))
  if room == most then pure room
  let a := u.gpr.get .rcx
  let above := if freed || refused then (u.gpr.get .rsp).field 0 12 else x.boot.vdsoStack
  let any ← mapM (fun _ => anyBits 64) (List.range 6)
  let area := (x.task i).rseq
  let args := [room, .value size, .value (Param.int.truncate flags)]
  let args := if clock then first :: any.drop 1 else any
  let ask := returning i taken (external i call [r .rdi, r .rsi])
  let avoid := fun (start : U64) (size : Nat) =>
  let buffers := outsidePages spared (((x.vdsoEntries.lookup u.rip).bind (vdsoBuffers u)).getD [])
  let buffers ← orUnmodelled (vdsoBuffers u call)
  let bytes ← mapM pinReadBuffer (⟨Bits.ofNat 64 low, top - low, .write⟩ :: buffers)
  let call ← orUnmodelled (x.vdsoEntries.lookup caller.rip)
  let clock := [Sysno.clock_gettime, .clock_getres].contains call && first.toNat ≤ᵇ CLOCK_AUX_LAST
  let depth ← choose (.upTo x.boot.vdsoStack)
  let found := fun g => (sigcontextGprs.map v.gpr.get ++ words).contains (u.gpr.get g)
  let freed := x.lazyFree (pageOf stack.start) && pages.isEmpty
  let given := fun (sizes : List (Gpr × Nat)) =>
  let gpr := (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).set .rax result
  let holds := fun (m : UserPage) =>
  let inside := { u with rip := rip, gpr := u.gpr.set .rsp sp, flags := (← anyFlags) }
  let low := max ((v.gpr.get .rsp).toNat - redZone.toNat) (top - 8 - room)
  let mark := fun user (x : State) =>
  let most := if refused then above else x.boot.vdsoStack
  let pages := x.freedToFill buffers
  let place ← orUnmodelled ((← get).seed a.toNat)
  let r := u.gpr.get
  let r := u.gpr.get
  let refused := x.mustFault .write stack.start && !x.unreached stack
  let reply ← fillingFreed (← getMm) (outputs args) (row.filled args) do
  let result ← toWord c
  let rip := u64At (← request (.pinRead ⟨start, above + 8, .write⟩)) above
  let rip := x.vdso.address + Bits.ofNat 64 (← choose (.upTo (x.vdso.count * pageBytes - 1)))
  let room ← growVdsoStack stack.start above most
  let room ← Param.marshal [a, size] a ⟨a, size.toNat, .write⟩ (.outReceived 1)
  let row := Signature.lockless .getrandom (.cutWith [EINTR] (.sameOrPages 1)) []
  let sp := u.gpr.get .rsp - Bits.ofNat 64 depth
  let spared ← spareFreed pages
  let stack : Buffer :=
  let start := u.gpr.get .rsp - Bits.ofNat 64 above
  let steady := { v with systemFlags.rf := false }
  let taken := pages.filter (!spared.contains ·)
  let told := [Bits.ofNat 64 seedBytes, readWrite, MAP_DROPPABLE ||| MAP_ANONYMOUS]
  let top := (u.gpr.get .rsp).toNat + 8
  let u ← loseVectors caller call
  let v ← clobberRegs { u with rip := rip, gpr := gpr, flags := (← anyFlags) }
  let words := (List.range (used.length / 8)).map fun k => u64At used (used.length % 8 + 8 * k)
  let words := (room :: spared.length :: spared).map (Bits.ofNat 64) ++ sigcontextWords steady
  let y ← get
  match call with
  match call with
  ofWord reply.result
  onFail (ensuring c (returnWritten taken)) fun _ => void (unlessGroupExit i)
  pure ((← anyBits 32) ++ result.slice 0 32)
  pure (words.flatMap Bits.toBytes ++ bytes.flatten)
  returnLive i v (← get)
  returnZero (copyOut (r .rcx) (told.flatMap (·.toBytes.take 4) ++ Bits.toBytes 0#416))
  store start (← choose (.bytes above))
  when (area != 0#64) (pinRseqArea i area (x.task i).rseqLen)
  | .clock_getres => given [(.rsi, 16)]
  | .clock_gettime => some [⟨u.gpr.get .rsi, 16, .write⟩]
  | .getcpu => given [(.rdi, 4), (.rsi, 4)]
  | .getrandom =>
  | .getrandom =>
  | .gettimeofday => given [(.rdi, 16), (.rsi, 8)]
  | .succ left => do
  | .time => given [(.rdi, 8)]
  | .time | .getcpu => ask
  | .zero => pure pages
  | [] => pure u
  | _ => asInt ask
  | _ => none
  | g :: rest => do clobberRegs { u with gpr := u.gpr.set g (← anyBits 64) } rest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Calls -/
/-! ## Random bytes -/
/-! The functions of the vDSO, the library that Linux maps into a process. Each counts as a stay in
/-- A call for random bytes, which has the size of a seed in R8. -/
/-- A failure comes from a system call, which does not return in a dying process. -/
/-- A function other than `time` and `getcpu` may make the call that it stands for, which filters
/-- A function that has kept to `room` bytes above a freed page may now write that page, from `low`
/-- A signal finds the thread anywhere in the pages of the vDSO, with the buffers half written and
/-- All ones in R8 asks for the size of a seed, and the rights and flags with which to map it. -/
/-- Borrow some of these pages, which then count as written. The result is the others. -/
/-- Drawing uses XMM0 to XMM9. -/
/-- Freed pages may lie under the stack or else, but for `describeSeed`, under buffers. In a dying
/-- If the stack is aligned, each value that the caller `u` gets back is in a register of `v` or in
/-- More may be written than the result says. -/
/-- The arithmetic flags and the registers that a callee need not keep are lost. This is user code,
/-- The buffers avoid the function's stack and the `rseq` area. Both are private, and apart. -/
/-- The buffers that a function fills. Null is no buffer, but for `clock_gettime`. -/
/-- The freed pages under buffers that can be filled to their end. -/
/-- The parts that lie in other pages. -/
/-- The place of a seed that lies within a droppable page. -/
/-- The seed overlaps no other and serves one thread at a time. -/
/-- The size of a seed, the state that `getrandom` keeps in memory of the process. -/
/-- The thread must enter a function or go on with a stopped one, which counts as calling it again,
/-- The upper half of the result is lost. -/
/-- What a stopped function needs to go on: its registers `v`, its buffers outside the pages that it
@[expose] public section
`spared`, and its stack within the `room` below that of its caller `u`. The first words are `room`,
a word of the stack `used` so far, or else none has moved. -/
almost anything in the general registers but RSP. The trace shows that the call has begun. At an
def anyFlags : M Flags := do return { Flags.ofBits (← anyBits 64) with df := false }
def apxGprs : List Gpr := (List.range 16).map extendedGpr
def asInt (c : M U64) : M U64 := do
def calleeSaved : List Gpr := [.rbx, .rbp, .r12, .r13, .r14, .r15]
def clobberRegs (u : UserRegs) : List Gpr → M UserRegs
def demandUnfiltered (call : Sysno) (first : U64) (t : KernelTask) : M Unit := do
def describeSeed (u : UserRegs) : M U64 := do
def drawRandom (a size flags : U64) : M U64 := do
def drawsRandom (u : UserRegs) (call : Sysno) : Bool :=
def enterVdso (i : Nat) (caller : UserRegs) (x : State) : M UserRegs := do
def growVdsoStack (low : U64) (room most : Nat) : M Nat := do
def interruptVdso (u : UserRegs) (call : Sysno) (buffers : List Buffer) (room : Nat)
def keepCalleeSaved (u v : UserRegs) (used : List Byte) : UserRegs :=
def loseVectors (u : UserRegs) (call : Sysno) : M UserRegs := do
def MmState.freedToFill (x : MmState) (buffers : List Buffer) : List Nat :=
def MmState.vdsoApart (x : MmState) (stack : Buffer) (area : U64) (buffers : List Buffer) : Bool :=
def outsidePages (pages : List Nat) (buffers : List Buffer) : List Buffer :=
def returning (i : Nat) (taken : List Nat) (c : M U64) : M U64 :=
def returnWritten (pages : List Nat) : M Unit := forM (returnFreed fun _ => true) pages
def runVdso (i : Nat) (v : UserRegs) (x : State) : M UserRegs := do
def seedBytes : Nat := 144
def spareFreed (pages : List Nat) : M (List Nat) := do
def State.seed (x : State) (a : Nat) : Option Nat :=
def takeFreed (pages : List Nat) : (left : Nat) → M (List Nat)
def vdsoBody (i : Nat) (u : UserRegs) (call : Sysno) (taken : List Nat) : M U64 :=
def vdsoBuffers (u : UserRegs) (call : Sysno) : Option (List Buffer) :=
def vdsoReturn (i : Nat) (u : UserRegs) (rip result : U64) : M UserRegs := do
def vdsoSnapshot (u v : UserRegs) (room : Nat) (spared : List Nat) (x : State) : M (List Byte) := do
def withSeed (u : UserRegs) (c : M U64) : M U64 := do
end X86.User.Linux
entry point it has not, and the signal finds the registers of the caller. -/
module
must pass whatever its arguments. A clock up to `CLOCK_AUX_LAST` is passed on as it is. -/
namespace X86.User.Linux
once. -/
One that asks for time and zone may use more stack between the two. If the lower page of its stack
open Insn
process, a function returns only if it writes the latter. A signal does not stop it every time.
public import X86User.Linux.Signal.Fault
refuses, and goes on doing so, it keeps to the upper one or faults. It may reach new stack late. -/
so it returns even in a dying process. -/
the kernel, from its first instruction to its return. -/
the number of those pages, and the pages. -/
up. The result is the new room. -/
