




















            s.setThread i (.running r (delayed := false) (isa (h.cfg.cpu j) r .instruction)))
          s.setThread i (.entering K i saved.user (.fault e)))
        ((.signal i, none), s.setThread i (.entering K i u .signal))
        (s.afterExec i y).setThread i (.inKernel pins (k y.regs)))
        kernel := x, mem := s.mem.land (noticed := false) y.writes })
        mem := enqueueAll s.mem (.thread i) pieces }
        s.afterFork K child j x (s.mem.contents.write junk))
        threads := s.threads.map (Thread.contest (hit.filter y.writes.loc.contains))
      ((), none, { s with mem := dropPrefetched s.mem (drops s.kernel) })
      ((.background, none), s.setThread i ((s.threads.get i).contest [a]))
      ((.background, none), { s with mem := s.mem.addPrefetched (.thread i) a })
      (admit a s.kernel).map fun y => (some a, some (.reply i q a), { s with kernel := y })
      (true, some (.notice i (child.notice (some j) s.kernel)),
      else { s.setThread i .absent with kernel := y.state })
      guardThen (!s.mem.fenced (.thread i)) ((.progress i, y.1), y.2)
      guardThen (K.signalPending (s.seenBy K i).kernel i)
      guardThen (s.mem.drained (.thread i)) ((.progress i, some (.notice i notice)),
      if y.status.isSome then { s with threads := [], status := y.status }
      let m ← serve h s i (.load (dropLoc free (loc.place v)))
      let r : Regs := ⟨u, system, hidden⟩
      let v := Bits.ofNat (8 * loc.length) number
      let y ← answerKernel h K s i x q
      let y ← kernelStep h K (s.seenBy K i) i pins x rest
      pure ((.progress i, none), { s.setThread i (.running r d (k v)) with mem := m })
      pure (y.2.1, y.2.2.setThread i (.inKernel (q.pinsAfter (s.reach K) pins) (k y.1)))
      some ((.delay i, none), s.setThread i (.running r (delayed := true) (k (.pageFault cause))))
      some ((.progress i, none),
      some ((.progress i, none), s.setThread i (.running r d (k (.ok a))))
      { s with
      { s.setThread i (.inKernel { pins with written := filled } (k ())) with
      { s.setThread j child with kernel := x, mem := s.mem.setPrefetched (.thread j) [] })
    (admitted : Option κ) → Bool × Option (Event I) × UserMachine I κ
    (admitted : Option κ) → Option (Bool × Option (Event I) × UserMachine I κ)
    (q : KernelReq I κ) → (q.Ans → KernelProg I κ UserRegs) → Option (UserMachine I κ)
    (q : KernelReq I κ) → Option (q.Ans × Option (Event I) × UserMachine I κ)
    (s : UserMachine I κ)
    (true, some (.notice i (notice j)),
    else some (true, some (.notice i (child.notice none s.kernel)), s)
    guardThen (h.cfg.profile.allows .staleCode)
    guardThen (i != j && (s.threads.get i).pinned.any (s.contests K j a))
    guardThen (I.allows y a) (a, none, s)
    guardThen (isCopy pieces && s.copyingTo i filled (loc.zip bytes) (pieces.flatMap (·.bytes)))
    guardThen (junk.loc.all s.pinnedForWrite.contains)
    guardThen (s.mem.drained (.thread i))
    guardThen (s.status.isNone && s.accepts K a) ((.background, some (.act a)),
    guardThen (v == old || s.holdsUnpinned (loc.place v)) (v, r, m)
    guardThen (y.status.isSome || s.mem.drained (.thread i)) (y.notice.map (.notice i),
    if child.inModel then fork K s i child x.junk (child.join s.threads.length s.kernel)
    K.Loads (s.seenBy K i).kernel i g y
    K.MayReach (s.seenBy K i).kernel acc.kind la a
    KernelProg I κ UserRegs → Option (Option (Event I) × UserMachine I κ)
    let _ ← serve h s i (.load ((s.loc K (.word32 a .read)).place v))
    let a ← ((s.seenBy K i).space K).lookup .execute la
    let a ← x.choice y
    let call := Thread.entering K i (syscallContext saved r) .syscall
    let filled := loc ++ pins.written
    let input := s.input i junk (s.threads.get i).pinned.reverse
    let j := s.threads.length
    let j := s.threads.length
    let loc := s.loc K (.forStore a bytes)
    let loc := s.loc K (.forStore a bytes)
    let m ← serve h s i (.rmw .lock ((s.loc K (.word32 a .write)).change old new.1))
    let m ← serve h s i (.rmw who (loc.change old (f old)))
    let m ← X86.Interp.propagate h.cfg.profile s.mem (.thread i) k
    let m ← X86.Interp.repeatStore h.cfg.profile s.mem (.thread i) k
    let new := f (old, s.kernel)
    let old := Bits.ofNat 32 x.number
    let old := s.mem.contents.read (8 * loc.length) loc
    let v := Bits.ofNat (8 * loc.length) x.number
    let v := Bits.ofNat (8 * loc.length) x.number
    let v := Bits.ofNat 32 x.number
    let x ← y.next[k]?
    let y := K.effectOf s.kernel a
    let y := last s.kernel
    let y ← answer h K (s.seenBy K i) i saved x q
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match s.threads.get i with
    match x.pieces with
    match x.reply q with
    Prog Regs → Option (StepLabel I × UserMachine I κ)
    pure ((), none, { s with mem := ← serve h s i (.store .plain (loc.zip bytes)) })
    pure ((.background, none), { s with mem := m })
    pure ((.background, none), { s with mem := m })
    pure ((.background, some (.request i (I.changed (← s.disturbed i) input))), s)
    pure ((.progress i, none), { s.setThread i (.running y.2.1 d (k y.1)) with mem := y.2.2 })
    pure ((old, s.kernel), none, { s with kernel := new.2, mem := m })
    pure (v, none, { s with kernel := f v s.kernel })
    pure (v, r, ← serve h s i (.load (loc.place v)))
    pure (x.code, r, ← X86.Interp.serveFetch h.cfg.profile s.mem (.thread i) loc x.code x.number)
    some ((.background, none), { s with mem := s.mem.setPrefetched (.thread i) [] })
    some ((.commit i, none), s.setThread i (if r.inUserMode then .ready r.user else call))
    some ((if d then .delay i else .commit i, none),
    some (spawn s i notice (.born child hold) (admit s.threads.length s.kernel))
    StepLabel I × UserMachine I κ :=
    ThreadMode h (K.hasTiles (s.seenBy K i).kernel i) system ∧ NothingPending hidden
    | .inKernel pins (.ask (.exec _ notice) k) =>
    | .inKernel pins rest => do
    | .ready u =>
    | .ready u =>
    | .ready u => some ((.delay i, none), s.setThread i (.entering K i u .interrupt))
    | .running r _ (.ask (.translate _ _) k) =>
    | .running r d (.ask (.load loc) k) => do
    | .running r d (.ask (.translate _ _) k) =>
    | .running saved d rest => execute h K s i saved d x rest
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | _ => none
    | none => do
    | none => guardThen (ready s.kernel) (none, none, s)
    | some a =>
    | some pieces => do return (none, ← copyOut K s i pins pieces q k)
  ((.progress i, some (.sample i x (x.value r a))), s.setThread i (.running r d (k a)))
  choice : (c : I.Choice) → Option (I.Answer c)
  code : Option (List Byte)
  flag : Bool
  junk : Bytes
  number : Nat
  number : Nat
  pieces : Option (List BufferEntry)
  register : Option U64
  reply : (q : I.Request) → Option (I.Reply q)
  X86.Interp.serveMemory h.cfg.profile s.mem (.thread i) 0 e
  | .act a k hit => do
  | .any bound => guardThen (x.number ≤ᵇ bound) (x.number, r, s.mem)
  | .ask (.platform .clock) k => some (sample s i saved d .tsc k x.number)
  | .ask (.platform .random) k => some (sample s i saved d .random k x.register)
  | .ask q k =>
  | .ask q k => do
  | .block ready => guardThen (ready s.kernel) ((), none, s)
  | .changeTlb _ => some ((), r, s.mem)
  | .choice d => guardThen ((h.cfg.profile d).admits x.flag) (x.flag, r, s.mem)
  | .choose y => do
  | .contest i j a =>
  | .drain => guardThen (s.mem.drained (.thread i)) ((), none, s)
  | .drainOther thread => guardThen (s.drained thread) ((), none, s)
  | .exec _ _ => none
  | .exec i y =>
  | .exec i y => ∀ pins g x k, s.threads.get i = .inKernel pins (.ask (.exec g x) k) →
  | .execute i x =>
  | .exit (.fail _) | .exit .unmodelled => none
  | .exit (.raise e) =>
  | .exit (.thread last) =>
  | .exit _ => none
  | .fence f => do return ((), r, ← serve h s i (.fence f))
  | .fetch loc => do
  | .flushCode drops =>
  | .forget i =>
  | .fork child =>
  | .getModify f => some (s.kernel, none, { s with kernel := f s.kernel })
  | .interrupt i =>
  | .kernel i x =>
  | .load a f => do
  | .load loc => do
  | .loadUnknown i free _ => ∀ a, a ∈ free → (s.seenBy K i).Unknown K a
  | .loadUnknown i free number =>
  | .notify what => some ((), some (.notice i what), s)
  | .pageFault i cause =>
  | .peek buffer => some ((s.peek K i buffer, s.kernel), none, s)
  | .persist f => some ((), f r, s.mem)
  | .pin _ | .unpin _ => some ((), none, s)
  | .pinLoose buffer => some (s.input i x.junk [⟨buffer, s.loc K buffer, true⟩], none, s)
  | .pinRead buffer => some ((s.loc K buffer).map (s.memView i).get, none, s)
  | .platform q => do return (← answerPlatform h x q, r, s.mem)
  | .prefetch i la => do
  | .propagate i k => do
  | .readApic | .writeApic _ | .translatePhysical _ _ | .virt _ => none
  | .readMsr index => guardThen (h.admitsMsr index x.register) x.register
  | .receive q admit ready =>
  | .repeatStore i k => do
  | .reread i junk => do
  | .ret r =>
  | .ret u => some (none, s.setThread i (.ready u))
  | .rmw a f => do
  | .rmw who loc f => do
  | .scanNonzero f => some ((), none, { s with kernel := f (s.nonzero i) s.kernel })
  | .send q f => some ((), some (.request i q), { s with kernel := f s.kernel })
  | .signal i =>
  | .spawn notice admit child hold =>
  | .start i _ system hidden =>
  | .start i j system hidden =>
  | .store a bytes => do
  | .store a bytes, k =>
  | .store kind bytes => do return ((), r, ← serve h s i (.store kind bytes))
  | .stutter => some ((.background, none), s)
  | .translate la acc => some ((s.space K).translate la acc, r, s.mem)
  | .unpromised i a =>
  | .unpromised i a => ∀ r d la acc k, s.threads.get i = .running r d (.ask (.translate la acc) k) →
  | _ => none
  | _ => True
  | _, _ => none
  | act (a : I.Act) (k : Nat) (hit : Loc)
  | contest (i j : Nat) (a : PAddr)
  | exec (i : Nat) (y : NewImage κ)
  | execute (i : Nat) (x : UserOracle)
  | forget (i : Nat)
  | interrupt (i : Nat)
  | kernel (i : Nat) (x : KernelOracle I)
  | loadUnknown (i : Nat) (free : Loc) (v : Nat)
  | none => (false, none, s)
  | none => some (false, none, s)
  | pageFault (i : Nat) (cause : PageFaultCause)
  | prefetch (i : Nat) (la : Nat)
  | propagate (i k : Nat)
  | repeatStore (i k : Nat)
  | reread (i : Nat) (junk : Bytes)
  | signal (i : Nat)
  | some x =>
  | some x =>
  | start (i : Nat) (j : Fin (lastCore + 1)) (system : SystemRegs) (hidden : HiddenRegs)
  | stutter
  | unpromised (i : Nat) (a : PAddr)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An executable form of the steps of a process. A `UserMachineAction` resolves all the
/-- An answer for each kind of request of an instruction. -/
/-- An answer for each kind of step in the kernel. -/
/-- What `next` does not check: the registers the kernel supplies, what lies outside the space,
@[expose] public section
and new programs. -/
def answer (r : Regs) (x : UserOracle) : (q : Req) → Option (q.Ans × Regs × Memory Nat)
def answerKernel (x : KernelOracle I) :
def answerPlatform (x : UserOracle) : (q : PlatformReq) → Option q.Ans
def copyOut (pins : Pins) (pieces : List BufferEntry) :
def execute (saved : Regs) (d : Bool) (x : UserOracle) :
def fork (child : ForkChild I κ) (junk : Bytes) :
def kernelStep (pins : Pins) (x : KernelOracle I) :
def next : UserMachineAction h.lastCore I κ → Option (StepLabel I × UserMachine I κ)
def sample (r : Regs) (d : Bool) (x : SampleSource) (k : x.req.Ans → Prog Regs) (a : x.req.Ans) :
def serve (e : MemEvent) : Option (Memory Nat) :=
def spawn (notice : Nat → I.Notice) (child : Thread I κ) :
def UserMachineAction.Valid : UserMachineAction h.lastCore I κ → Prop
end Interp
end X86.User
inductive UserMachineAction (lastCore : Nat) (I : Interface) (κ : Type)
module
namespace Interp
namespace X86.User
nondeterminism of one step, and `next` checks it and computes the step. -/
public import X86.Exec.Interp
public import X86User.Exec.Compiled
structure KernelOracle (I : Interface) where
structure UserOracle where
variable (i : Nat)
variable {I : Interface} {κ : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
