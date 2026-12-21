























          kernel := x, mem := s.mem.setPrefetched (.thread j) [] }
          mem := enqueueAll s.mem (.thread i) pieces }
          s.threads.map (Thread.contest (hit.filter (K.effectOf s.kernel a).writes.loc.contains))
        (.entering K i (syscallContext saved r) .syscall) s.mem
        (.entering K i r.user (.fault e)) s.mem
        (.entering K i r.user (.fault e)) s.mem
        (.progress i, some (.sample i x (x.value r a))) (.running r d (k a)) s.mem
        (.rmw .lock ((s.loc K (.word32 a .write)).change old (f (old, s.kernel)).1)) m) :
        (.running r (delayed := false) (isa (h.cfg.cpu j) r .instruction)) s.mem
        (.running r (delayed := true) (k (.pageFault cause))) s.mem
        (I.changed q (s.input i junk (s.threads.get i).pinned.reverse)))) s
        (s.afterFork K child j x (s.mem.contents.write junk))
        (t.setThread i (.inKernel (q.pinsAfter (s.reach K) pins) (k a)))
        kernel := x
        mem := s.mem.land (noticed := false) (K.effectOf s.kernel a).writes }
        threads :=
        { s with kernel := (f (old, s.kernel)).2, mem := m }
        { s with mem := dropPrefetched s.mem (drops s.kernel) }
        { s with threads := [], status := some status }
        { s.setThread i (.inKernel { pins with written := loc ++ pins.written } (k ())) with
        { s.setThread i .absent with kernel := (last s.kernel).state }
        { s.setThread j (.born child hold) with
      (admits : s.accepts K a) (hit : Loc) :
      (answer : UserAnswer h K s i r q a r' m) :
      (any : ∀ a, a ∈ free → s.Unknown K a)
      (can : s.CanStart child.join j x) (pinned : junk.loc.all s.pinnedForWrite.contains) :
      (cannot : child.join s.threads.length s.kernel = none) :
      (cause : PageFaultCause) :
      (code : ((s.seenBy K i).space K).lookup .execute la = some a) :
      (copy : isCopy pieces)
      (drained : s.mem.drained (.thread i)) :
      (drained : s.mem.drained (.thread i)) :
      (known : s.holdsUnpinned (loc.place v)) : UserAnswer i r (.rmw who loc f) v r m
      (mode : ThreadMode h (K.hasTiles s.kernel i) r.system) (settled : NothingPending r.hidden) :
      (now : s.threads.get i = old) (step : UserStep isa h K (s.seenBy K i) i old l new m) :
      (old : loc.Value) (served : s.Serves h i (.rmw who (loc.change old (f old))) m)
      (over : (last s.kernel).status = some status) :
      (pieces : List BufferEntry) (target : loc = s.loc K (.forStore a bytes))
      (race : (s.threads.get i).pinned.any (s.contests K j a)) :
      (released : ready s.kernel) : KernelAnswer i (.receive q admit ready) none none s
      (same : s.copyingTo i (loc ++ pins.written) (loc.zip bytes) (pieces.flatMap (·.bytes))) :
      (served : s.Serves h i
      (served : s.Serves h i (.fetch loc b) m) : UserAnswer i r (.fetch loc) b r m
      (served : s.Serves h i (.load ((s.loc K (.word32 a .read)).place v)) s.mem) :
      (served : s.Serves h i (.load (dropLoc free (loc.place v))) m) :
      (served : s.Serves h i (.store .plain ((s.loc K (.forStore a bytes)).zip bytes)) m) :
      (served : s.Serves h i (.store kind bytes) m) : UserAnswer i r (.store kind bytes) () r m
      (unfenced : s.mem.fenced (.thread i) = false) : Step (.progress i, e) t
      (work : KernelStep h K (s.seenBy K i) i pins rest e t)
      KernelAnswer i (.block ready) () none s
      KernelAnswer i (.choose x) a none s
      KernelAnswer i (.drainOther thread) () none s
      KernelAnswer i (.exec g notice) y.regs (some (.notice i notice)) (s.afterExec i y)
      KernelAnswer i (.flushCode drops) () none
      KernelAnswer i (.fork child) false none s
      KernelAnswer i (.fork child) true (some (.notice i (child.notice (some j) s.kernel)))
      KernelAnswer i (.fork child) true (some (.notice i (child.notice none s.kernel))) s
      KernelAnswer i (.getModify f) s.kernel none { s with kernel := f s.kernel }
      KernelAnswer i (.load a f) v none { s with kernel := f v s.kernel }
      KernelAnswer i (.pinLoose buffer) (s.input i junk [⟨buffer, s.loc K buffer, true⟩]) none s
      KernelAnswer i (.pinRead buffer) ((s.loc K buffer).map (s.memView i).get) none s
      KernelAnswer i (.receive q admit ready) (some a) (some (.reply i q a)) { s with kernel := x }
      KernelAnswer i (.rmw a f) (old, s.kernel) none
      KernelAnswer i (.scanNonzero f) () none { s with kernel := f (s.nonzero i) s.kernel }
      KernelAnswer i (.send q f) () (some (.request i q)) { s with kernel := f s.kernel }
      KernelAnswer i (.spawn notice admit child hold) false none s
      KernelAnswer i (.spawn notice admit child hold) true (some (.notice i (notice j)))
      KernelAnswer i (.store a bytes) () none { s with mem := m }
      KernelStep i pins (.ask (.store a bytes) k) none
      KernelStep i pins (.ask q k) e
      KernelStep i pins (.exit (.thread last)) ((last s.kernel).notice.map (.notice i))
      KernelStep i pins (.exit (.thread last)) ((last s.kernel).notice.map (.notice i))
      Step (.background, none) (s.setThread i ((s.threads.get i).contest [a]))
      Step (.background, none) { s with mem := m }
      Step (.background, none) { s with mem := s.mem.addPrefetched (.thread i) a }
      Step (.background, none) { s with mem := s.mem.setPrefetched (.thread i) [] }
      Step (.background, some (.act a)) { s with
      Step (.background, some (.request i
      Step l { s.setThread i new with mem := m }
      UserAnswer i r (.choice d) b r s.mem
      UserAnswer i r (.fence f) () r m
      UserAnswer i r (.load loc) v r m
      UserAnswer i r (.platform (.readMsr index)) v r s.mem
      UserAnswer i r (.translate la acc) ((s.space K).translate la acc) r s.mem
      UserAnswer i r (.translate la acc) (.ok a) r s.mem
      UserStep i (.ready r.user) (.progress i, none)
      UserStep i (.ready u) (.delay i, none) (.entering K i u .interrupt) s.mem
      UserStep i (.ready u) (.signal i, none) (.entering K i u .signal) s.mem
      UserStep i (.running r (delayed := false) (.exit (.raise e))) (.commit i, none)
      UserStep i (.running r (delayed := true) (.exit (.raise e))) (.delay i, none)
      UserStep i (.running r d (.ask (.platform x.req) k))
      UserStep i (.running r d (.ask (.translate la acc) k)) (.delay i, none)
      UserStep i (.running r d (.ask q k)) (.progress i, none) (.running r' d (k a)) m
      UserStep i (.running saved d (.ret r)) (.commit i, none)
      UserStep i (.running saved d (.ret r)) (.commit i, none) (.ready r.user) s.mem
      {e : Option (Event I)} {t : UserMachine I κ} (answer : KernelAnswer h K s i q a e t) :
      {hold : Option (κ → Bool)} (cannot : admit s.threads.length s.kernel = none) :
      {hold : Option (κ → Bool)} {j : Nat} {x : κ} (can : s.CanStart admit j x) :
      {t : UserMachine I κ} (inside : s.threads.get i = .inKernel pins rest)
      {x : κ} (admitted : admit a s.kernel = some x) :
      | .device d => held.get (.device d) }
      | .processor j => (held.get (.thread j)).filter fun x => !drops j (x.addr / pageBytes)
      || ((s.threads.get i).contested.contains a && !parts.loc.contains a))
    && !pieces.getLast?.any (·.isWrite .string)
    (q : KernelReq I κ) → q.Ans → Option (Event I) → UserMachine I κ → Prop
    (s : UserMachine I κ)
    contents := .ofFn fun a => if filled a then new.get (a - first * pageBytes) else old.get a }
    held.contains a && loc.contains a && (byteAfter a old parts == byteAfter a old whole
    kernel := x, mem := (fillFrames s.mem count count source).setPrefetched (.thread j) [] }
    kernel := y.state
    KernelProg I κ UserRegs → Option (Event I) → UserMachine I κ → Prop
    let old := (s.memView i).get a
    mem := (fillFrames s.mem y.firstFrame y.frames y.contents).setPrefetched (.thread i) [] }
    prefetched := .ofFn fun
    UserMachine I κ :=
  (whole.loc ++ parts.loc).all fun a =>
  /-- A buffered store lands, or a fence leaves the buffer. -/
  /-- A store to pinned bytes may be made in pieces, which may also write what was filled before.
  /-- A thread drops the code fetched early, as when it moves to another processor. -/
  /-- An `unspecified` access may succeed. -/
  /-- An interrupt, or a fault of paging (`UserStep.pageFault`). -/
  /-- Any translation may fault, as when the kernel has paged the memory out. -/
  /-- Each instruction may run on another processor. -/
  /-- Entering the kernel because `Kernel.signalPending` holds. -/
  /-- The answer is anything in bytes that are `Unknown`. -/
  /-- The answer is anything in bytes that the kernel may be filling. -/
  /-- The copy has anything in bytes that a call may be writing. -/
  /-- The end of an instruction, or of one attempt at it. A fault counts unless it is delayed. -/
  /-- The first return to user code drops what was fetched early. -/
  /-- The kernel loads from memory before it acts, so it waits for a buffered MFENCE. -/
  /-- The processor of a thread fetches code early, and may run it after memory has changed. -/
  /-- The stores of the old program reach memory first. -/
  /-- The world acts. Bytes that it writes may be contested. -/
  /-- The world answers RDTSC and RDRAND. -/
  /-- The world hears what the call now finds, any number of times. -/
  /-- Thread `j` may write a byte under a loose pin of thread `i`. -/
  Junk may come first, and bytes that keep their value or are contested may be left out. -/
  let count := child.copied s.kernel
  let filled := fun a => first ≤ᵇ a / pageBytes && a / pageBytes <ᵇ first + count
  let held := (s.threads.get i).pinnedForWrite
  let held := m.prefetched
  let old := m.contents
  pieces.all (fun e => e.isWrite .plain || e.isWrite .string || e.isFence .endString)
  pieces.foldl (fun m e => { m.enqueue i e with prefetched := m.markMissed e.bytes }) m
  { m with
  { m with
  { s with
  { s.setThread j (.inKernel .empty (K.enter j child.regs .forked)) with
  | .random => .random
  | .random, v => v
  | .tsc => .clock
  | .tsc, time => r.timeStamp time
  | act {a : I.Act} {x : κ} (next : x ∈ (K.effectOf s.kernel a).next) (running : s.status = none)
  | answer {q : KernelReq I κ} {k : q.Ans → KernelProg I κ UserRegs} {a : q.Ans}
  | answer {r r' : Regs} {d : Bool} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {m : Memory Nat}
  | any {bound v : Nat} (within : v ≤ bound) : UserAnswer i r (.any bound) v r s.mem
  | background
  | changeTlb {v : TlbOp} : UserAnswer i r (.changeTlb v) () r s.mem
  | choice {d : Choice} {b : Bool} (ok : (h.cfg.profile d).admits b) :
  | choose {x : I.Choice} {a : I.Answer x} (allowed : I.allows x a) :
  | commit (i : Nat)
  | commit {saved r : Regs} {d : Bool} (user : r.inUserMode) :
  | contest {i j : Nat} (a : PAddr) (other : i ≠ j)
  | copyOut {a : U64} {bytes : List Byte} {k : Unit → KernelProg I κ UserRegs} {loc : Loc}
  | delay (i : Nat)
  | delayedFault {r : Regs} {e : Exception} :
  | drain (drained : s.mem.drained (.thread i)) : KernelAnswer i .drain () none s
  | drainOther {thread : Nat} (drained : s.drained thread) :
  | endAll {last : κ → ThreadEnd I κ} {status : I.Status}
  | endThread {last : κ → ThreadEnd I κ} (goesOn : (last s.kernel).status = none)
  | exec {g : I.Program} {notice : I.Notice} (y : NewImage κ) (loads : K.Loads s.kernel i g y)
  | fault {r : Regs} {e : Exception} :
  | fence {f : Fence} {m : Memory Nat} (served : s.Serves h i (.fence f) m) :
  | fetch {loc : Loc} {b : Option (List Byte)} {m : Memory Nat}
  | flushCode {drops : κ → Nat → Nat → Bool} (drained : s.mem.drained (.thread i)) :
  | forget (i : Nat) :
  | fork {child : ForkChild I κ} {j : Nat} {x : κ} (junk : Bytes) (inModel : child.inModel)
  | forkOutside {child : ForkChild I κ} (outside : child.inModel = false) :
  | getModify {f : κ → κ} :
  | interrupt {u : UserRegs} :
  | kernel {i : Nat} {pins : Pins} {rest : KernelProg I κ UserRegs} {e : Option (Event I)}
  | load {a : U64} {f : Bits 32 → κ → κ} {v : Bits 32}
  | load {loc : Loc} {v : loc.Value} {m : Memory Nat} (free : Loc)
  | memory {i : Nat} {m : Memory Nat} (step : Memory.Internal h.cfg.profile s.mem (.thread i) m) :
  | noFork {child : ForkChild I κ} (inModel : child.inModel)
  | noReply {q : I.Request} {admit : I.Reply q → κ → Option κ} {ready : κ → Bool}
  | noSpawn {notice : Nat → I.Notice} {admit : Nat → κ → Option κ} {child : UserRegs}
  | notify {what : I.Notice} : KernelAnswer i (.notify what) () (some (.notice i what)) s
  | pageFault {r : Regs} {d : Bool} {la : U64} {acc : Access} {k : Translation → Prog Regs}
  | peek {buffer : Buffer} : KernelAnswer i (.peek buffer) (s.peek K i buffer, s.kernel) none s
  | persist {f : Regs → Regs} : UserAnswer i r (.persist f) () (f r) s.mem
  | pin {buffer : Buffer} : KernelAnswer i (.pin buffer) () none s
  | pinLoose {buffer : Buffer} (junk : Bytes) :
  | pinRead {buffer : Buffer} :
  | prefetch (i : Nat) (la : Nat) {a : PAddr} (allowed : h.cfg.profile.allows .staleCode)
  | progress (i : Nat)
  | readMsr {index : Bits 32} {v : Option U64} (known : h.admitsMsr index v) :
  | receive {q : I.Request} {admit : I.Reply q → κ → Option κ} {ready : κ → Bool} {a : I.Reply q}
  | reread {q : I.Request} (i : Nat) (junk : Bytes) (disturbed : s.disturbed i = some q) :
  | resume {u : UserRegs} : KernelStep i pins (.ret u) none (s.setThread i (.ready u))
  | rmw {a : U64} {f : Bits 32 × κ → Bits 32 × κ} {old : Bits 32} {m : Memory Nat}
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {v : loc.Value} {m : Memory Nat}
  | sample {r : Regs} {d : Bool} {x : SampleSource} {k : x.req.Ans → Prog Regs} (a : x.req.Ans) :
  | scanNonzero {f : (Nat → Bool) → κ → κ} :
  | send {q : I.Request} {f : κ → κ} :
  | signal (i : Nat)
  | signal {u : UserRegs} (due : K.signalPending s.kernel i) :
  | spawn {notice : Nat → I.Notice} {admit : Nat → κ → Option κ} {child : UserRegs}
  | start {r : Regs} (j : Fin (h.lastCore + 1))
  | store {a : U64} {bytes : List Byte} {m : Memory Nat}
  | store {kind : StoreKind} {bytes : Bytes} {m : Memory Nat}
  | stutter : Step (.background, none) s
  | syscall {saved r : Regs} {d : Bool} (entered : r.inUserMode = false) :
  | translate {la : U64} {acc : Access} :
  | unpin {kept : Buffer → Bool} : KernelAnswer i (.unpin kept) () none s
  | unpromised {la : U64} {acc : Access} {a : PAddr} (strays : K.MayReach s.kernel acc.kind la a) :
  | user {i : Nat} {old new : Thread I κ} {l : StepLabel I} {m : Memory Nat}
  | wake {ready : κ → Bool} (released : ready s.kernel) :
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## In the kernel -/
/-! ## In user mode -/
/-! ## Steps -/
/-! Every step. Threads run the machine's instruction trees on the machine's memory, and a thread's
/-- Both stores are to bytes of `loc` that thread `i` has pinned, and leave the same values, but
/-- Buffer the pieces. A device may have written them (direct I/O), which is code changed by
/-- One step of thread `i` in the kernel, given the code that remains. -/
/-- One step of thread `i` in user mode, with what the thread becomes and the new memory. -/
/-- One step. A thread steps in the state that it sees. -/
/-- Plain stores, string stores and `endString` fences. The last piece is not a string store. -/
/-- The answer to a request of an instruction, with the new saved registers and memory. -/
/-- The answer to a request of kernel code, with the event shown and the new state. -/
/-- The child runs as thread `j`, with a copy of `source`. -/
/-- The first `count` frames of `new` are copied to the frames from `first` on. -/
/-- The value of the counter, or the draw unless it fails. -/
/-- What a step counts as, and the event it shows, if any. -/
/-- What a step does for a thread. Fairness counts `commit` and `signal`. -/
@[expose] public section
abbrev SampleSource.req : SampleSource → PlatformReq
abbrev StepLabel (I : Interface) : Type := Activity × Option (Event I)
address space answers its translations. This is an open system: its steps show events, and leave
another agent. SDM 3A 11.1.3, APM 2 7.6.1. -/
def dropPrefetched (m : Memory Nat) (drops : (thread frame : Nat) → Bool) : Memory Nat :=
def enqueueAll (m : Memory Nat) (i : Agent Nat) (pieces : List BufferEntry) : Memory Nat :=
def fillFrames (m : Memory Nat) (first count : Nat) (new : Contents) : Memory Nat :=
def isCopy (pieces : List BufferEntry) : Bool :=
def SampleSource.value (r : Regs) : (x : SampleSource) → x.req.Ans → x.Value
def UserMachine.afterExec (i : Nat) (y : NewImage κ) : UserMachine I κ :=
def UserMachine.afterFork (child : ForkChild I κ) (j : Nat) (x : κ) (source : Contents) :
def UserMachine.copyingTo (i : Nat) (loc : Loc) (whole parts : Bytes) : Bool :=
end X86.User
inductive Activity
inductive KernelAnswer (i : Nat) :
inductive KernelStep (i : Nat) (pins : Pins) :
inductive Step : StepLabel I → UserMachine I κ → Prop
inductive UserAnswer (i : Nat) (r : Regs) : (q : Req) → q.Ans → Regs → Memory Nat → Prop
inductive UserStep (i : Nat) : Thread I κ → StepLabel I → Thread I κ → Memory Nat → Prop
module
namespace X86.User
public import X86User.Machine.Pins
replies, samples and acts to a world. -/
that `parts` may leave out contested bytes. -/
variable {I : Interface} {κ : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
