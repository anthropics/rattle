-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Pins

/-! Every step. Threads run the machine's instruction trees on the machine's memory, and a thread's
address space answers its translations. This is an open system: its steps show events, and leave
replies, samples and acts to a world. -/

@[expose] public section
namespace X86.User

/-- What a step does for a thread. Fairness counts `commit` and `signal`. -/
inductive Activity
  | progress (i : Nat)
  /-- The end of an instruction, or of one attempt at it. A fault counts unless it is delayed. -/
  | commit (i : Nat)
  /-- An interrupt, or a fault of paging (`UserStep.pageFault`). -/
  | delay (i : Nat)
  /-- Entering the kernel because `Kernel.signalPending` holds. -/
  | signal (i : Nat)
  | background

/-- What a step counts as, and the event it shows, if any. -/
abbrev StepLabel (I : Interface) : Type := Activity × Option (Event I)

variable {I : Interface} {κ : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (s : UserMachine I κ)

/-! ## In user mode -/

/-- The answer to a request of an instruction, with the new saved registers and memory. -/
inductive UserAnswer (i : Nat) (r : Regs) : (q : Req) → q.Ans → Regs → Memory Nat → Prop
  | any {bound v : Nat} (within : v ≤ bound) : UserAnswer i r (.any bound) v r s.mem
  | choice {d : Choice} {b : Bool} (ok : (h.cfg.profile d).admits b) :
      UserAnswer i r (.choice d) b r s.mem
  | translate {la : U64} {acc : Access} :
      UserAnswer i r (.translate la acc) ((s.space K).translate la acc) r s.mem
  /-- An `unspecified` access may succeed. -/
  | unpromised {la : U64} {acc : Access} {a : PAddr} (strays : K.MayReach s.kernel acc.kind la a) :
      UserAnswer i r (.translate la acc) (.ok a) r s.mem
  | fetch {loc : Loc} {b : Option (List Byte)} {m : Memory Nat}
      (served : s.Serves h i (.fetch loc b) m) : UserAnswer i r (.fetch loc) b r m
  /-- The answer is anything in bytes that are `Unknown`. -/
  | load {loc : Loc} {v : loc.Value} {m : Memory Nat} (free : Loc)
      (any : ∀ a, a ∈ free → s.Unknown K a)
      (served : s.Serves h i (.load (dropLoc free (loc.place v))) m) :
      UserAnswer i r (.load loc) v r m
  | store {kind : StoreKind} {bytes : Bytes} {m : Memory Nat}
      (served : s.Serves h i (.store kind bytes) m) : UserAnswer i r (.store kind bytes) () r m
  /-- The answer is anything in bytes that the kernel may be filling. -/
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {v : loc.Value} {m : Memory Nat}
      (old : loc.Value) (served : s.Serves h i (.rmw who (loc.change old (f old))) m)
      (known : s.holdsUnpinned (loc.place v)) : UserAnswer i r (.rmw who loc f) v r m
  | fence {f : Fence} {m : Memory Nat} (served : s.Serves h i (.fence f) m) :
      UserAnswer i r (.fence f) () r m
  | persist {f : Regs → Regs} : UserAnswer i r (.persist f) () (f r) s.mem
  | changeTlb {v : TlbOp} : UserAnswer i r (.changeTlb v) () r s.mem
  | readMsr {index : Bits 32} {v : Option U64} (known : h.admitsMsr index v) :
      UserAnswer i r (.platform (.readMsr index)) v r s.mem

abbrev SampleSource.req : SampleSource → PlatformReq
  | .tsc => .clock
  | .random => .random

/-- The value of the counter, or the draw unless it fails. -/
def SampleSource.value (r : Regs) : (x : SampleSource) → x.req.Ans → x.Value
  | .tsc, time => r.timeStamp time
  | .random, v => v

/-- One step of thread `i` in user mode, with what the thread becomes and the new memory. -/
inductive UserStep (i : Nat) : Thread I κ → StepLabel I → Thread I κ → Memory Nat → Prop
  /-- Each instruction may run on another processor. -/
  | start {r : Regs} (j : Fin (h.lastCore + 1))
      (mode : ThreadMode h (K.hasTiles s.kernel i) r.system) (settled : NothingPending r.hidden) :
      UserStep i (.ready r.user) (.progress i, none)
        (.running r (delayed := false) (isa (h.cfg.cpu j) r .instruction)) s.mem
  | answer {r r' : Regs} {d : Bool} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {m : Memory Nat}
      (answer : UserAnswer h K s i r q a r' m) :
      UserStep i (.running r d (.ask q k)) (.progress i, none) (.running r' d (k a)) m
  /-- The world answers RDTSC and RDRAND. -/
  | sample {r : Regs} {d : Bool} {x : SampleSource} {k : x.req.Ans → Prog Regs} (a : x.req.Ans) :
      UserStep i (.running r d (.ask (.platform x.req) k))
        (.progress i, some (.sample i x (x.value r a))) (.running r d (k a)) s.mem
  /-- Any translation may fault, as when the kernel has paged the memory out. -/
  | pageFault {r : Regs} {d : Bool} {la : U64} {acc : Access} {k : Translation → Prog Regs}
      (cause : PageFaultCause) :
      UserStep i (.running r d (.ask (.translate la acc) k)) (.delay i, none)
        (.running r (delayed := true) (k (.pageFault cause))) s.mem
  | commit {saved r : Regs} {d : Bool} (user : r.inUserMode) :
      UserStep i (.running saved d (.ret r)) (.commit i, none) (.ready r.user) s.mem
  | syscall {saved r : Regs} {d : Bool} (entered : r.inUserMode = false) :
      UserStep i (.running saved d (.ret r)) (.commit i, none)
        (.entering K i (syscallContext saved r) .syscall) s.mem
  | fault {r : Regs} {e : Exception} :
      UserStep i (.running r (delayed := false) (.exit (.raise e))) (.commit i, none)
        (.entering K i r.user (.fault e)) s.mem
  | delayedFault {r : Regs} {e : Exception} :
      UserStep i (.running r (delayed := true) (.exit (.raise e))) (.delay i, none)
        (.entering K i r.user (.fault e)) s.mem
  | interrupt {u : UserRegs} :
      UserStep i (.ready u) (.delay i, none) (.entering K i u .interrupt) s.mem
  | signal {u : UserRegs} (due : K.signalPending s.kernel i) :
      UserStep i (.ready u) (.signal i, none) (.entering K i u .signal) s.mem

/-! ## In the kernel -/

/-- Plain stores, string stores and `endString` fences. The last piece is not a string store. -/
def isCopy (pieces : List BufferEntry) : Bool :=
  pieces.all (fun e => e.isWrite .plain || e.isWrite .string || e.isFence .endString)
    && !pieces.getLast?.any (·.isWrite .string)

def dropPrefetched (m : Memory Nat) (drops : (thread frame : Nat) → Bool) : Memory Nat :=
  let held := m.prefetched
  { m with
    prefetched := .ofFn fun
      | .processor j => (held.get (.thread j)).filter fun x => !drops j (x.addr / pageBytes)
      | .device d => held.get (.device d) }

/-- The first `count` frames of `new` are copied to the frames from `first` on. -/
def fillFrames (m : Memory Nat) (first count : Nat) (new : Contents) : Memory Nat :=
  let old := m.contents
  let filled := fun a => first ≤ᵇ a / pageBytes && a / pageBytes <ᵇ first + count
  { m with
    contents := .ofFn fun a => if filled a then new.get (a - first * pageBytes) else old.get a }

/-- The child runs as thread `j`, with a copy of `source`. -/
def UserMachine.afterFork (child : ForkChild I κ) (j : Nat) (x : κ) (source : Contents) :
    UserMachine I κ :=
  let count := child.copied s.kernel
  { s.setThread j (.inKernel .empty (K.enter j child.regs .forked)) with
    kernel := x, mem := (fillFrames s.mem count count source).setPrefetched (.thread j) [] }

def UserMachine.afterExec (i : Nat) (y : NewImage κ) : UserMachine I κ :=
  { s with
    kernel := y.state
    mem := (fillFrames s.mem y.firstFrame y.frames y.contents).setPrefetched (.thread i) [] }

/-- The answer to a request of kernel code, with the event shown and the new state. -/
inductive KernelAnswer (i : Nat) :
    (q : KernelReq I κ) → q.Ans → Option (Event I) → UserMachine I κ → Prop
  | choose {x : I.Choice} {a : I.Answer x} (allowed : I.allows x a) :
      KernelAnswer i (.choose x) a none s
