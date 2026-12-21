-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Load
import X86Run.Run.Engine.Turn

/-! A child or a new program is a process of its own, which starts from a state that was
reached. -/
namespace X86.User.Runner
attribute [local simp] Linux.PageRange.stop
open Linux
variable (setup : Setup State) (boot : Boot) (file : File) (launch : Launch)

/-- The current process, as the first and only one. -/
def detach (x : State) : State :=
  pruneCache { x with
    isRoot := true, firstThread := 0, parent := none, sharers := [], otherSpaces := []
    rootStatus := none, family := .empty }

/-- The child keeps the numbers of the frames. -/
def childOf (b : ForkChild interface State) (x : State) : Option State := do
  let .forked id .. := b.notice none x | none
  let y ← b.admit 0 0 { x with groupExit := none }
  let z ← y.focus y.spaces (·.pid == id)
  pure (detach (setBorn id { z with touched := x.touched }))

/-- No frame is in use, and thread `i` is the first and only one. Children that have left the model
stay known, unless a wait may have collected them. -/
def emptied (i : Nat) (x : State) : State :=
  let known := x.family.children.filter fun c => !c.inModel && x.family.waiters.isEmpty
  { detach x with
    frames := ⟨0, .const false, [], .const false⟩, threads := [0]
    tasks := [{ x.task i with thread := 0 }], family := ⟨known, x.family.births, []⟩ }

def single (x : State) (u : UserRegs) (entry : KernelEntry) (contents : Contents) :
    UserMachine interface State where
  threads := [.inKernel .empty (setup.kernel.enter 0 u entry)]
  kernel := x
  mem := .initial contents
  status := none

/-- The first program and what comes of it. -/
inductive Origin : UserMachine interface State → Prop
  | initial {s} (loaded : Loaded s boot file launch) : Origin s
  | fork {s t i pins b k x} (started : Origin s)
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (asks : t.threads.get i = .inKernel pins (.ask (.fork b) k))
      (child : childOf b (t.seenBy setup.kernel i).kernel = some x) :
      Origin (single setup x b.regs .forked t.mem.contents)
  | exec {s t i g y} (started : Origin s)
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (ends : ending setup.kernel t.kernel i (t.threads.get i) = some (.replaced g))
      (loads : Loads (emptied i (t.seenBy setup.kernel i).kernel) 0 g y) :
      Origin (single setup y.state y.regs .signal y.contents)

def fileOfArray (bytes : Array Byte) : File := ⟨bytes.size, (bytes.getD · 0#8)⟩

theorem fileOfArray_eq (bytes : List Byte) : fileOfArray bytes.toArray = .ofList bytes := by
  simp [fileOfArray, File.ofList]

/-- Above the files and the vDSO, only the start of the stack is written. -/
def ramOf (f : File) (given : Launch) (x : LoaderChoices) : Ram :=
  (Elf.parse f).elim (.of (.const 0#8) 0) fun e =>
    let p := Load.program boot given x f e
    let l := Load.interpreter p boot given x
