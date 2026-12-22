
















        (single setup (stateAfterExec 0 l.kernel old) u .signal l.mem.contents) := by
      (asks : t.threads.get i = .inKernel pins (.ask (.fork b) k))
      (child : childOf b (t.seenBy setup.kernel i).kernel = some x) :
      (ends : ending setup.kernel t.kernel i (t.threads.get i) = some (.replaced g))
      (loads : Loads (emptied i (t.seenBy setup.kernel i).kernel) 0 g y) :
      (max p.stop (max (l.elim 0 (·.stop)) ((v.first + v.count) * pageBytes)))).write
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (pieces.flatMap fun y => (List.range' y.1 y.2.length).zip y.2)
      exact .exec (y := ⟨_, u, _, _, _⟩) started path ends ⟨rfl, l, load_loaded ok, ready, rfl⟩
      obtain ⟨_, started, path⟩ := x.reachable
      Origin (single setup x b.regs .forked t.mem.contents)
      Origin (single setup y.state y.regs .signal y.contents)
      rfl s.ram rfl memo time) fun _ made => made
      rw [Split.ending, ← Split.get_machine] at ends
      simp only [given, fileOfArray_eq] at ok
    (Ram.of (Load.image p l boot given x)
    (ramOf boot f given x).contents = l.mem.contents := by
    (ramOf boot file launch x) (ramOf_contents ok) (.replicate (2 ^ 20) none) 0
    exact absurd above (by unfold Image.stop Elf.stop Elf.highest at *; omega)
    first _ (let ⟨_, started, path⟩ := reachable; .fork started path (s.get_machine ▸ asks) made)
    frames := ⟨0, .const false, [], .const false⟩, threads := [0]
    have := And.intro (Elf.Segment.covers_iff.1 covered) (Elf.stop_le_highest (low := 0) member)
    have origin : Origin setup boot file launch
    have ⟨_, member, covered⟩ := Load.segmentAt_found found
    isRoot := true, firstThread := 0, parent := none, sharers := [], otherSpaces := []
    let l := Load.interpreter p boot given x
    let p := Load.program boot given x f e
    let pieces := (Load.stack p l boot given x).pieces (Load.stackTop given x)
    let v := Load.vdsoPages p l boot given x
    Option (Reached setup (Origin setup boot file launch)) :=
    Reached setup (Origin setup boot file launch) :=
    rootStatus := none, family := .empty }
    some (first _ origin rfl _ (ramOf_contents ok :) x.memo x.time)
    tasks := [{ x.task i with thread := 0 }], family := ⟨known, x.family.births, []⟩ }
    UserMachine interface State where
  (Elf.parse f).elim (.of (.const 0#8) 0) fun e =>
  (Linux.load old.boot (fileOfArray g.file.toArray) given ⟨random, old.pid⟩).pbind fun l ok =>
  cases found : Load.interpreter ..
  first l (.initial (load_loaded ok)) (let ⟨_, _, same, _⟩ := load_loaded ok; same ▸ rfl)
  kernel := x
  let .forked id .. := b.notice none x | none
  let given := { old.nextLaunch 0 g with interpreter := fileOfArray g.interpreter.toArray }
  let known := x.family.children.filter fun c => !c.inModel && x.family.waiters.isEmpty
  let old := emptied i (x.state.seen setup.kernel i)
  let y ← b.admit 0 0 { x with groupExit := none }
  let z ← y.focus y.spaces (·.pid == id)
  let ⟨s, reachable, memo, time, _⟩ := x
  match asks : s.threads.get i with
  match found : Load.segmentAt i a with
  match ready : l.threads.get 0 with
  mem := .initial contents
  obtain ⟨e, parsed, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 ok).2
  pruneCache { x with
  pure (detach (setBorn id { z with touched := x.touched }))
  rw [if_neg (by simp [PageRange.contains]; omega)]
  rw [ramOf, parsed, Option.elim, Ram.contents_write, Ram.contents_of fun (a : Nat) above => ?_]
  simp [fileOfArray, File.ofList]
  simp only [Load.image, Load.imageWith, Table.get_ofFn, Nat.max_le, pageBytes] at above ⊢
  split
  status := none
  threads := [.inKernel .empty (setup.kernel.enter 0 u entry)]
  { detach x with
  | .inKernel _ (.ask (.fork b) _) => (childOf b (s.seen setup.kernel i)).pmap (fun _ made =>
  | .ready u =>
  | _ => none
  | _ => none
  | exec {s t i g y} (started : Origin s)
  | fork {s t i pins b k x} (started : Origin s)
  | initial {s} (loaded : Loaded s boot file launch) : Origin s
  | none => rw [Load.byteOf, found]; rfl
  | some g =>
  · exact byteOf_above (by simpa [found] using above.2.1)
  · exact byteOf_above above.1
  · rfl
  · rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A child or a new program is a process of its own, which starts from a state that was
/-- Above the files and the vDSO, only the start of the stack is written. -/
/-- No frame is in use, and thread `i` is the first and only one. Children that have left the model
/-- The child keeps the numbers of the frames. -/
/-- The current process, as the first and only one. -/
/-- The first program and what comes of it. -/
/-- The next program, if it can be loaded. -/
attribute [local simp] Linux.PageRange.stop
def child : Option (Reached setup (Origin setup boot file launch)) :=
def childOf (b : ForkChild interface State) (x : State) : Option State := do
def detach (x : State) : State :=
def emptied (i : Nat) (x : State) : State :=
def fileOfArray (bytes : Array Byte) : File := ⟨bytes.size, (bytes.getD · 0#8)⟩
def loaded {x l} (ok : Linux.load boot file launch x = some l) :
def nextProgram {g} (ends : x.state.ending setup i = some (.replaced g)) (random : Bits 128) :
def ramOf (f : File) (given : Launch) (x : LoaderChoices) : Ram :=
def single (x : State) (u : UserRegs) (entry : KernelEntry) (contents : Contents) :
end Reached
end X86.User.Runner
import X86Run.Run.Engine.Turn
import X86User.Proofs.Load
inductive Origin : UserMachine interface State → Prop
namespace Reached
namespace X86.User.Runner
open Linux
reached. -/
stay known, unless a wait may have collected them. -/
theorem byteOf_above {i : Image} {a} (above : i.stop ≤ a) : Load.byteOf i a = 0#8 := by
theorem fileOfArray_eq (bytes : List Byte) : fileOfArray bytes.toArray = .ofList bytes := by
theorem ramOf_contents {boot f given x l} (ok : Linux.load boot f given x = some l) :
variable (setup : Setup State) (boot : Boot) (file : File) (launch : Launch)
variable (x : Reached setup (Origin setup boot file launch)) (i : Nat)
variable {setup boot file launch}
