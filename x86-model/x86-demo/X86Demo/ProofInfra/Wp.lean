































      (goal.allowed after.trace ∧ v.Keeps K thread after pins) ∧ Q (some a) after
      (step : S t (l, none) u) : Trace S s past u
      (step : S t (l, some e) u) : Trace S s (past ++ [e]) u
      KernelProgWp Q (k a) (q.pinnedAfter (K.space v.kernel) pins)
      let after := { v with kernel := g word v.kernel }
      let after := { v.note (.reply thread q a) with kernel := x }
      let word := seen.read 32 (v.loc K (.word32 a .read))
      Q () { v with mem := v.mem.write (loc.zip bytes) }
      Q (ifInput buffer ((v.loc K buffer).map seen.get)) v
      Q (seen.read _ loc) (x.write (loc.place (g (seen.read _ loc))))
      v.Keeps K thread after pins ∧ Q word after
      ∀ a, space.MayMap acc.kind la.toNat a → Q (.ok a) x
    (child.inModel = false ∧ goal.allowed after.trace) ∧ Q true after
    (goal.allowed after.trace ∧ v.Keeps K thread after pins) ∧ Q () after
    (goal.allowed v.trace → goal.allowed after) ∧ goal.Ended after (last v.kernel).status
    (q : KernelReq I κ) → (q.Ans → View I κ → Prop) → Prop
    (space.Permits .read loc ∧ ∀ seen, f.Same x.mem seen → Q (seen.read _ loc) x) ∨ ∀ v, Q v x
    (W.describes w thread q ∧ (goal.mayWait ∨ W.willReply w thread q)) ∧
    (W.willReply w thread q → ∃ a x w', admit a v.kernel = some x ∧ W.Replies w thread q a w') ∧
    goal.allowed after.trace ∧ Q () after
    KernelProg I κ UserRegs → (pins : List Pin) → View I κ → Prop
    KernelWp f K W goal thread pins v q fun a =>
    let after := v.note (.notice thread (child.notice none v.kernel))
    let after := v.note (.notice thread what)
    let after := withNotice thread v.trace (last v.kernel).notice
    let after := { v with kernel := g used v.kernel }
    let after := { v with kernel := g v.kernel }
    let after := { v.note (.request thread q) with kernel := g v.kernel }
    let loc := v.loc K (.forStore a bytes)
    Q (space.translate la acc) x ∧ (∀ cause, Q (.pageFault cause) { x with delayed := true }) ∧
    ready v.kernel = false ∧ ∀ w, W.Reachable v.trace w →
    v.Grants K [.forStore a bytes] ∧ f.Writes loc ∧
    v.Grants K [buffer] ∧ ∀ seen, f.Same v.mem seen → Q ((v.loc K buffer).map seen.get) v
    v.Keeps K thread after pins ∧ Q () after
    v.Keeps K thread after pins ∧ Q v.kernel after
    ∀ a x w', admit a v.kernel = some x → W.Replies w thread q a w' →
  /-- A translation has faulted on a page that is mapped but not in memory. -/
  /-- Memory as the thread sees it. Only stable bytes count. -/
  /-- Nobody else changes these. Other bytes may change at any time. -/
  /-- The thread may wait forever. -/
  after.Intact K pins ∧ (v.Current K thread → after.Current K thread)
  allowed : List (Event I) → Prop
  code : PAddr → Prop
  delayed : Bool
  kernel : κ
  mayWait : Prop
  mem : Contents
  mem : Contents
  post : List (Event I) → I.Status → Prop
  ranges.all (·.accessible (K.space v.kernel))
  saved : Regs
  stable : PAddr → Prop
  trace : List (Event I)
  writable : PAddr → Prop
  { x with mem := x.mem.write bytes }
  | .any bound, Q => ∀ v, v ≤ bound → Q v x
  | .ask q k, pins, v =>
  | .ask q k, x => Req.Modelled space x.saved q ∧ ReqWp h space f x q fun a => Wp Q E (k a)
  | .block ready, Q => (goal.mayWait ∨ ready v.kernel) ∧ Q () v
  | .changeTlb _, Q | .readApic, Q | .writeApic _, Q => ∀ a, Q a x
  | .choice d, Q => ∀ b, (h.cfg.profile d).admits b → Q b x
  | .choose x, Q => ∀ a, I.allows x a → Q a v
  | .clock, _ | .random, _ => False
  | .exit (.fail _), _, _ | .exit .unmodelled, _, _ => False
  | .exit (.raise e), x => E e x
  | .exit (.thread last), _, v =>
  | .exit _, _ => False
  | .fence _, Q => Q () x
  | .fetch loc, Q => (∀ a, a ∈ loc → f.code a) ∧ Q (some (loc.map x.mem.get)) x
  | .fork child, Q =>
  | .getModify g, Q =>
  | .load a g, Q => v.Grants K [.word32 a .read] ∧ ∀ seen, f.Same v.mem seen →
  | .load loc, Q =>
  | .notify what, Q =>
  | .peek _, _ | .rmw _ _, _ | .spawn _ _ _ _, _ | .exec _ _, _ => False
  | .persist g, Q => Q () { x with saved := g x.saved }
  | .pin buffer, Q => v.Grants K [buffer] ∧ Q () v
  | .pinLoose buffer, Q => v.Grants K [buffer] ∧ ∀ seen, f.Same v.mem seen →
  | .pinRead buffer, Q =>
  | .platform q, Q => PlatformWp h q fun a => Q a x
  | .readMsr index, Q => ∀ v, h.admitsMsr index v → Q v
  | .receive q admit ready, Q =>
  | .ret a, x => Q a x
  | .ret u, _, v => Q u v
  | .rmw _ loc g, Q => f.Writes loc ∧ ∀ seen, f.Same x.mem seen →
  | .scanNonzero g, Q => ∀ used,
  | .send q g, Q =>
  | .store _ bytes, Q => f.Writes bytes.loc ∧ Q () (x.write bytes)
  | .store a bytes, Q =>
  | .translate la acc, Q =>
  | .translatePhysical _ _, Q | .virt _, Q => ∀ a, Q a x
  | .unpin _, Q | .drain, Q | .drainOther _, Q | .flushCode _, Q => Q () v
  | event {past : List (Event I)} {t u : σ} {l : L} {e : Event I} (before : Trace S s past t)
  | none => goal.mayWait
  | none => trace
  | q, Q => ∀ a : q.Ans, Q a
  | silent {past : List (Event I)} {t u : σ} {l : L} (before : Trace S s past t)
  | some status => goal.post trace status
  | some what => trace ++ [.notice thread what]
  | start : Trace S s [] s
  ∀ a, f.stable a → seen.get a = m.get a
  ∃ id first, W.Initial id first ∧ Trace W.Step first trace w
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Instructions -/
/-! ## Stays in the kernel -/
/-! Weakest preconditions for one thread: what must hold now for an instruction, or a stay in the
/-- A change of state leaves the pinned buffers intact and the process current. -/
/-- A process as its one thread sees it. -/
/-- A thread inside an instruction. -/
/-- A thread's rights, byte by byte. -/
/-- Code does not change. -/
/-- The events on a path from `s`. -/
/-- The pinned buffers are intact before. There is no rule for a child in the model. -/
/-- The state of the kernel is as the thread sees it. -/
/-- The thread has ended, and with a status the run has. -/
/-- The world may be in state `w` after the trace. -/
/-- There is no rule for what the world answers. -/
@[expose] public section
def Footprint.Same (f : Footprint) (m seen : Contents) : Prop :=
def Footprint.Valid (f : Footprint) : Prop := ∀ a, f.code a → f.stable a ∧ ¬ f.writable a
def Footprint.Writes (f : Footprint) (loc : Loc) : Prop := ∀ a, a ∈ loc → f.writable a
def ifInput (x : Buffer) (bytes : List Byte) : List Byte := if x.kind == .read then bytes else []
def InstrState.write (x : InstrState) (bytes : Bytes) : InstrState :=
def KernelProgWp (Q : UserRegs → View I κ → Prop) :
def KernelWp (pins : List Pin) (v : View I κ) :
def PlatformWp : (q : PlatformReq) → (q.Ans → Prop) → Prop
def ReqWp (x : InstrState) : (q : Req) → (q.Ans → InstrState → Prop) → Prop
def TraceSpec.Ended (trace : List (Event I)) : Option I.Status → Prop
def View.Current (v : View I κ) : Prop := K.viewOf thread v.kernel = v.kernel
def View.Grants (v : View I κ) (ranges : List Buffer) : Prop :=
def View.Intact (v : View I κ) (pins : List Pin) : Prop := pins.all (·.intact (K.space v.kernel))
def View.Keeps (v after : View I κ) (pins : List Pin) : Prop :=
def View.loc (v : View I κ) (x : Buffer) : Loc := x.loc (K.space v.kernel)
def View.note (v : View I κ) (e : Event I) : View I κ := { v with trace := v.trace ++ [e] }
def withNotice (trace : List (Event I)) : Option I.Notice → List (Event I)
def World.Reachable (W : World I ω) (trace : List (Event I)) (w : ω) : Prop :=
def Wp (Q : α → InstrState → Prop) (E : Exception → InstrState → Prop) : Prog α → InstrState → Prop
end X86.User
inductive Trace (S : σ → L × Option (Event I) → σ → Prop) (s : σ) : List (Event I) → σ → Prop
kernel, to be modelled at each step and to end well however it is answered. -/
module
namespace X86.User
public import X86Demo.ProofInfra.Properties
structure Footprint where
structure InstrState where
structure TraceSpec (I : Interface) where
structure View (I : Interface) (κ : Type) where
variable (h : UserConfig) (space : AddressSpace) (f : Footprint)
variable (K : Kernel I κ) (W : World I ω) (goal : TraceSpec I) (thread : Nat)
variable {I : Interface} {α κ ω L σ : Type}
