-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Properties

/-! Weakest preconditions for one thread: what must hold now for an instruction, or a stay in the
kernel, to be modelled at each step and to end well however it is answered. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {α κ ω L σ : Type}

/-- A thread's rights, byte by byte. -/
structure Footprint where
  /-- Nobody else changes these. Other bytes may change at any time. -/
  stable : PAddr → Prop
  writable : PAddr → Prop
  code : PAddr → Prop

/-- Code does not change. -/
def Footprint.Valid (f : Footprint) : Prop := ∀ a, f.code a → f.stable a ∧ ¬ f.writable a

def Footprint.Same (f : Footprint) (m seen : Contents) : Prop :=
  ∀ a, f.stable a → seen.get a = m.get a

def Footprint.Writes (f : Footprint) (loc : Loc) : Prop := ∀ a, a ∈ loc → f.writable a

/-! ## Instructions -/

/-- A thread inside an instruction. -/
structure InstrState where
  saved : Regs
  /-- Memory as the thread sees it. Only stable bytes count. -/
  mem : Contents
  /-- A translation has faulted on a page that is mapped but not in memory. -/
  delayed : Bool

def InstrState.write (x : InstrState) (bytes : Bytes) : InstrState :=
  { x with mem := x.mem.write bytes }

variable (h : UserConfig) (space : AddressSpace) (f : Footprint)

/-- There is no rule for what the world answers. -/
def PlatformWp : (q : PlatformReq) → (q.Ans → Prop) → Prop
  | .readMsr index, Q => ∀ v, h.admitsMsr index v → Q v
  | .clock, _ | .random, _ => False
  | q, Q => ∀ a : q.Ans, Q a

def ReqWp (x : InstrState) : (q : Req) → (q.Ans → InstrState → Prop) → Prop
  | .any bound, Q => ∀ v, v ≤ bound → Q v x
  | .choice d, Q => ∀ b, (h.cfg.profile d).admits b → Q b x
  | .translate la acc, Q =>
    Q (space.translate la acc) x ∧ (∀ cause, Q (.pageFault cause) { x with delayed := true }) ∧
      ∀ a, space.MayMap acc.kind la.toNat a → Q (.ok a) x
  | .fetch loc, Q => (∀ a, a ∈ loc → f.code a) ∧ Q (some (loc.map x.mem.get)) x
  | .load loc, Q =>
    (space.Permits .read loc ∧ ∀ seen, f.Same x.mem seen → Q (seen.read _ loc) x) ∨ ∀ v, Q v x
  | .store _ bytes, Q => f.Writes bytes.loc ∧ Q () (x.write bytes)
  | .rmw _ loc g, Q => f.Writes loc ∧ ∀ seen, f.Same x.mem seen →
      Q (seen.read _ loc) (x.write (loc.place (g (seen.read _ loc))))
  | .fence _, Q => Q () x
  | .persist g, Q => Q () { x with saved := g x.saved }
  | .platform q, Q => PlatformWp h q fun a => Q a x
  | .changeTlb _, Q | .readApic, Q | .writeApic _, Q => ∀ a, Q a x
  | .translatePhysical _ _, Q | .virt _, Q => ∀ a, Q a x

def Wp (Q : α → InstrState → Prop) (E : Exception → InstrState → Prop) : Prog α → InstrState → Prop
  | .ret a, x => Q a x
  | .exit (.raise e), x => E e x
  | .exit _, _ => False
  | .ask q k, x => Req.Modelled space x.saved q ∧ ReqWp h space f x q fun a => Wp Q E (k a)

/-! ## Stays in the kernel -/

/-- The events on a path from `s`. -/
inductive Trace (S : σ → L × Option (Event I) → σ → Prop) (s : σ) : List (Event I) → σ → Prop
  | start : Trace S s [] s
  | event {past : List (Event I)} {t u : σ} {l : L} {e : Event I} (before : Trace S s past t)
      (step : S t (l, some e) u) : Trace S s (past ++ [e]) u
  | silent {past : List (Event I)} {t u : σ} {l : L} (before : Trace S s past t)
      (step : S t (l, none) u) : Trace S s past u

/-- The world may be in state `w` after the trace. -/
def World.Reachable (W : World I ω) (trace : List (Event I)) (w : ω) : Prop :=
  ∃ id first, W.Initial id first ∧ Trace W.Step first trace w

/-- A process as its one thread sees it. -/
structure View (I : Interface) (κ : Type) where
  kernel : κ
  mem : Contents
  trace : List (Event I)
