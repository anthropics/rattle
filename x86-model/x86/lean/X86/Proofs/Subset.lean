-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Reachable
public import X86.Theory.Theorems
public import X86.Proofs.Bare
public import X86.Proofs.Bytes

/-! `SubsetMonotone`. A machine with more instructions takes the same steps until the smaller one is
stuck. -/

@[expose] public section
namespace X86
open Decode Sem
variable {α β : Type}

/-- The first tree is the second with some subtrees replaced by `stuck`. -/
inductive Prog.Below : Prog α → Prog α → Prop
  | done (a) : Below (.ret a) (.ret a)
  | exit (x) : Below (.exit x) (.exit x)
  | stuck (gap u) : Below (.exit (.stuck gap)) u
  | ask (q) {j k : q.Ans → Prog α} (rest : ∀ a, Below (j a) (k a)) : Below (.ask q j) (.ask q k)

theorem Prog.Below.refl (t : Prog α) : t.Below t := by
  induction t with
  | ret => exact .done _
  | exit => exact .exit _
  | ask _ _ ih => exact .ask _ ih

theorem Prog.Below.bind {t u : Prog α} {f g : α → Prog β} (h : t.Below u)
    (next : ∀ a, (f a).Below (g a)) : (t.bind f).Below (u.bind g) := by
  induction h with
  | done => exact next _
  | exit => exact .exit _
  | stuck => exact .stuck ..
  | ask _ _ ih => exact .ask _ ih

def Sem.Below (x y : Sem α) : Prop := ∀ c r, (x c r).Below (y c r)

theorem Sem.Below.refl (x : Sem α) : x.Below x := fun _ _ => .refl _

theorem Sem.Below.bind {x y : Sem α} {f g : α → Sem β} (h : x.Below y)
    (next : ∀ a, (f a).Below (g a)) : (x >>= f).Below (y >>= g) :=
  fun c r => (h c r).bind fun z => next z.1 c z.2

theorem within_below {a b : Bool} (h : a = true → b = true) (m : Sem α) :
    (within a m).Below (within b m) := by
  cases a with
  | false => exact fun _ _ => .stuck ..
  | true => rw [h rfl]; exact .refl _

theorem when_below {x y : Sem Unit} (h : x.Below y) : ∀ b, (when b x).Below (when b y)
  | false => .refl _
  | true => h

theorem fetch_below {small large : List Byte → Option Instr → Bool}
    (sub : ∀ bytes i, small bytes i = true → large bytes i = true) (seen held p) :
    (fetch small seen held p).Below (fetch large seen held p) := by
  induction p generalizing seen held with
  | ret | invalid | tooLong => exact within_below (sub _ _) _
  | unmodelled => exact .refl _
  | mayReject _ _ ih =>
    exact .bind (.bind (.refl _) fun _ => when_below (within_below (sub _ _) _) _) fun _ => ih _ _
  | reserved _ _ ih =>
    exact .bind (.bind (.refl _) (when_below (within_below (sub _ _) _))) fun _ => ih _ _
  | next k ih =>
    rw [fetch, fetch]
    exact .bind (.refl _) fun | none => .refl _ | some _ => ih _ _ _

theorem cycleWith_below {small large : InstrSet} (run)
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (cycleWith run small).Below (cycleWith run large) :=
  .bind (.refl _) fun r => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
    .bind (fetch_below (sub r) _ _ _) fun _ => .refl _

theorem cycleWithin_below {small large : InstrSet}
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (cycleWithin small).Below (cycleWithin large) := cycleWith_below _ sub

theorem Sem.Below.ite {c : Prop} [Decidable c] {x y z w : Sem α} (a : x.Below y) (b : z.Below w) :
    (if c then x else z).Below (if c then y else w) := by
  split <;> assumption

theorem Prog.Below.supervise {t u : Prog Regs} (h : t.Below u) (during) :
    (Virt.supervise during t).Below (Virt.supervise during u) := by
  induction h generalizing during with
  | done | exit => exact .refl _
  | stuck => exact fun _ _ => .stuck ..
  | ask _ _ ih =>
    exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ => ih _ _

def Isa.Below (small large : Isa) : Prop := ∀ c r entry, (small c r entry).Below (large c r entry)

theorem isaWithin_below {small large : InstrSet}
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (isaWithin small).Below (isaWithin large) := by
  have cycle : (Virt.cycleWithin small).Below (Virt.cycleWithin large) :=
    .bind (.refl _) fun _ => cycleWith_below _ sub
  have fresh : (Virt.afresh (Virt.cycleWithin small)).Below _ := .bind (.refl _) fun _ =>
    .bind (.refl _) fun _ => .bind (fun _ _ => ((cycle ..).bind fun _ => .refl _).bind
      fun _ => .refl _) fun _ => .refl _
  have watch {s m m'} (h : Sem.Below m m') : (Virt.supervised s m).Below (Virt.supervised s m') :=
    .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
      ((h ..).bind fun _ => .refl _).supervise _
  have edge {m m'} (h : Sem.Below m m') : (Virt.boundary none m).Below (Virt.boundary none m') := by
    refine .bind (.refl _) fun r => ?_
    split
    · exact .ite (.refl _) <| .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
        .bind (.refl _) fun _ => .ite (.refl _) h
    · exact .bind (.refl _) fun _ => .ite (.refl _) <| .ite (.refl _) <| .ite (.refl _) <|
        .bind (.refl _) fun _ => h
    · exact h
  intro c r e
  cases e with
  | exception => exact .refl _
  | accepted e => cases e <;> exact .refl _
  | instruction =>
    unfold isaWithin
    split
    · exact (cycleWithin_below sub ..).bind fun _ => .refl _
    split
    · exact (Sem.Below.bind (.refl _) (fun _ => watch (edge fresh)) ..).bind fun _ => .refl _
    · exact (cycle ..).bind fun _ => .refl _

inductive Status.Below : Status → Status → Prop
  | refl (s) : Below s s
  | running {x} {t u : Prog Regs} (rest : t.Below u) : Below (.running x t) (.running x u)

theorem Status.Below.tree {s x u} (h : Below s (.running x u)) :
    ∃ t, s = .running x t ∧ t.Below u := by
  cases h with
  | refl => exact ⟨u, rfl, .refl u⟩
  | running h => exact ⟨_, rfl, h⟩

theorem Status.Below.idle {s u e} (h : Below s u) (a : u.accepts e = true) : s = u := by
  cases h
  · rfl
  · cases a

theorem Status.Below.asking {s u} (h : Below s u) (a : u.asking = false) : s.asking = false := by
  cases h with
  | refl => exact a
  | running b => cases b <;> first | rfl | cases a

namespace Processor
variable {small large : Isa} {p : Profile} {cpu : CpuModel} {ram : PAddr → Bool}
    {c c' d : Processor}

def Below (d c : Processor) : Prop := ∃ s, d = { c with status := s } ∧ s.Below c.status

theorem Below.refl (c : Processor) : c.Below c := ⟨_, rfl, .refl _⟩

def Live (c : Processor) : Prop := ∀ gap, c.outcome ≠ .stuck gap

theorem Live.tree {x gap} : ¬ Live { c with status := .running x (.exit (.stuck gap)) } :=
  fun h => h gap rfl

theorem Below.alike (h : d.Below c) (live : d.Live) : d.EqUpToRest c ∧ d.outcome = c.outcome := by
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨s, rfl, h⟩ := h
  cases h with
  | refl => exact ⟨.same, rfl⟩
  | running b =>
    cases b with
    | stuck => exact absurd live Live.tree
    | _ => exact ⟨.running rfl, rfl⟩

theorem Below.runnable (h : d.Below c) (live : d.Live) :
    d.status.runnable = c.status.runnable ∧ d.status.atRest = c.status.atRest := by
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨s, rfl, h⟩ := h
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | @running x _ _ b => cases b <;> cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd live Live.tree

theorem Answer.status {q a e} (h : Answer p cpu ram c q a e c') (s) :
    Answer p cpu ram { c with status := s } q a e { c' with status := s } := by
  cases h with
  | any h => exact .any h
  | choice h => exact .choice h
  | translate h => exact .translate h
  | translatePhysical h => exact .translatePhysical h
  | _ => constructor

theorem Step.below {e} (isas : small.Below large) (h : Step large p cpu ram c e c')
    (b : d.Below c) (live : d.Live) : ∃ d', Step small p cpu ram d e d' ∧ d'.Below c' := by
  obtain ⟨s, rfl, b⟩ := b
  cases h with
  | start h =>
    obtain rfl : s = .ready := by rw [h] at b; cases b; rfl
    exact ⟨_, .start rfl, _, rfl, .running (isas ..)⟩
  | answer h a =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
