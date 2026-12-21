-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.RoundTrip
public import X86Demo.Compiler
public import X86Demo.Proofs.Instructions
public import X86Demo.ProofInfra.Proofs.Adequate
public import X86Demo.ProofInfra.Proofs.Program
public import X86Demo.ProofInfra.Proofs.Trace

/-! A program logic for the compiler's code, with one rule for each instruction. -/

@[expose] public section
namespace X86.Demo
open User Linux WpEnv

/-- What is fixed during a run. -/
structure Setting where
  config : UserConfig
  scope : Scope
  footprint : Footprint
  file : List Byte
  small : 9 * file.length + 2 ^ 22 < 0x555555554000
  text : List Byte

variable (X : Setting)

/-! ## Runs that end -/

def goal (text : List Byte) : TraceSpec interface := ⟨fun _ => True, Prints text, False⟩

/-- One instruction leads to `Q`, or ends the process well. -/
def Step (a : IntRegs) (v : View interface State)
    (Q : IntRegs → View interface State → Prop) : Prop :=
  ∀ σ (p : Program σ) x, (∀ b w, Q b w → p.After x b w) →
    p.Steps (fun _ _ _ => true) X.config X.footprint (.reliableOutput 1#64)
      (goal X.text) 0 x a v

/-- A tree of steps, each branch of which ends. -/
inductive Plan : IntRegs → View interface State → Type
  | step {a v} (Q) (now : Step X a v Q) (next : ∀ b w, Q b w → Plan b w) : Plan a v

def Halts (a : IntRegs) (v : View interface State) : Prop := Nonempty (Plan X a v)

def plans : Program (Σ a v, Plan X a v) where
  scope := X.scope
  At x a v := x.1 = a ∧ x.2.1 = v
  Next | ⟨_, _, .step _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩

variable {X} {a : IntRegs} {v : View interface State}

theorem Step.halts (now : Step X a v (Halts X)) : Halts X a v :=
  ⟨.step _ now fun _ _ => Classical.choice⟩

theorem Plan.ends (p : Plan X a v) : ((plans X).plan 0).Ends ⟨a, v, p⟩ := by
  induction p with
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..

theorem Halts.total {u} {s : UserMachine interface State} (halts : Halts X (intRegs u) v)
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ =>
      (goal X.text).post := by
  have ⟨p⟩ := halts
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (plans X).scope.linux
    (.reliableOutput 1#64) (goal X.text) ((plans X).plan 0) _ 0 ⟨_, _, p⟩ u v
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready
    ⟨plain, idle, rfl, rfl⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
  rintro ⟨_, _, _, now, next⟩ _ _ ⟨rfl, rfl⟩
  exact now _ _ _ fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩

/-! ## Code, registers, stack and output -/

abbrev Traces := List (Event interface) → Prop

def Wrote (bytes : List Byte) : Traces := fun trace =>
  trace.all (isTransfer writeCalls 1#64) = true ∧ output 1#64 trace = bytes

variable (X) in
/-- The file and the stack are in memory, and the trace is one of `out`. -/
structure Holds (stack : List U64) (out : Traces) (v : View interface State) : Prop where
  apart : v.kernel.space.Apart
  code : PointsTo v.kernel.space X.footprint v.mem .execute base X.file
  slots : ∃ free : List Byte, free.length + 8 * stack.length = 8 * X.file.length ∧
    ∀ kind ∈ [.read, .write], PointsTo v.kernel.space X.footprint v.mem kind
      (stackTop - 8 * X.file.length) (free ++ stack.flatMap Bits.toBytes)
  trace : out v.trace

/-- The address of code at the end of the file. -/
def Setting.address (X : Setting) (code : Code) : U64 :=
  .ofNat 64 (base + X.file.length - (assemble code).length)

def pointer (stack : List U64) : U64 := .ofNat 64 (stackTop - 8 * stack.length)

def encodes (i : Instr) : Bool := (encodePortably (Encode.baseline .long64 []) i).isSome

/-- The code ends the file, and each of its instructions has an encoding. -/
def Setting.EndsWith (X : Setting) (code : Code) : Prop :=
  assemble code <:+ X.file ∧ code.all encodes = true

variable (X) in
/-- Running from `code`, the rest of the file, meets the goal. -/
def Ends (code : Code) (g : Table Gpr U64) (stack : List U64) (out : Traces) : Prop :=
  X.EndsWith code → ∀ flags v, Holds X stack out v → Halts X ⟨g, X.address code, flags⟩ v

variable {body rest : Code} {g : Table Gpr U64} {stack : List U64} {out : Traces}
  {flags : Flags} {i : Instr} {r src : Gpr} {w : U64}

theorem assemble_append : assemble (body ++ rest) = assemble body ++ assemble rest :=
  List.flatMap_append

theorem Setting.EndsWith.after (here : X.EndsWith (body ++ rest)) : X.EndsWith rest :=
  ⟨(List.suffix_append ..).trans (assemble_append ▸ here.1),
    (Bool.and_eq_true_iff.1 (List.all_append ▸ here.2)).2⟩

theorem Setting.EndsWith.tail (here : X.EndsWith (i :: rest)) : X.EndsWith rest :=
  after (body := [i]) here

theorem Holds.fetches (m : Holds X stack out v) (here : X.EndsWith (i :: rest)) : ∃ bytes,
    Fetches (fun _ _ _ => true) X.config X.footprint ⟨g, X.address (i :: rest), flags⟩ v
      bytes i (X.address rest) := by
  have ⟨bytes, encoded⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 here.2).1
  have decodes cpu : Decodes cpu bytes i :=
    fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) encoded
  have first : assemble (i :: rest) = bytes ++ assemble rest := by simp [assemble, encoded]
  have ⟨before, split⟩ := first ▸ here.1
  have length := congrArg List.length split
  simp only [List.length_append] at length
  have := X.small
  have part : (X.file.drop before.length).take bytes.length = bytes := by simp [← split]
  rw [Setting.address, Setting.address, first, List.length_append, show base + X.file.length -
    (assemble rest).length = base + before.length + bytes.length by omega]
  exact ⟨_, .inCode m.code _ _ (congrArg (Bits.ofNat 64) (by omega)) (by omega)
    (by unfold base; omega) (part.symm ▸ decodes) fun _ _ _ => rfl⟩

theorem Holds.compute (m : Holds X stack out v) (here : X.EndsWith (i :: rest))
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i ⟨g, X.address rest, flags⟩ ⟨saved, v.mem, false⟩ fun b m =>
        Halts X b { v with mem := m }) :
    Halts X ⟨g, X.address (i :: rest), flags⟩ v :=
  Step.halts fun _ _ _ after => .compute (m.fetches here).choose_spec
    fun _ _ _ saved _ restarts r o now => (computes _ _ _ saved.user restarts r o now).mono
      fun _ _ _ ⟨saved, b, same, halts⟩ => ⟨saved, b, same, after _ _ halts⟩

theorem toNat_pointer : (pointer stack).toNat = stackTop - 8 * stack.length :=
  Nat.mod_eq_of_lt (by unfold stackTop ELF_ET_DYN_BASE; omega)

theorem pointer_cons (room : stack.length < X.file.length) :
    (pointer (w :: stack)).toNat % 8 = 0 ∧ (pointer (w :: stack)).toNat < 2 ^ 47 ∧
      pointer stack = pointer (w :: stack) + 8#64 := by
  have := X.small
  simp [← BitVec.toNat_inj, toNat_pointer, stackTop, ELF_ET_DYN_BASE]
  omega

theorem Holds.room (m : Holds X (w :: stack) out v) : stack.length < X.file.length := by
  have ⟨_, size, _⟩ := m.slots
  rw [List.length_cons] at size
  omega

theorem Holds.top (m : Holds X (w :: stack) out v) :
    PointsTo v.kernel.space X.footprint v.mem .read (pointer (w :: stack)).toNat w.toBytes := by
  have ⟨free, size, held⟩ := m.slots
  have := X.small
  have top := (held .read (.head _)).drop free.length
  rw [List.drop_left, List.flatMap_cons] at top
  rw [toNat_pointer, show stackTop - 8 * (w :: stack).length =
    stackTop - 8 * X.file.length + free.length by unfold stackTop ELF_ET_DYN_BASE; omega]
