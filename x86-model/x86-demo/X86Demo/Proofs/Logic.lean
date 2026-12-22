





















































        (g.get r = 0#64 → Ends X rest g stack out) → Ends X tail g stack out) →
        (g.get r ≠ 0#64 → Ends X (repeatUntilZero r body ++ rest) g stack out) →
        Halts X b { v with mem := m }) :
      (g.set r (op.eval (.ofBitVec (g.get r)) (.ofBitVec (g.get src))).toBitVec) stack out) :
      (goal X.text) 0 x a v
      (goal X.text).post := by
      (goal X.text).post trace (.exited (status.slice 0 8))) :
      (stackTop - 8 * X.file.length) (free ++ stack.flatMap Bits.toBytes)
      bytes i (X.address rest) := by
      Ends X (body ++ tail) g stack out) :
      Ends X rest g' (w :: stack) (Wrote (bytes ++ [w.zext 8]))) :
      fun _ _ _ => ⟨⟨1#64, [], none⟩, ⟨rfl, .inr (Nat.le_refl _)⟩, (), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
      fun _ _ _ ⟨saved, b, same, halts⟩ => ⟨saved, b, same, after _ _ halts⟩
      Holds X (w :: stack) out { v with mem := v.kernel.space.store v.mem sp w.toBytes } := by
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      pointer stack = pointer (w :: stack) + 8#64 := by
      s.Computes i ⟨g, X.address rest, flags⟩ ⟨saved, v.mem, false⟩ fun b m =>
    (.reliableOutput 1#64) (goal X.text) ((plans X).plan 0) _ 0 ⟨_, _, p⟩ u v
    (assemble rest).length = base + before.length + bytes.length by omega]
    (Bool.and_eq_true_iff.1 (List.all_append ▸ here.2)).2⟩
    (Bool.and_eq_true_iff.2 ⟨(all_note ..).trans (writes.symm ▸ rfl), rfl⟩),
    (by simp [length_toBytes, eight])
    (by unfold base; omega) (part.symm ▸ decodes) fun _ _ _ => rfl⟩
    (computes : ∀ onFault env saved,
    (fun _ zf _ => congrArg not zf) here ?_ (by simpa using yes) (by simpa using no)) (split ▸ here)
    (fun e => jumps ▸ yes (tests f zf sf ▸ e) there f v m)
    (k : Ends X rest ((g.set .rax (.ofNat 64 (n / 10))).set .rdx (.ofNat 64 (n % 10))) stack out) :
    (k : Ends X rest ((g.set .rsp (pointer stack)).set r w) stack out) :
    (k : Ends X rest (g.set .rsp (pointer (w :: stack))) (w :: stack) out) :
    (k : Ends X rest (g.set r (op.eval (.ofBitVec (g.get r))).toBitVec) stack out) :
    (k : ∀ tail, (∀ g stack out,
    (List.append_assoc ..).trans (List.append_assoc ..)
    (no : (g.get r).msb = false → Ends X rest g stack out) :
    (no : taken = false → Ends X rest g stack out) :
    (pointer (w :: stack)).toNat % 8 = 0 ∧ (pointer (w :: stack)).toNat < 2 ^ 47 ∧
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready
    (Q : IntRegs → View interface State → Prop) : Prop :=
    (rdx : g.get .rdx = 0#64) (rcx : g.get .rcx = 10#64)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    (room : stack.length < X.file.length)
    (rsi : g.get .rsi = pointer (w :: stack)) (rdx : g.get .rdx = 1#64)
    (short : codeSize (repeatUntilZero r body) = codeSize (body ++ [test r]) + 2)
    (taken : ∀ g', g'.get .rsp = g.get .rsp → (g'.get .rax - g'.get .rdx).msb = false →
    (tests : ∀ f : Flags, f.zf = (g.get r == 0#64) → f.sf = (g.get r).msb → cond.holds f = taken)
    (there : X.EndsWith target) (jumps : X.address target = X.address rest + offset)
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (yes : taken = true → Ends X target g stack out)
    .divTen small rax rdx rcx fun f => k here.tail f v m
    .exit (m.fetches here).choose_spec rfl (good _ m.trace))
    .pop plain restarts aligned low rsp m.top ((up ▸ k :) here.tail _ _ m.pop)
    .push plain restarts aligned low (rsp.trans up) held eight (k here.tail _ _ pushed)
    .testSelf fun f zf sf _ => m.compute here.tail fun _ _ _ _ _ => ?_
    congr (congrArg _ back.rax) (back.kept rdx rfl)
    Ends X (alu op r src :: rest) g stack out :=
    Ends X (div .rcx :: rest) g stack out :=
    Ends X (exit status ++ rest) g stack out :=
    Ends X (i :: rest) g stack out :=
    Ends X (ifNegative r body ++ rest) g stack out :=
    Ends X (mov r src :: rest) g stack out :=
    Ends X (op.instr r :: rest) g stack out := by
    Ends X (op.instr r src :: rest) g stack out := by
    Ends X (pop r :: rest) g (w :: stack) out := by
    Ends X (push r :: rest) g stack out := by
    Ends X (repeatUntilZero r body ++ rest) g stack out := by
    Ends X (syscall :: rest) g (w :: stack) (Wrote bytes) := by
    Ends X (test r :: jumpIf cond offset :: rest) g stack out := by
    Fetches (fun _ _ _ => true) X.config X.footprint ⟨g, X.address (i :: rest), flags⟩ v
    fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) encoded
    fun _ _ _ saved _ restarts r o now => (computes _ _ _ saved.user restarts r o now).mono
    fun _ ⟨g', _, _⟩ back => next _ _ ?_⟩
    fun e => no (tests f zf sf ▸ e) here.tail.tail f v m
    Halts X ⟨g, X.address (i :: rest), flags⟩ v :=
    have most := sent.most
    here.tail.tail.after (address_add here.tail.tail) (by simpa using no) (by simpa using yes) here
    let sp := (pointer (w :: stack)).toNat
    m.code.store_outside m.apart (.inl (by unfold base stackTop ELF_ET_DYN_BASE; omega)),
    omega
    omega
    output_answered.trans (congr (congrArg _ output) taken_write)⟩
    p.Steps (fun _ _ _ => true) X.config X.footprint (.reliableOutput 1#64)
    PointsTo v.kernel.space X.footprint v.mem .read (pointer (w :: stack)).toNat w.toBytes := by
    simp_all [movedNothing, ← BitVec.toNat_inj, Bits.toNat]
    stackTop - 8 * X.file.length + free.length by unfold stackTop ELF_ET_DYN_BASE; omega]
    stackTop - 8 * X.file.length + lower.length by simp [stackTop, ELF_ET_DYN_BASE]; omega]
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ =>
    unfold stackTop ELF_ET_DYN_BASE taskSize pageBytes
    X.address rest = X.address (body ++ rest) + codeSize body := by
    { m with trace := (one ▸ wrote :) }
    ∀ kind ∈ [.read, .write], PointsTo v.kernel.space X.footprint v.mem kind
    ∃ old, old.length = 8 ∧ PointsTo v.kernel.space X.footprint v.mem .write sp old ∧
    ⟨_, _, (List.take_append_drop (free.length - 8) free).symm, by simp; omega⟩
    ⟨lower, by simp; omega, fun kind use => ?_⟩, m.trace⟩
    ⟨plain, idle, rfl, rfl⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
    ⟨rax, congrArg Param.int.truncate rdi, rsi, rdx, ?_⟩ rfl (m.top.take 1) rfl
    ⟨trivial, fun _ _ => ⟨rfl, .inr rfl⟩,
  .ofNat 64 (base + X.file.length - (assemble code).length)
  after (body := [i]) here
  all_goals exact alu k
  apart : v.kernel.space.Apart
  assemble code <:+ X.file ∧ code.all encodes = true
  At x a v := x.1 = a ∧ x.2.1 = v
  case mul => exact sets .imul k
  cases back.rip
  cases op
  cases op
  code : PointsTo v.kernel.space X.footprint v.mem .execute base X.file
  config : UserConfig
  exact ((held kind use).left.store_outside m.apart (.inl (Nat.le_refl _))).append stored
  exact .jcc (jumps ▸ by simp [Setting.address, base]; omega)
  exact congrArg _ (by omega)
  exact m.compute here fun _ _ _ plain restarts =>
  exact m.compute here fun _ _ _ plain restarts =>
  exact now _ _ _ fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩
  exact taken g' (back.kept rfl rfl) (by rw [less, one]; rfl) here.tail _ _
  exact top.left
  exact ⟨_, .inCode m.code _ _ (congrArg (Bits.ofNat 64) (by omega)) (by omega)
  file : List Byte
  footprint : Footprint
  fun here => branch (taken := !(g.get r).msb) (fun _ _ sf => congrArg not sf)
  fun here _ v m => m.compute here fun _ _ _ _ _ =>
  fun here _ v m => m.compute here fun _ _ _ _ _ => sets _ _ _ _ fun f => k here.tail f v m
  have := here.1.length_le
  have := X.small
  have := X.small
  have := X.small
  have := X.small
  have := X.small
  have back := address_add here
  have decodes cpu : Decodes cpu bytes i :=
  have first : assemble (i :: rest) = bytes ++ assemble rest := by simp [assemble, encoded]
  have length := congrArg List.length split
  have less : g'.get .rax - g'.get .rdx = reply.result - 1#64 :=
  have one : reply.result = 1#64 := by
  have part : (X.file.drop before.length).take bytes.length = bytes := by simp [← split]
  have space := upper .write (.tail _ (.head _))
  have split : Demo.repeatUntilZero r body ++ rest = body ++ test r :: jumpIf _ _ :: rest :=
  have stored := (upper kind use).store (bytes := w.toBytes) space m.apart
  have top := (held .read (.head _)).drop free.length
  have upper kind use := List.drop_left ▸ (held kind use).drop lower.length
  have wrote : Wrote (bytes ++ _) after.trace := ⟨(all_note ..).trans
  have ⟨_, size, _⟩ := m.slots
  have ⟨aligned, low, up⟩ := pointer_cons (w := g.get r) room
  have ⟨aligned, low, up⟩ := pointer_cons (w := w) m.room
  have ⟨before, split⟩ := first ▸ here.1
  have ⟨bytes, encoded⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 here.2).1
  have ⟨free, size, held⟩ := m.slots
  have ⟨free, size, held⟩ := m.slots
  have ⟨free, size, held⟩ := m.slots
  have ⟨moved, quiet⟩ := allowed rfl
  have ⟨old, eight, held, pushed⟩ := m.push (w := g.get r) room
  have ⟨p⟩ := halts
  have ⟨writes, output⟩ := m.trace
  induction p with
  intro here
  intro here _ v m
  intro here _ v m
  intro reply sent ⟨_, _, _, allowed⟩
  let after := v.answered 0 _ reply
  List.flatMap_append
  movImm (movImm fun here _ _ m => Step.halts fun _ _ _ _ =>
  Nat.mod_eq_of_lt (by unfold stackTop ELF_ET_DYN_BASE; omega)
  Next | ⟨_, _, .step _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩
  obtain ⟨lower, old, rfl, eight⟩ : ∃ lower old, free = lower ++ old ∧ old.length = 8 :=
  omega
  omega
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (plans X).scope.linux
  refine .write (fd := 1#64) (bytes := [w.zext 8]) (m.fetches here).choose_spec
  refine fun here _ v m => m.compute here fun _ _ _ _ _ =>
  refine fun here _ v m => Step.halts fun _ _ _ next => ?_
  refine k _ (fun g _ _ yes no => branch (taken := g.get r != 0#64)
  refine ⟨old, eight, space.left, m.apart,
  refine ⟨trivial, fun _ raised => (nomatch quiet.symm.trans raised),
  rintro ⟨_, _, _, now, next⟩ _ _ ⟨rfl, rfl⟩
  rw [assemble_append, List.length_append] at this ⊢
  rw [back, short, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  rw [length_toBytes, List.drop_left' eight] at stored
  rw [List.append_assoc] at held
  rw [List.drop_left, List.flatMap_cons] at top
  rw [List.length_append] at size
  rw [List.length_cons] at size
  rw [Setting.address, Setting.address, codeSize, Bits.ofNat, ← BitVec.ofNat_add]
  rw [Setting.address, Setting.address, first, List.length_append, show base + X.file.length -
  rw [split]
  rw [toNat_pointer, show stackTop - 8 * (w :: stack).length =
  rw [toNat_pointer, show stackTop - 8 * (w :: stack).length =
  scope : Scope
  scope := X.scope
  sets (.alu op) k
  sets .mov k
  sets .movImm k
  simp [← BitVec.toNat_inj, toNat_pointer, stackTop, ELF_ET_DYN_BASE]
  simp only [List.length_append] at length
  slots : ∃ free : List Byte, free.length + 8 * stack.length = 8 * X.file.length ∧
  small : 9 * file.length + 2 ^ 22 < 0x555555554000
  Step.halts fun _ _ _ after => .compute (m.fetches here).choose_spec
  subst value
  text : List Byte
  trace : out v.trace
  trace.all (isTransfer writeCalls 1#64) = true ∧ output 1#64 trace = bytes
  X.EndsWith code → ∀ flags v, Holds X stack out v → Halts X ⟨g, X.address code, flags⟩ v
  { m with slots := ⟨free ++ w.toBytes, by simp_all [length_toBytes]; omega, by simpa using held⟩ }
  {flags : Flags} {i : Instr} {r src : Gpr} {w : U64}
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..
  | step {a v} (Q) (now : Step X a v Q) (next : ∀ b w, Q b w → Plan b w) : Plan a v
  · exact sets .neg k
  · exact sets .not k
  · rw [toNat_pointer]
  ∀ σ (p : Program σ) x, (∀ b w, Q b w → p.After x b w) →
  ⟨(List.suffix_append ..).trans (assemble_append ▸ here.1),
  ⟨.step _ now fun _ _ => Classical.choice⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Code, registers, stack and output -/
/-! ## Runs that end -/
/-! ## The rules -/
/-! A program logic for the compiler's code, with one rule for each instruction. -/
/-- A tree of steps, each branch of which ends. -/
/-- One instruction leads to `Q`, or ends the process well. -/
/-- Running from `code`, the rest of the file, meets the goal. -/
/-- Test a register and jump to `target`. -/
/-- The address of code at the end of the file. -/
/-- The code ends the file, and each of its instructions has an encoding. -/
/-- The file and the stack are in memory, and the trace is one of `out`. -/
/-- What is fixed during a run. -/
@[expose] public section
abbrev Traces := List (Event interface) → Prop
def encodes (i : Instr) : Bool := (encodePortably (Encode.baseline .long64 []) i).isSome
def Ends (code : Code) (g : Table Gpr U64) (stack : List U64) (out : Traces) : Prop :=
def goal (text : List Byte) : TraceSpec interface := ⟨fun _ => True, Prints text, False⟩
def Halts (a : IntRegs) (v : View interface State) : Prop := Nonempty (Plan X a v)
def plans : Program (Σ a v, Plan X a v) where
def pointer (stack : List U64) : U64 := .ofNat 64 (stackTop - 8 * stack.length)
def Setting.address (X : Setting) (code : Code) : U64 :=
def Setting.EndsWith (X : Setting) (code : Code) : Prop :=
def Step (a : IntRegs) (v : View interface State)
def Wrote (bytes : List Byte) : Traces := fun trace =>
end Ends
end X86.Demo
inductive Plan : IntRegs → View interface State → Type
module
namespace Ends
namespace X86.Demo
open User Linux WpEnv
public import X86.Proofs.Encode.RoundTrip
public import X86Demo.Compiler
public import X86Demo.ProofInfra.Proofs.Adequate
public import X86Demo.ProofInfra.Proofs.Program
public import X86Demo.ProofInfra.Proofs.Trace
public import X86Demo.Proofs.Instructions
structure Holds (stack : List U64) (out : Traces) (v : View interface State) : Prop where
structure Setting where
theorem address_add (here : X.EndsWith (body ++ rest)) :
theorem alu {op} (k : Ends X rest (g.set r (op.apply (g.get r) (g.get src))) stack out) :
theorem assemble_append : assemble (body ++ rest) = assemble body ++ assemble rest :=
theorem binary {op : BinOp} (k : Ends X rest
theorem branch {cond offset target} {taken : Bool}
theorem divTen {n} (small : n < 2 ^ 64) (rax : g.get .rax = .ofNat 64 n)
theorem exit {status} (good : ∀ trace, out trace →
theorem Halts.total {u} {s : UserMachine interface State} (halts : Halts X (intRegs u) v)
theorem Holds.compute (m : Holds X stack out v) (here : X.EndsWith (i :: rest))
theorem Holds.fetches (m : Holds X stack out v) (here : X.EndsWith (i :: rest)) : ∃ bytes,
theorem Holds.pop (m : Holds X (w :: stack) out v) : Holds X stack out v :=
theorem Holds.push (m : Holds X stack out v) (room : stack.length < X.file.length) :
theorem Holds.room (m : Holds X (w :: stack) out v) : stack.length < X.file.length := by
theorem Holds.top (m : Holds X (w :: stack) out v) :
theorem ifNegative (yes : (g.get r).msb = true → Ends X (body ++ rest) g stack out)
theorem mov (k : Ends X rest (g.set r (g.get src)) stack out) :
theorem movImm (k : Ends X rest (g.set r w) stack out) : Ends X (movImm r w :: rest) g stack out :=
theorem Plan.ends (p : Plan X a v) : ((plans X).plan 0).Ends ⟨a, v, p⟩ := by
theorem pointer_cons (room : stack.length < X.file.length) :
theorem pop (rsp : g.get .rsp = pointer (w :: stack))
theorem push (value : g.get r = w) (rsp : g.get .rsp = pointer stack)
theorem repeatUntilZero
theorem sets {value} (sets : Sets i r value) (k : Ends X rest (g.set r (value g)) stack out) :
theorem Setting.EndsWith.after (here : X.EndsWith (body ++ rest)) : X.EndsWith rest :=
theorem Setting.EndsWith.tail (here : X.EndsWith (i :: rest)) : X.EndsWith rest :=
theorem Step.halts (now : Step X a v (Halts X)) : Halts X a v :=
theorem toNat_pointer : (pointer stack).toNat = stackTop - 8 * stack.length :=
theorem unary {op : UnOp}
theorem write {bytes} (rax : g.get .rax = 1#64) (rdi : g.get .rdi = 1#64)
variable (X : Setting)
variable (X) in
variable (X) in
variable {body rest : Code} {g : Table Gpr U64} {stack : List U64} {out : Traces}
variable {X} {a : IntRegs} {v : View interface State}
