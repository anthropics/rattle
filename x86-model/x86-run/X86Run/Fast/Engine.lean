




























               copies := marked v.copies .plain fun _ => loc }
             copies := marked v.copies kind fun _ => bytes.loc }
             copies := v.copies.filter fun x => !x.rewritten || x.streamed }
             small := false }
          (seed + 0x9E3779B97F4A7C15) fuel
          get_set_self, marked_eq, Ram.write_eq, Loc.newBytes_change]
          Memory.setPrefetched, Agent.isProcessor, BEq.rfl, Bool.and_self, if_true, set_set,
        (held_sound found).maps mapped room (of_decide_eq_true frame)
        burst regs status tlb apic guest ram queue copies memo retired small blocked
        exact (Contents.holds_place rfl).2 ((Ram.read_eq ..).trans (by rw [isRun_eq run]; rfl))
        exact canLoad_near View.queue_eq (run.symm ▸ ok)
        exact quiet ((pair_sound found).quiet h)
        match through cpu cfg.isRam v.regs.paging v.regs.rip (codeAccess v.regs) p with
        obtain ⟨_, found, h⟩ := Option.bind_eq_some_iff.1 h
        simp [RmwKind.noticed, Loc.change, Function.comp_def]
        | none => v.startSlowly cpu
        | some a => v.startAt i cpu a (spans cpu cfg.isRam v.regs.paging (codeAccess v.regs) p v.regs.rip a)
        ⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, false⟩ seed with
        ⟨x, 1, List.all_eq_true.1 h x m, Nat.le_refl _, Nat.lt_succ_self _⟩)
      (reads room.2) ok.2
      (⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, true⟩, fuel + 1)
      exact .startAt ready ok fun _ room frame =>
      exact @ih _ _ z g
      exact quiet (quiet_fetch (settled_keeps keeps) fun x m =>
      fun _ _ => .alone (.answer rfl .readApic) rfl).next
      have ⟨keeps, h⟩ := Bool.and_eq_true_iff.1 h
      let old := seen v.ram [] a loc.length
      let rest := afterFullFetch cpu v.regs d.instr (Bits.ofNat 64 d.length)
      List.any_eq_true.2 ⟨x, by cases x <;> decide, by simp [allowed, on]⟩
      Maps s i v v.regs.rip a size) : Next s i v (v.startAt i (cfg.cpu i) a mapped) := by
      match (pair cpu v.guest v.regs.paging la acc).bind (through cpu cfg.isRam v.regs.paging la acc) with
      match address cfg.isRam v.regs.rip w with
      match pair cpu v.guest v.regs.paging v.regs.rip (codeAccess v.regs) with
      match View.step policy i cpu
      next => exact .fill
      next h =>
      obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 h
      refine .access (.answer asking .load) rfl (.load _ ?_ ?_)
      refine .access (.answer asking .rmw) rfl (.rmw _ _ ?_ ?_) ?_
      set_set, get_set_self, marked_eq, entries, Slot.of]
      simp only [Regs.diverts, Regs.arrived, Apic.raced] at on <;> grind
      split
      split
      { v with status := .running .instruction rest }
      { v with status := .running entry (k (seen v.ram close a loc.length)) }
      { v with status := .running entry (k (some (loc.map (Ram.get v.ram)))) }
      { v with status := .running entry (k old), ram := Ram.write v.ram (loc.place (f old))
      | .ok a => v.startAt i cpu a (a % 4096 + · ≤ 4096)
      | _ => v.startSlowly cpu
      | none => v.fill cpu policy.walks la acc
      | none => v.startSlowly cpu
      | some a => { v with status := .running entry (k (.ok a)) }
      | some p =>
      | ⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, blocked⟩ =>
      · exact (Contents.holds_place rfl).2 ((seen_eq View.queue_eq rfl).trans (by rw [run]))
      · exact .startAt ready ok fun _ _ spans => (pair_sound found).maps spans
      · exact .startSlowly ready
      · rw [Loc.oldBytes_change]
      · rw [Loc.place_loc, ← run]
      · simp only [View.memory, Memory.land, Memory.overwrite, Memory.noteWrites,
      · simpa [Memory.canRmw, Memory.drained, View.queue_eq, entries] using empty
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (maps _ room.1.1 room.1.2) ok.1.2 fits.2 room.1.1)
    ((queue.get a).map .of) (copies.get a) memo 0
    (allowed : c.status.accepts e) (h : Accept p c.regs c.apic e a) : interrupted c := by
    (c.nmiOrInitReady || c.interruptReady || (c.regs.takesUser a && c.regs.uintr.pending))
    (c.status matches .running _ (.ask (.any _) _)) false seed fuel
    (maps : ∀ size, v.regs.rip.toNat % 4096 + size ≤ 4096 → mapped size = true →
    (memo : Memo cfg) : s.Reaches cfg (advance policy i fuel seed s memo).state := by
    (Next.burst (s := s.machine) (v := ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩) seed fuel)
    (ok : (plain v.regs && flatAt v.regs v.regs.rip && owesNothing v.regs v.apic) = true)
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
    (q : Req) → (q.Ans → Prog Regs) → View cfg σ
    (queue : List Slot) (copies : List Prefetched) (memo : Memo cfg) (retired : UInt64)
    (s : State n σ) (memo : Memo cfg) : Advanced cfg σ :=
    (seed : UInt64) : (fuel : Nat) → View cfg σ × Nat
    (small blocked : Bool)
    a.doorbell || c.regs.cr4.uintr) &&
    case isFalse => exact .startSlowly ready
    cases found : c.apic.deliverable <;> cases x <;> cases allowed <;>
    cases p with
    copies.map (·.note kind loc)
    else
    else if canLoad cfg.profile close loc then
    else if isRun a loc then
    else v.dequeue
    else v.startSlowly cpu
    else { v with blocked := true }
    else { v with blocked := true }
    exact .trans (.startSlowly ready) (isa_leads ok.1.1 fed (fetches
    have : Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x :=
    have := h entry k
    have fed := d.fed
    have fits := (Option.filter_eq_some_iff.1 hit).2
    have run := isRun_eq (by simpa using run)
    if !isRun a loc then { v with blocked := true }
    if !v.queue.isEmpty then v.dequeue
    if blocked then
    if policy.depth < v.queue.length then v.dequeue else
    if v.regs.rip.toNat % 4096 + d.length ≤ 4096 && mapped d.length && v.settled a d.length then
    if v.settled 0 0 && loc.all (v.settled · 1) then
    let a := loc.headD 0
    let a := loc.headD 0
    let b := (cfg.profile x).pick ((mix seed % 1000).toNat < policy.wild x)
    let b := Ram.get ram a
    let close := near v.queue a loc.length
    let loc := loc ()
    let n := if policy.calm then 0 else number (mix seed) bound v.small
    marked copies kind loc = copies.map (·.note kind (loc ())) := by
    match decodeAt i cfg v.ram v.regs.mode (apxOn v.regs) a with
    match held v.tlb v.regs la acc with
    match held v.tlb v.regs v.regs.rip (codeAccess v.regs) with
    next =>
    next => exact .dequeue
    next => exact .refl
    next => exact .refl
    next => exact .startSlowly ready
    next => exact .startSlowly ready
    next found =>
    next h =>
    next h => exact quiet (held_sound h).quiet
    next mapped =>
    next ok =>
    next run =>
    Next s i v (v.answer policy (cfg.cpu i) seed entry q k) := by
    Option (Decoded cfg) :=
    p.run y.1 = some y.2 := by
    Processor.interruptReady
    refine .access (.answer asking .store) rfl (.store ..) ?_
    rename_i empty
    rename_i room
    rename_i run
    rw [fits.1.1.1, fits.1.1.2, fits.1.2] at fed
    rw [ready] at allowed
    rwa [← asking] at this
    simp [Apic.deliverable, VectorSet.highest, zero] at h
    simp [View.memory, Memory.dropRewritten, Memory.setPrefetched, set_set, get_set_self]
    simp [View.memory, Memory.enqueue, Memory.setBuffer, Memory.noteWrites, Memory.setPrefetched,
    simp [View.memory, Memory.enqueue, Memory.setBuffer, set_set, get_set_self, entries, Slot.of]
    simp only [Decoded.fits, d.counted, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    split
    split
    split
    split
    split
    split
    split
    split
    split
    unfold Fast.burst
    v.dequeue
    v.guest v.ram v.queue v.copies v.memo v.retired v.small v.blocked seed fuel).1 := by
    x.toNat
    { v with regs := r, status := .ready, retired := v.retired + 1, small := false }
    { v with status := .running entry (k ())
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.fence .endString)] }
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.write kind bytes)]
    { v with status := .running entry (k (n % (bound + 1)))
    { v with status := .running entry (k b), small := true }
    | _ => cases h
    | next k =>
    | none =>
    | none =>
    | none => v.startSlowly cpu
    | ret => cases h; rfl
    | some d => { v with memo := v.memo.setIfInBounds place (some d) }
    | some w =>
    | some w => { v with status := .running entry (k (address cfg.isRam la w)) }
    · exact .dequeue
    · exact .dequeue
    · exact .refl
    · exact .refl
    · exact .refl
    · exact .startSlowly ready
    · exact .trans (.step (v := { v with blocked := false })) (ih _)
   v.memo, left + v.blocked.toNat, v.retired⟩
  (a.irr != 0#256 || a.extIntPending.isSome || a.priorityRaced || a.nmiPending || a.initPending ||
  (depth walks : Nat)
  -- A jump keeps the copies that non-temporal stores outdated. SDM 1 10.4.6.2.
  .alone (.start ready) rfl
  /-- Every choice is 0. -/
  /-- How long the store buffer may grow, and how many page walks are kept. -/
  /-- How many steps in 1000 empty the oldest place of the queue. -/
  /-- How many times in 1000 a choice is taken. -/
  /-- Not zero if the next step of the processor is for the interpreter. -/
  all_goals grind [Apic.raced, Regs.takesUser, Status.accepts]
  calm : Bool := false
  case diverted x on =>
  case isFalse => exact .startSlowly ready
  cases copies <;> rfl
  cases h
  d.core == i && d.mode == v.regs.mode && d.apx == apxOn v.regs && holds v.ram a d.bytes
  drain : UInt64
  dsimp only
  else (List.range (bound.log2 / 64)).foldl (fun v k => v <<< 64 + (mix (x + k.toUInt64)).toNat)
  else if bound < 2 ^ 30 then (x >>> 2).toNat
  else if plain v.regs && flatAt v.regs v.regs.rip && owesNothing v.regs v.apic then
  else match v.status with
  else v.startSlowly cpu
  erw [set_get s.cores, set_get s.mem.prefetched]
  exact .start
  have : (s.cores.get i).readAhead = .none := by simpa using none
  have busy {v} (h : c.apic.deliverable = some v) : c.apic.irr ≠ 0#256 := fun zero => by
  have quiet {a} (h : Quiet s i v q a) : Next s i v { v with status := .running entry (k a) } := by
  if (s.cores.get i).readAhead.isSome then ⟨s, memo, 1, 0⟩ else
  if copies.isEmpty then copies else
  if interrupted v.core then { v with blocked := true }
  if policy.drain != 0 && !v.queue.isEmpty && mix (seed + 1) % 1000 < policy.drain then
  if small || (256 ≤ bound && bound < 4095) then (x % 16).toNat
  induction fuel generalizing v seed with
  induction left generalizing a p y with
  left : Nat
  let (c, a) := (cores.get i, Agent.processor i)
  let (v, left) := burst policy i (cfg.cpu i) c.regs c.status c.tlb c.apic c.guestTlb ram
  let a := c.apic
  let place := (a + i.val * 40503) % v.memo.size
  let ⟨cores, ⟨ram, queue, copies⟩, platform⟩ := s
  match (v.memo.getD place none).filter (·.fits i v a) with
  match h : parse ram a (decode ⟨cfg.cpu i, mode, apx, false⟩) maxLength with
  memo : Memo cfg
  next =>
  next =>
  next => exact .refl
  next d hit =>
  next found =>
  next h => exact .alone (.commit h) rfl
  next h => exact .answer h
  next h => exact .start h
  next none =>
  refine Lts.Reachable.trans ?_
  rename_i ok
  retired : UInt64
  simp only [View.machine, View.memory, State.machine, entries_of, set_get, View.core, ← this]
  split
  split
  split
  split
  split
  split
  split
  split
  state : State n σ
  unfold advance
  unfold interrupted Processor.nmiOrInitReady Processor.initOrDivertedReady
  unfold View.answer
  unfold View.start
  unfold View.startAt
  unfold View.step
  wild : Choice → Nat
  { v with status := .running .instruction (x86Isa cpu v.regs .instruction) }
  | .any bound, k =>
  | .choice x, k =>
  | .fence (.buffered .endString), k =>
  | .fence .discardRewritten, k =>
  | .fetch loc, k =>
  | .load loc, k =>
  | .next k, left + 1 =>
  | .persist f, k => { v with status := .running entry (k ()), regs := f v.regs }
  | .ready => v.start i cpu
  | .ret x, _ => some ([], x)
  | .rmw .lock loc f, k =>
  | .running _ (.ret r) =>
  | .running entry (.ask q k) => v.answer policy cpu seed entry q k
  | .store kind bytes, k =>
  | .translate la acc, k =>
  | .virt (.isRam a), k => { v with status := .running entry (k (cfg.isRam a)) }
  | .virt (.notify _), k => { v with status := .running entry (k ()) }
  | 0 => (⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, blocked⟩, 0)
  | _ => { v with blocked := true }
  | _, _ => none
  | _, _ => { v with blocked := true }
  | fuel + 1 =>
  | none =>
  | none => none
  | some d =>
  | some y => some ⟨i, mode, apx, y.1, y.2, y.1.length, rfl, parse_sound h⟩
  | succ fuel ih =>
  | succ left ih =>
  | zero => cases p <;> cases h; rfl
  | zero => exact .refl
  · exact .alone (.answer asking (.any (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))) rfl
  · exact .alone (.answer asking (.choice (Policy.admits_pick _ _))) rfl
  · exact .alone (.answer asking .persist) rfl
  · exact .alone (e := .tau) (.answer asking (.virt (q := .isRam _))) rfl
  · exact .alone (e := .tau) (.answer asking (.virt (q := .notify _))) rfl
  · exact .dequeue
  · exact .refl
  · exact .refl
  · exact .start
  · extract_lets a close
  · extract_lets a old
  · refine .access (.answer asking .fence) rfl (.buffered _) ?_
  · refine .access (.answer asking .fence) rfl .discardRewritten ?_
  · split
  · split
  · split
  ⟨⟨cores.set i v.core, ⟨v.ram, queue.set a (entries v.queue), copies.set a v.copies⟩, platform⟩,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Advance one processor by many steps of the machine. A step here answers one request, retires
/-- `interrupted` is true whenever the processor may take an event between instructions. -/
/-- A value for a number that the model leaves open. One that may be a length is kept under 16. -/
/-- Also returns the fuel left. The view is passed by parts so that it is not allocated. -/
/-- Run the instruction at physical address `a` if the memo has it, or else decode it. -/
/-- Start the model's instruction cycle, which fetches one byte at a time. -/
/-- The processor can take an event before its next instruction. The first test only saves
/-- Up to `fuel` steps of processor `i`. The memo must not be empty. -/
@[inline] def Decoded.fits (d : Decoded cfg) (v : View cfg σ) (a : Nat) : Bool :=
@[inline] def interrupted (c : Processor) : Bool :=
@[inline] def View.answer (v : View cfg σ) (seed : UInt64) (entry : EntryPoint) :
@[inline] def View.start (v : View cfg σ) : View cfg σ :=
@[inline] def View.startAt (v : View cfg σ) (a : Nat) (mapped : Nat → Bool) : View cfg σ :=
@[inline] def View.startSlowly (v : View cfg σ) : View cfg σ :=
@[inline] def View.step (v : View cfg σ) (seed : UInt64) : View cfg σ :=
@[specialize] def advance (policy : Policy) (i : Fin n) (fuel : Nat) (seed : UInt64)
@[specialize] def burst (regs : Regs) (status : Status) (tlb : Tlb) (apic : Apic) (guest : GuestTlb) (ram : σ)
@[specialize] def decodeAt (cfg : Config n) (ram : σ) (mode : Mode) (apx : Bool) (a : Nat) :
@[specialize] def parse (ram : σ) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
an instruction, or fetches and decodes a whole one. What is rare is left to the interpreter. -/
def marked (copies : List Prefetched) (kind : StoreKind) (loc : Unit → Loc) : List Prefetched :=
def number (x : UInt64) (bound : Nat) (small : Bool) : Nat :=
end X86.Fast
import X86Run.Fast.Guest
import X86Run.Fast.SplitMix64
namespace X86.Fast
open Decode
structure Advanced (cfg : Config n) (σ : Type) where
structure Policy where
theorem advance_reaches (policy : Policy) (i : Fin n) (fuel seed) (s : State n σ)
theorem interrupted_of_accept {c : Processor} {p e a} (ready : c.status = .ready)
theorem marked_eq (copies kind loc) :
theorem Next.answer {seed entry q k} (asking : v.status = .running entry (.ask q k)) :
theorem Next.burst (seed fuel) : Next s i v (burst policy i (cfg.cpu i) v.regs v.status v.tlb v.apic
theorem Next.start (ready : v.status = .ready) : Next s i v (v.start i (cfg.cpu i)) := by
theorem Next.startAt {a mapped} (ready : v.status = .ready)
theorem Next.startSlowly (ready : v.status = .ready) : Next s i v (v.startSlowly (cfg.cpu i)) :=
theorem Next.step {seed} : Next s i v (v.step policy i (cfg.cpu i) seed) := by
theorem parse_sound {ram : σ} {a p left y} (h : parse ram a p left = some y) :
time. -/
variable (policy : Policy) (i : Fin n) (cpu : CpuModel)
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ]
variable {policy i} {s : X86Machine n} {v : View cfg σ}
