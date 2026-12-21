-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Guest
import X86Run.Fast.SplitMix64

/-! Advance one processor by many steps of the machine. A step here answers one request, retires
an instruction, or fetches and decodes a whole one. What is rare is left to the interpreter. -/
namespace X86.Fast
open Decode
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ]

structure Policy where
  /-- How many times in 1000 a choice is taken. -/
  wild : Choice → Nat
  /-- How many steps in 1000 empty the oldest place of the queue. -/
  drain : UInt64
  /-- How long the store buffer may grow, and how many page walks are kept. -/
  (depth walks : Nat)
  /-- Every choice is 0. -/
  calm : Bool := false

/-- A value for a number that the model leaves open. One that may be a length is kept under 16. -/
def number (x : UInt64) (bound : Nat) (small : Bool) : Nat :=
  if small || (256 ≤ bound && bound < 4095) then (x % 16).toNat
  else if bound < 2 ^ 30 then (x >>> 2).toNat
  else (List.range (bound.log2 / 64)).foldl (fun v k => v <<< 64 + (mix (x + k.toUInt64)).toNat)
    x.toNat

@[specialize] def parse (ram : σ) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
  | .ret x, _ => some ([], x)
  | .next k, left + 1 =>
    let b := Ram.get ram a
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
  | _, _ => none

theorem parse_sound {ram : σ} {a p left y} (h : parse ram a p left = some y) :
    p.run y.1 = some y.2 := by
  induction left generalizing a p y with
  | zero => cases p <;> cases h; rfl
  | succ left ih =>
    cases p with
    | ret => cases h; rfl
    | next k =>
      obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 h
      exact @ih _ _ z g
    | _ => cases h

variable (policy : Policy) (i : Fin n) (cpu : CpuModel)

@[specialize] def decodeAt (cfg : Config n) (ram : σ) (mode : Mode) (apx : Bool) (a : Nat) :
    Option (Decoded cfg) :=
  match h : parse ram a (decode ⟨cfg.cpu i, mode, apx, false⟩) maxLength with
  | some y => some ⟨i, mode, apx, y.1, y.2, y.1.length, rfl, parse_sound h⟩
  | none => none

@[inline] def Decoded.fits (d : Decoded cfg) (v : View cfg σ) (a : Nat) : Bool :=
  d.core == i && d.mode == v.regs.mode && d.apx == apxOn v.regs && holds v.ram a d.bytes

/-- Start the model's instruction cycle, which fetches one byte at a time. -/
@[inline] def View.startSlowly (v : View cfg σ) : View cfg σ :=
  { v with status := .running .instruction (x86Isa cpu v.regs .instruction) }

/-- Run the instruction at physical address `a` if the memo has it, or else decode it. -/
@[inline] def View.startAt (v : View cfg σ) (a : Nat) (mapped : Nat → Bool) : View cfg σ :=
  let place := (a + i.val * 40503) % v.memo.size
  match (v.memo.getD place none).filter (·.fits i v a) with
  | some d =>
    if v.regs.rip.toNat % 4096 + d.length ≤ 4096 && mapped d.length && v.settled a d.length then
      let rest := afterFullFetch cpu v.regs d.instr (Bits.ofNat 64 d.length)
      { v with status := .running .instruction rest }
    else v.startSlowly cpu
  | none =>
    match decodeAt i cfg v.ram v.regs.mode (apxOn v.regs) a with
    | some d => { v with memo := v.memo.setIfInBounds place (some d) }
    | none => v.startSlowly cpu

/-- The processor can take an event before its next instruction. The first test only saves
time. -/
@[inline] def interrupted (c : Processor) : Bool :=
  let a := c.apic
  (a.irr != 0#256 || a.extIntPending.isSome || a.priorityRaced || a.nmiPending || a.initPending ||
    a.doorbell || c.regs.cr4.uintr) &&
    (c.nmiOrInitReady || c.interruptReady || (c.regs.takesUser a && c.regs.uintr.pending))

/-- `interrupted` is true whenever the processor may take an event between instructions. -/
theorem interrupted_of_accept {c : Processor} {p e a} (ready : c.status = .ready)
    (allowed : c.status.accepts e) (h : Accept p c.regs c.apic e a) : interrupted c := by
  have busy {v} (h : c.apic.deliverable = some v) : c.apic.irr ≠ 0#256 := fun zero => by
    simp [Apic.deliverable, VectorSet.highest, zero] at h
  unfold interrupted Processor.nmiOrInitReady Processor.initOrDivertedReady
    Processor.interruptReady
  cases h
  case diverted x on =>
    have : Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x :=
      List.any_eq_true.2 ⟨x, by cases x <;> decide, by simp [allowed, on]⟩
    rw [ready] at allowed
    cases found : c.apic.deliverable <;> cases x <;> cases allowed <;>
      simp only [Regs.diverts, Regs.arrived, Apic.raced] at on <;> grind
  all_goals grind [Apic.raced, Regs.takesUser, Status.accepts]

@[inline] def View.start (v : View cfg σ) : View cfg σ :=
  if interrupted v.core then { v with blocked := true }
  else if plain v.regs && flatAt v.regs v.regs.rip && owesNothing v.regs v.apic then
    match held v.tlb v.regs v.regs.rip (codeAccess v.regs) with
    | some w =>
      match address cfg.isRam v.regs.rip w with
      | .ok a => v.startAt i cpu a (a % 4096 + · ≤ 4096)
      | _ => v.startSlowly cpu
    | none =>
      match pair cpu v.guest v.regs.paging v.regs.rip (codeAccess v.regs) with
      | some p =>
        match through cpu cfg.isRam v.regs.paging v.regs.rip (codeAccess v.regs) p with
        | some a => v.startAt i cpu a (spans cpu cfg.isRam v.regs.paging (codeAccess v.regs) p v.regs.rip a)
        | none => v.startSlowly cpu
      | none => v.startSlowly cpu
  else v.startSlowly cpu

def marked (copies : List Prefetched) (kind : StoreKind) (loc : Unit → Loc) : List Prefetched :=
  if copies.isEmpty then copies else
    let loc := loc ()
    copies.map (·.note kind loc)

@[inline] def View.answer (v : View cfg σ) (seed : UInt64) (entry : EntryPoint) :
    (q : Req) → (q.Ans → Prog Regs) → View cfg σ
  | .any bound, k =>
    let n := if policy.calm then 0 else number (mix seed) bound v.small
    { v with status := .running entry (k (n % (bound + 1)))
             small := false }
  | .choice x, k =>
    let b := (cfg.profile x).pick ((mix seed % 1000).toNat < policy.wild x)
    { v with status := .running entry (k b), small := true }
  | .translate la acc, k =>
    match held v.tlb v.regs la acc with
    | some w => { v with status := .running entry (k (address cfg.isRam la w)) }
    | none =>
      match (pair cpu v.guest v.regs.paging la acc).bind (through cpu cfg.isRam v.regs.paging la acc) with
      | some a => { v with status := .running entry (k (.ok a)) }
      | none => v.fill cpu policy.walks la acc
  | .fetch loc, k =>
    if v.settled 0 0 && loc.all (v.settled · 1) then
      { v with status := .running entry (k (some (loc.map (Ram.get v.ram)))) }
    else { v with blocked := true }
  | .load loc, k =>
    let a := loc.headD 0
    let close := near v.queue a loc.length
    if !isRun a loc then { v with blocked := true }
    else if canLoad cfg.profile close loc then
      { v with status := .running entry (k (seen v.ram close a loc.length)) }
    else v.dequeue
  | .store kind bytes, k =>
    if policy.depth < v.queue.length then v.dequeue else
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.write kind bytes)]
             copies := marked v.copies kind fun _ => bytes.loc }
  | .rmw .lock loc f, k =>
    let a := loc.headD 0
    if !v.queue.isEmpty then v.dequeue
    else if isRun a loc then
      let old := seen v.ram [] a loc.length
      { v with status := .running entry (k old), ram := Ram.write v.ram (loc.place (f old))
               copies := marked v.copies .plain fun _ => loc }
    else { v with blocked := true }
  | .fence (.buffered .endString), k =>
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.fence .endString)] }
  -- A jump keeps the copies that non-temporal stores outdated. SDM 1 10.4.6.2.
  | .fence .discardRewritten, k =>
    { v with status := .running entry (k ())
             copies := v.copies.filter fun x => !x.rewritten || x.streamed }
  | .persist f, k => { v with status := .running entry (k ()), regs := f v.regs }
  | .virt (.isRam a), k => { v with status := .running entry (k (cfg.isRam a)) }
  | .virt (.notify _), k => { v with status := .running entry (k ()) }
  | _, _ => { v with blocked := true }

@[inline] def View.step (v : View cfg σ) (seed : UInt64) : View cfg σ :=
  if policy.drain != 0 && !v.queue.isEmpty && mix (seed + 1) % 1000 < policy.drain then
    v.dequeue
  else match v.status with
  | .ready => v.start i cpu
  | .running _ (.ret r) =>
    { v with regs := r, status := .ready, retired := v.retired + 1, small := false }
  | .running entry (.ask q k) => v.answer policy cpu seed entry q k
  | _ => { v with blocked := true }

/-- Also returns the fuel left. The view is passed by parts so that it is not allocated. -/
@[specialize] def burst (regs : Regs) (status : Status) (tlb : Tlb) (apic : Apic) (guest : GuestTlb) (ram : σ)
    (queue : List Slot) (copies : List Prefetched) (memo : Memo cfg) (retired : UInt64)
