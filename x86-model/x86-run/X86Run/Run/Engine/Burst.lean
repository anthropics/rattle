






























              (splitmix64 seed) fuel
            found.isSome && r.rip.toNat % 4096 + d.length ≤ 4096 && holds ram a d.bytes
            let memo := memo.add setup ram a
            let rest := afterFetch cpu r d.instr (.ofNat 64 d.length)
            runInstructions cpu system ⟨r, instructionCycle.run cpu r, ram, tlb⟩ memo
            runInstructions cpu system ⟨r, rest, ram, tlb⟩ memo (splitmix64 seed) fuel
          let a := found.getD 0
          let fits := fun d : Decoded setup =>
          match (memo.getD (a % 2 ^ 20) none).filter fits with
          | none =>
          | some d =>
        (k (if buffer.kind == .read then s.ram.bytes loc else []))
        contested := pins.contested.filter (!loc.contains ·) }
        held := ⟨buffer, loc, true⟩ :: pins.held
        tlb.address ram .execute r.rip.toNat fun (tlb, ram, found) =>
      else ⟨⟨saved, .ret r, ram, tlb⟩, memo, fuel⟩
      exact @ih _ _ z g
      exact ⟨t, ram, rfl, by simp [AddressSpace.lookup, ← hit.1, ← current, Option.filter, hit.2]⟩
      if usual system r && fuel != 0 then
      let kernel := s.seen setup.kernel i
      let pins := { pins with
      let pins := { pins with held := ⟨buffer, loc, false⟩ :: pins.held }
      match found with
      obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 h
      runInstructions setup (setup.host.cfg.cpu 0) system ⟨saved, rest, ram, tlb⟩ memo seed fuel
      t.address ram kind la k = k (u, held, space.lookup kind la) := by
      transfer { s with kernel := f kernel } i pins (k kernel)
      transfer { s with kernel } i pins
      transfer { s with kernel } i pins (k (s.ram.bytes loc))
      transfer { s with kernel } i { pins with held := ⟨buffer, loc, false⟩ :: pins.held } (k ())
      | none => ⟨saved, .ask (.translate la acc) k, ram, tlb⟩
      | some a => serve saved ram tlb seed (k (.ok a))
    && (r.cs.codeSize = .code64 && r.rip.toNat < 2 ^ 47)
    (k : Tlb space × Ram × Option PAddr → α) : α :=
    (memo : DecodeCache setup) (seed : UInt64) : (fuel : Nat) → Result setup (View space)
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
    .mapped _ | .mappingsWritable _ | .growing .. | .started .. | .forked _ (some _) _)
    cases p with
    DecodeCache setup :=
    else k (t.miss ram kind la)
    else s.set i (.inKernel pins (.ask (.getModify f) k))
    if !s.lastEvent.any needsHost && !pins.held.isEmpty then
    if page = la / 4096 ∧ m.allows kind then k (t, ram, some (m.frame * 4096 + la % 4096))
    KernelProg interface κ UserRegs → RunState κ
    let b := (ram.byte a).toBitVec
    let kernel := s.seen setup.kernel i
    let kernel := s.seen setup.kernel i
    let kernel := s.seen setup.kernel i
    let kernel := s.seen setup.kernel i
    let old := ram.read loc
    let part := min size ((la + size - 1) % 4096 + 1)
    let space := setup.kernel.space (s.seen setup.kernel i)
    let system := setup.system (setup.kernel.hasTiles (s.seen setup.kernel i) i)
    let threads := threads.set i (.running y.state.saved false y.state.rest)
    let tlb : Tlb space := .replicate 256 ⟨0, space.get 0, rfl⟩
    let y :=
    let ⟨ram, threads, kernel, queue, copies, last, status⟩ := s
    match located (.forStore a bytes) (setup.kernel.reach kernel) with
    match located buffer (setup.kernel.reach kernel) with
    match located buffer (setup.kernel.reach kernel) with
    match located buffer (setup.kernel.reach kernel) with
    match serve setup.takes v.saved v.ram v.tlb seed v.rest with
    match space.lookup kind (la + size - part) with
    next => exact ⟨_, _, ram.contents_hold _, rfl⟩
    next hit =>
    p.run y.1 = some y.2 := by
    Result setup (RunState κ) :=
    serve saved (ram.write (loc.place (f old))) tlb seed (k old)
    split
    Tlb space × Ram × Option PAddr :=
    tlb.address ram acc.kind la.toNat fun (tlb, ram, found) =>
    | _ => cases h
    | next k =>
    | none => none
    | none => s.set i (.inKernel pins (.ask (.pin buffer) k))
    | none => s.set i (.inKernel pins (.ask (.pinLoose buffer) k))
    | none => s.set i (.inKernel pins (.ask (.pinRead buffer) k))
    | none => s.set i (.inKernel pins (.ask (.store a bytes) k))
    | ret => cases h; rfl
    | some a => locate space kind la (size - part) (List.range' a part ++ rest)
    | some loc =>
    | some loc =>
    | some loc =>
    | some loc => transfer { s with kernel, ram := s.ram.place loc bytes } i pins (k ())
    | v => ⟨v, memo, fuel + 1⟩
    | ⟨saved, .ret r, ram, tlb⟩ =>
    ∃ u held, held.contents = ram.contents ∧
    ⟨fun same => Table.ext _ _ fun k => same k.toFin, fun same _ => same ▸ rfl⟩
    ⟨⟨y.state.ram, threads, kernel, queue, copies, last, status⟩, y.memo, y.left⟩
  (t.setIfInBounds (la / 4096 % 256) ⟨la / 4096, _, rfl⟩, ram.hold (found.getD 0 / 4096), found)
  /-- The number of instructions not run. -/
  bytes : List Byte
  counted : length = bytes.length
  Cr3, Cr4, Xcr0, Efer, Dr6, Dr7, DebugCtl, Debug, Star, Sysenter, CetControl, Cet, FredConfig,
  current : mapping = space.get page
  decidable_of_iff (∀ k : Fin 4, t.get (.ofFin k) = u.get (.ofFin k))
  fed : setup.parser.run bytes = some instr
  first | exact withPtrEqDecEq x y fun _ => inferInstance | infer_instance
  Fred, Uintr, Vmcs, VmxRoot, VmxExit, PauseLoop, DeepWait, Timeout, VmxGuest, SvmGuest, VirtMode,
  if !s.clean i then ⟨s, memo, fuel⟩ else
  if size = 0 then some rest else
  induction left generalizing a p y with
  instr : Instr
  Lease, InjectedData, Virt, SystemRegs
  left : Nat
  length : Nat
  let found := space.lookup kind la
  locate space x.kind x.start.toNat x.size []
  mapping : Option Mapping
  match h : parse ram a setup.parser maxLength with
  match s.threads.get i with
  match t[la / 4096 % 256]? with
  memo : DecodeCache setup
  next => exact ⟨_, _, ram.contents_hold _, rfl⟩
  next current _ =>
  page : Nat
  ram : Ram
  rest : Prog Regs
  same r.system system && nothingPending r.hidden
  saved : Regs
  split
  state : σ
  tlb : Tlb space
  unfold Tlb.address
  | .ask (.any bound) k => serve saved ram tlb (nextSeed seed) (k (uniform bound seed))
  | .ask (.choice d) k => serve saved ram tlb seed (k (takes d))
  | .ask (.fence _) k => serve saved ram tlb seed (k ())
  | .ask (.fetch loc) k => serve saved ram tlb seed (k (some (loc.map (ram.byte · |>.toBitVec))))
  | .ask (.getModify f) k =>
  | .ask (.load loc) k => serve saved ram tlb seed (k (ram.read loc))
  | .ask (.persist f) k => serve (f saved) ram tlb seed (k ())
  | .ask (.pin buffer) k =>
  | .ask (.pinLoose buffer) k =>
  | .ask (.pinRead buffer) k =>
  | .ask (.rmw .lock loc f) k =>
  | .ask (.store _ bytes) k => serve saved (ram.write bytes) tlb seed (k ())
  | .ask (.store a bytes) k =>
  | .ask (.translate la acc) k =>
  | .inKernel pins rest => ⟨transfer setup s i pins rest, memo, fuel⟩
  | .next k, left + 1 =>
  | .notice _ (.sigaction number _) => number == SIGCHLD
  | .notice _ what => (what matches
  | .ret x, _ => some ([], x)
  | .running saved false rest =>
  | 0 => ⟨v, memo, 0⟩
  | [] => true
  | _ => false
  | _ => false
  | _ => k (t.miss ram kind la)
  | _ => ⟨s, memo, fuel⟩
  | _, _ => none
  | b :: rest => (ram.byte a).toBitVec == b && holds ram (a + 1) rest
  | fuel + 1 =>
  | none => memo
  | rest => s.set i (.inKernel pins rest)
  | rest => ⟨saved, rest, ram, tlb⟩
  | some y => memo.setIfInBounds (a % 2 ^ 20) (some ⟨y.1, y.2, y.1.length, rfl, parse_sound h⟩)
  | some ⟨page, some m, _⟩ =>
  | succ left ih =>
  | zero => cases p <;> cases h; rfl
  | ⟨.none, false, .no, false, none, _, _⟩ => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Many steps of one thread at once. Its stores go straight to memory, translations and decoded
/-- Answer requests up to the end of the instruction or a rare request. -/
/-- Look up an address, and go on with the result. -/
/-- Quick when both are the same object, except on Lean 4.36 or later, which has no safe test. -/
/-- The addresses of `size` bytes from `la`, found page by page and put before `rest`. -/
/-- The host acts on it before the next step. -/
/-- The instruction ended as usual, in 64-bit code. -/
/-- The parts of the state that a running thread changes. -/
/-- The steps in the kernel that pin, read or store whole buffers, and changes of state between
/-- Up to `fuel` instructions of thread `i`. -/
@[inline] def nothingPending : HiddenRegs → Bool
@[inline] def quickEq {α : Type} [DecidableEq α] (x y : α) : Decidable (x = y) := by
@[inline] def same (x y : SystemRegs) : Bool := @decide _ (quickEq x y)
@[inline] def Tlb.address {α : Type} (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat)
@[inline] def usual (system : SystemRegs) (r : Regs) : Bool :=
@[noinline] def DecodeCache.add (memo : DecodeCache setup) (ram : @& Ram) (a : Nat) :
@[noinline] def Tlb.miss (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat) :
abbrev DecodeCache := Array (Option (Decoded setup))
abbrev Tlb (space : AddressSpace) := Array (Cached space)
decreasing_by omega
def holds (ram : @& Ram) (a : Nat) : List Byte → Bool
def locate (space : AddressSpace) (kind : AccessKind) (la size : Nat) (rest : Loc) : Option Loc :=
def located (x : Buffer) (space : AddressSpace) : Option Loc :=
def needsHost : Event interface → Bool
def parse (ram : @& Ram) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
def runFast (s : RunState κ) (i : Nat) (memo : DecodeCache setup) (seed : UInt64) (fuel : Nat) :
def runInstructions (cpu : CpuModel) (system : SystemRegs) (v : View space)
def serve (saved : Regs) (ram : Ram) (tlb : Tlb space) (seed : UInt64) : Prog Regs → View space
def Setup.parser : Parser Instr := decode (dialect (setup.host.cfg.cpu 0) (setup.system none))
def transfer (s : RunState κ) (i : Nat) (pins : Pins) :
deriving instance DecidableEq for Selector, SystemTable, SystemSegment, Tss, TableRegister, Cr0,
end X86.User.Runner
import X86Run.Run.Engine.Fetch
import X86Run.Run.Engine.Setup
import X86Run.Run.Engine.State
instance {α : Type} [DecidableEq α] : DecidableEq (Table (Bits 2) α) := fun t u =>
instructions are cached, and what is rare is left to the interpreter. -/
namespace X86.User.Runner
open Decode Linux
structure Cached (space : AddressSpace) where
structure Decoded where
structure Result (σ : Type) where
structure View (space : AddressSpace) where
termination_by size
them, unless the host must act first. -/
theorem parse_sound {ram a p left y} (h : parse ram a p left = some y) :
theorem Tlb.address_eq {α : Type} (t : Tlb space) (ram kind la) (k : _ → α) :
variable (takes : Choice → Bool)
variable {space : AddressSpace}
variable {κ : Type} (setup : Setup κ)
