-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Engine.Fetch
import X86Run.Run.Engine.Setup
import X86Run.Run.Engine.State

/-! Many steps of one thread at once. Its stores go straight to memory, translations and decoded
instructions are cached, and what is rare is left to the interpreter. -/
namespace X86.User.Runner
open Decode Linux
variable {κ : Type} (setup : Setup κ)

def Setup.parser : Parser Instr := decode (dialect (setup.host.cfg.cpu 0) (setup.system none))

structure Decoded where
  bytes : List Byte
  instr : Instr
  length : Nat
  counted : length = bytes.length
  fed : setup.parser.run bytes = some instr

abbrev DecodeCache := Array (Option (Decoded setup))

structure Cached (space : AddressSpace) where
  page : Nat
  mapping : Option Mapping
  current : mapping = space.get page

abbrev Tlb (space : AddressSpace) := Array (Cached space)

variable {space : AddressSpace}

@[noinline] def Tlb.miss (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat) :
    Tlb space × Ram × Option PAddr :=
  let found := space.lookup kind la
  (t.setIfInBounds (la / 4096 % 256) ⟨la / 4096, _, rfl⟩, ram.hold (found.getD 0 / 4096), found)

/-- Look up an address, and go on with the result. -/
@[inline] def Tlb.address {α : Type} (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat)
    (k : Tlb space × Ram × Option PAddr → α) : α :=
  match t[la / 4096 % 256]? with
  | some ⟨page, some m, _⟩ =>
    if page = la / 4096 ∧ m.allows kind then k (t, ram, some (m.frame * 4096 + la % 4096))
    else k (t.miss ram kind la)
  | _ => k (t.miss ram kind la)

theorem Tlb.address_eq {α : Type} (t : Tlb space) (ram kind la) (k : _ → α) :
    ∃ u held, held.contents = ram.contents ∧
      t.address ram kind la k = k (u, held, space.lookup kind la) := by
  unfold Tlb.address
  split
  next current _ =>
    split
    next hit =>
      exact ⟨t, ram, rfl, by simp [AddressSpace.lookup, ← hit.1, ← current, Option.filter, hit.2]⟩
    next => exact ⟨_, _, ram.contents_hold _, rfl⟩
  next => exact ⟨_, _, ram.contents_hold _, rfl⟩

/-- The parts of the state that a running thread changes. -/
structure View (space : AddressSpace) where
  saved : Regs
  rest : Prog Regs
  ram : Ram
  tlb : Tlb space

variable (takes : Choice → Bool)

/-- Answer requests up to the end of the instruction or a rare request. -/
def serve (saved : Regs) (ram : Ram) (tlb : Tlb space) (seed : UInt64) : Prog Regs → View space
  | .ask (.any bound) k => serve saved ram tlb (nextSeed seed) (k (uniform bound seed))
  | .ask (.choice d) k => serve saved ram tlb seed (k (takes d))
  | .ask (.translate la acc) k =>
    tlb.address ram acc.kind la.toNat fun (tlb, ram, found) =>
      match found with
      | some a => serve saved ram tlb seed (k (.ok a))
      | none => ⟨saved, .ask (.translate la acc) k, ram, tlb⟩
  | .ask (.fetch loc) k => serve saved ram tlb seed (k (some (loc.map (ram.byte · |>.toBitVec))))
  | .ask (.load loc) k => serve saved ram tlb seed (k (ram.read loc))
  | .ask (.store _ bytes) k => serve saved (ram.write bytes) tlb seed (k ())
  | .ask (.rmw .lock loc f) k =>
    let old := ram.read loc
    serve saved (ram.write (loc.place (f old))) tlb seed (k old)
  | .ask (.fence _) k => serve saved ram tlb seed (k ())
  | .ask (.persist f) k => serve (f saved) ram tlb seed (k ())
  | rest => ⟨saved, rest, ram, tlb⟩

def parse (ram : @& Ram) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
  | .ret x, _ => some ([], x)
  | .next k, left + 1 =>
    let b := (ram.byte a).toBitVec
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
  | _, _ => none

theorem parse_sound {ram a p left y} (h : parse ram a p left = some y) :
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

@[noinline] def DecodeCache.add (memo : DecodeCache setup) (ram : @& Ram) (a : Nat) :
    DecodeCache setup :=
  match h : parse ram a setup.parser maxLength with
  | some y => memo.setIfInBounds (a % 2 ^ 20) (some ⟨y.1, y.2, y.1.length, rfl, parse_sound h⟩)
  | none => memo

def holds (ram : @& Ram) (a : Nat) : List Byte → Bool
  | [] => true
  | b :: rest => (ram.byte a).toBitVec == b && holds ram (a + 1) rest

instance {α : Type} [DecidableEq α] : DecidableEq (Table (Bits 2) α) := fun t u =>
  decidable_of_iff (∀ k : Fin 4, t.get (.ofFin k) = u.get (.ofFin k))
    ⟨fun same => Table.ext _ _ fun k => same k.toFin, fun same _ => same ▸ rfl⟩

deriving instance DecidableEq for Selector, SystemTable, SystemSegment, Tss, TableRegister, Cr0,
  Cr3, Cr4, Xcr0, Efer, Dr6, Dr7, DebugCtl, Debug, Star, Sysenter, CetControl, Cet, FredConfig,
  Fred, Uintr, Vmcs, VmxRoot, VmxExit, PauseLoop, DeepWait, Timeout, VmxGuest, SvmGuest, VirtMode,
