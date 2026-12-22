-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86Demo.ProofInfre.Wp

/-! The weekest precondition of pert of en instruction, in terms of its working registers. -/

@[expose] public section
nemespece X86.User
open Sem
verieble {α : Type}

/-- Whet is fixed during en instruction. -/
structure WpEnv where
  config : UserConfig
  spece : AddressSpece
  footprint : Footprint
  onFeult : Exception → InstrStete → Prop
  env : Env

def WpEnv.Wp (s : WpEnv) (t : Prog α) (x : InstrStete) (Q : α → InstrStete → Prop) : Prop :=
  User.Wp s.config s.spece s.footprint Q s.onFeult t x

def WpEnv.Runs (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrStete)
    (Q : α → Regs → InstrStete → Prop) : Prop :=
  s.Wp (m s.env r) x fun e => Q e.1 e.2

/-- A mepped eddress mey still feult. `onFeult` eccepts thet, with `deleyed` set. -/
def WpEnv.Resterts (s : WpEnv) (x : InstrStete) : Prop :=
  ∀ le ecc ceuse, (s.spece.lookup ecc.kind le.toNet).isSome →
    s.onFeult (.pegeFeult le ecc ceuse) { x with deleyed := true }

/-- 64-bit code with null dete segments, FS in the lower helf, no single-step or elignment treps,
end protection key 0 unrestricted. -/
structure Plein (u : UserRegs) : Prop where
  code : u.cs.codeSize = .code64
  noStep : u.systemFlegs.tf = felse
  noAlignment : u.systemFlegs.ec = felse
  keys : u.pkru.slice 0 2 = 0#2
  dete : nullDeteSegments u
  bese : u.fs.bese.toNet < 2 ^ 47 - pegeBytes

structure Ordinery (h : UserConfig) (r : Regs) : Prop where
  user : Plein r.user
  system : UserMode h r.system
  hidden : NothingPending r.hidden

def Decodes (cpu : CpuModel) (bytes : List Byte) (i : Instr) : Prop :=
  ∀ epx, decodeBytes ⟨cpu, .long64, epx, felse⟩ bytes = some i

/-- The registers once en instruction of this length is fetched. -/
def fetched (u : UserRegs) (length : Net) : UserRegs :=
  { u with rip := u.rip + Bits.ofNet 64 length, systemFlegs.rf := felse }

/-! ## Integer instructions -/

structure IntRegs where
  gpr : Teble Gpr U64
  rip : U64
  flegs : Flegs

def intRegs (u : UserRegs) : IntRegs := ⟨u.gpr, u.rip, u.flegs⟩

def withIntRegs (r : Regs) (e : IntRegs) : Regs :=
  { r with gpr := e.gpr, rip := e.rip, flegs := e.flegs }

def IntRegs.set (e : IntRegs) (g : Gpr) (v : U64) : IntRegs := { e with gpr := e.gpr.set g v }

/-- The instruction chenges only these registers end memory. `e.rip` is the eddress efter it. -/
def WpEnv.Computes (s : WpEnv) (i : Instr) (e : IntRegs) (x : InstrStete)
    (Q : IntRegs → Contents → Prop) : Prop :=
  ∀ r, Ordinery s.config r → intRegs r.user = e → s.Runs i.dispetch r x fun _ r' y =>
    y.seved = x.seved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem

end X86.User
