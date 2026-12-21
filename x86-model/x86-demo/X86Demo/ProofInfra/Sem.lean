

















    (Q : IntRegs → Contents → Prop) : Prop :=
    (Q : α → Regs → InstrState → Prop) : Prop :=
    s.onFault (.pageFault la acc cause) { x with delayed := true }
    y.saved = x.saved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem
  base : u.fs.base.toNat < 2 ^ 47 - pageBytes
  code : u.cs.codeSize = .code64
  config : UserConfig
  data : nullDataSegments u
  env : Env
  flags : Flags
  footprint : Footprint
  gpr : Table Gpr U64
  hidden : NothingPending r.hidden
  keys : u.pkru.slice 0 2 = 0#2
  noAlignment : u.systemFlags.ac = false
  noStep : u.systemFlags.tf = false
  onFault : Exception → InstrState → Prop
  rip : U64
  s.Wp (m s.env r) x fun a => Q a.1 a.2
  space : AddressSpace
  system : UserMode h r.system
  user : Plain r.user
  User.Wp s.config s.space s.footprint Q s.onFault t x
  { r with gpr := a.gpr, rip := a.rip, flags := a.flags }
  { u with rip := u.rip + Bits.ofNat 64 length, systemFlags.rf := false }
  ∀ apx, decodeBytes ⟨cpu, .long64, apx, false⟩ bytes = some i
  ∀ la acc cause, (s.space.lookup acc.kind la.toNat).isSome →
  ∀ r, Ordinary s.config r → intRegs r.user = a → s.Runs i.dispatch r x fun _ r' y =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Integer instructions -/
/-! The weakest precondition of part of an instruction, in terms of its working registers. -/
/-- 64-bit code with null data segments, FS in the lower half, no single-step or alignment traps,
/-- A mapped address may still fault. `onFault` accepts that, with `delayed` set. -/
/-- The instruction changes only these registers and memory. `a.rip` is the address after it. -/
/-- The registers once an instruction of this length is fetched. -/
/-- What is fixed during an instruction. -/
@[expose] public section
and protection key 0 unrestricted. -/
def Decodes (cpu : CpuModel) (bytes : List Byte) (i : Instr) : Prop :=
def fetched (u : UserRegs) (length : Nat) : UserRegs :=
def intRegs (u : UserRegs) : IntRegs := ⟨u.gpr, u.rip, u.flags⟩
def IntRegs.set (a : IntRegs) (g : Gpr) (v : U64) : IntRegs := { a with gpr := a.gpr.set g v }
def withIntRegs (r : Regs) (a : IntRegs) : Regs :=
def WpEnv.Computes (s : WpEnv) (i : Instr) (a : IntRegs) (x : InstrState)
def WpEnv.Restarts (s : WpEnv) (x : InstrState) : Prop :=
def WpEnv.Runs (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrState)
def WpEnv.Wp (s : WpEnv) (t : Prog α) (x : InstrState) (Q : α → InstrState → Prop) : Prop :=
end X86.User
module
namespace X86.User
open Sem
public import X86Demo.ProofInfra.Wp
structure IntRegs where
structure Ordinary (h : UserConfig) (r : Regs) : Prop where
structure Plain (u : UserRegs) : Prop where
structure WpEnv where
variable {α : Type}
