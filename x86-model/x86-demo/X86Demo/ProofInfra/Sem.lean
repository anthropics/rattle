-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! The weakest precondition of part of an instruction, in terms of its working registers. -/

@[expose] public section
namespace X86.User
open Sem
variable {α : Type}

/-- What is fixed during an instruction. -/
structure WpEnv where
  config : UserConfig
  space : AddressSpace
  footprint : Footprint
  onFault : Exception → InstrState → Prop
  env : Env

def WpEnv.Wp (s : WpEnv) (t : Prog α) (x : InstrState) (Q : α → InstrState → Prop) : Prop :=
  User.Wp s.config s.space s.footprint Q s.onFault t x

def WpEnv.Runs (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrState)
    (Q : α → Regs → InstrState → Prop) : Prop :=
  s.Wp (m s.env r) x fun a => Q a.1 a.2

/-- A mapped address may still fault. `onFault` accepts that, with `delayed` set. -/
def WpEnv.Restarts (s : WpEnv) (x : InstrState) : Prop :=
  ∀ la acc cause, (s.space.lookup acc.kind la.toNat).isSome →
    s.onFault (.pageFault la acc cause) { x with delayed := true }

/-- 64-bit code with null data segments, FS in the lower half, no single-step or alignment traps,
and protection key 0 unrestricted. -/
structure Plain (u : UserRegs) : Prop where
  code : u.cs.codeSize = .code64
  noStep : u.systemFlags.tf = false
