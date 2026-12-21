-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Fetch
import X86Run.Fast.State

/-! The parts of a machine that one processor uses, laid out flat, and the steps they take. -/
namespace X86.Fast
variable {n : Nat}

structure Decoded (cfg : Config n) where
  core : Fin n
  mode : Mode
  apx : Bool
  bytes : List Byte
  instr : Instr
  length : Nat
  counted : length = bytes.length
  fed : decodeBytes ⟨cfg.cpu core, mode, apx, false⟩ bytes = some instr

abbrev Memo (cfg : Config n) := Array (Option (Decoded cfg))

structure View (cfg : Config n) (σ : Type) where
  regs : Regs
  status : Status
  tlb : Tlb
  apic : Apic
  guest : GuestTlb
  ram : σ
  queue : List Slot
  copies : List Prefetched
  memo : Memo cfg
  retired : UInt64
  /-- A choice was just offered, so the next choice may size a batch. -/
  small : Bool
  /-- The next step needs the interpreter. -/
  blocked : Bool

variable {cfg : Config n} {σ : Type} [Ram σ] (s : X86Machine n) (i : Fin n)

def View.core (v : View cfg σ) : Processor := ⟨⟨v.tlb, v.guest⟩, v.regs, v.status, v.apic, none⟩

@[inline] def View.memory (v : View cfg σ) : Memory (Fin n) :=
  ⟨Ram.contents v.ram, s.mem.buffer.set (.processor i) (entries v.queue),
    s.mem.prefetched.set (.processor i) v.copies⟩

/-- The machine `s` with processor `i` and memory taken from the view. -/
@[inline] def View.machine (v : View cfg σ) : X86Machine n :=
  ⟨s.processors.set i v.core, v.memory s i, s.platform⟩

def Next (v w : View cfg σ) : Prop := (system cfg).Reachable (v.machine s i) (w.machine s i)

variable {s i} {u v w : View cfg σ}

theorem View.queue_eq : (v.memory s i).buffer.get (.processor i) = entries v.queue :=
  get_set_self ..

theorem Next.refl : Next s i v v := .start

theorem Next.trans (h : Next s i u v) (k : Next s i v w) : Next s i u w := Lts.Reachable.trans h k

