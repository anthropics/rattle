








  /-- A virtual interrupt was posted: AMD's doorbell, or Intel's notification vector. -/
  /-- A virtual NMI, or the exit for its window. It wakes a processor as an NMI does. -/
  /-- Anything else that guest mode owes before the next instruction, such as a virtual interrupt,
  /-- Hand it to guest mode, which may exit. -/
  /-- Intel's preemption timer has run out. -/
  /-- Leave it pending. -/
  /-- Treat it as a processor without virtual machines does. -/
  [.init, .sipi, .nmi, .interrupt, .user, .virtualNmi, .owed, .preemption, .doorbell]
  an exit or a trap. It wakes a processor as an interrupt does. -/
  deriving DecidableEq
  deriving DecidableEq
  | block
  | deliver
  | divert
  | doorbell
  | init | sipi | nmi | interrupt | user
  | owed
  | preemption
  | virtualNmi
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Events that arrive between instructions, and where they can go. -/
@[expose] public section
def Arrival.all : List Arrival :=
def Route.divertIf (b : Bool) : Route := if b then .divert else .deliver
def Route.unless (x : Route) (b : Bool) : Route := if b then .block else x
end X86
inductive Arrival
inductive Route
module
namespace X86
public import X86.State.Apic
public import X86.State.Regs
