-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Kernel
import X86Run.Run.Engine.Setup

/-! Answers to the choices of the kernel. -/
namespace X86.User.Runner
open Linux

/-- The same kernel, quicker when the process of the thread is current already. -/
def quickKernel (A : Allocator) (scope : Scope) : Kernel interface State :=
  { kernel A scope with
    viewOf i x := if x.alone || x.threads.contains i then x else switchTo i x }

theorem quickKernel_eq (A scope) : quickKernel A scope = kernel A scope := by
  have (i) (x : State) (quick : (x.alone || x.threads.contains i) = true) : switchTo i x = x := by
    cases own : x.threads.contains i <;>
      simp_all [switchTo, onProcessOf, onProcess, State.focus, State.spaces, State.alone]
  simp only [quickKernel, kernel]
  congr
  funext i x
  split
  next quick => exact (this i x quick).symm
  next => rfl

/-- The thread that Linux wakes for a signal: the one it names, if that one can take it. -/
def recipient (x : State) (g : SigInfo) : Option KernelTask :=
  let able :=
    x.tasks.filter fun t => isFor t.tid g && sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo
  (able.find? (·.tid == g.target)).or able.getLast?

def ownSignals (i : Nat) (x : State) : State :=
  if x.pending.isEmpty then x
  else { x with pending := x.pending.filter fun g => (recipient x g).any (·.thread == i) }

/-- The state as the first process sees it, until it ends. -/
def rootOf (x : State) : Option State := x.focus x.spaces (·.isRoot)

/-- The first of the last `count` free pages in a row below `stop`, within `left` tries. -/
def highestFit (pages : Linux.PageMap) (count stop : Nat) : (left : Nat) → Option Nat
  | 0 => none
  | left + 1 =>
    match lastFit (fun k => (pages.get (stop - k)).isSome) count with
    | 0 => stop - count
    | skip => highestFit pages count (stop - skip) left

/-- If searches go down, the highest room with 64 pages to spare replaces `place`, unless that is
the hint, is fixed or must be low. -/
def searchDown (x : State) (limit : Option Nat) (hint : PageRange) (place : Nat) : Option Nat :=
  if x.stack.mmapBase == 0 || place == hint.first || limit.all (· < x.stack.legacyBase) then place
  else (highestFit x.pages (hint.count + 64) x.stack.mmapBase (2 ^ 24)).map (· + 64)

/-- A signal is about to kill the process. -/
def fatalSignalPending (x : State) : Bool :=
  x.pending.any fun g =>
    x.disposition g.signo == .kill && (recipient x g).any (!sigismember ·.blocked g.signo)

/-- The first of `count` free pages in a row from `page` on, within `left` tries. -/
def firstFit (pages : Linux.PageMap) (count page : Nat) : (left : Nat) → Option Nat
  | 0 => none
  | left + 1 =>
    match lastFit (fun k => (pages.get (page + k - 1)).isSome) count with
