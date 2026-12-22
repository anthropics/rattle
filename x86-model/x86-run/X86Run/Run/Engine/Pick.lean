
















      (.refuse ENOMEM) .allow
      simp_all [switchTo, onProcessOf, onProcess, State.focus, State.spaces, State.alone]
    && hint.disjoint (.span (x.stack.low - x.boot.guard) x.stack.low)
    ((placeMapping x unused limit ⟨hint, count⟩).bind (searchDown x limit ⟨hint, count⟩)).elim
    (firstFit x.pages hint.count gibPages gibPages).filter (· + hint.count ≤ 2 * gibPages)
    cases own : x.threads.contains i <;>
    match lastFit (fun k => (pages.get (page + k - 1)).isSome) count with
    match lastFit (fun k => (pages.get (stop - k)).isSome) count with
    Option c.Ans := do
    Option Nat :=
    viewOf i x := if x.alone || x.threads.contains i then x else switchTo i x }
    x.disposition g.signo == .kill && (recipient x g).any (!sigismember ·.blocked g.signo)
    x.tasks.filter fun t => isFor t.tid g && sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo
    | 0 => page
    | 0 => stop - count
    | skip => firstFit pages count (page + skip) left
    | skip => highestFit pages count (stop - skip) left
  (able.find? (·.tid == g.target)).or able.getLast?
  congr
  else (firstFit x.pages (hint.count + 64) (lowest x) (2 ^ 24)).map (· + 1 + unused % 16)
  else (highestFit x.pages (hint.count + 64) x.stack.mmapBase (2 ^ 24)).map (· + 64)
  else if free x hint && limit.all (hint.first + hint.count ≤ ·) then hint.first
  else if limit.any (· < lowest x) then
  else if maxMappingPages < hint.count then none
  else { x with pending := x.pending.filter fun g => (recipient x g).any (·.thread == i) }
  funext i x
  have (i) (x : State) (quick : (x.alone || x.threads.contains i) = true) : switchTo i x = x := by
  if closed.isEmpty then none
  if entered.inUserMode then none
  if limit.isNone then unused
  if x.pending.isEmpty then x
  if x.stack.mmapBase == 0 || place == hint.first || limit.all (· < x.stack.legacyBase) then place
  let .running r _ (.ret entered) := last | none
  let able :=
  let closed := x.files.filter fun v => !p.disjoint v.pages && sealed.contains v.number
  let p := PageRange.of (r.gpr.get .rdi) (r.gpr.get .rsi)
  let pages := List.range' p.first p.count
  let stop ← pages.findIdx? fun page => x.surelyUnmapped page || closed.any (x.stillMaps · page)
  let unused := lowest x + x.nextFrame % 2 ^ 35 + time % 2 ^ 31
  match (dependent := true) c with
  match c with
  next => rfl
  next quick => exact (this i x quick).symm
  simp only [quickKernel, kernel]
  split
  unless callNumber r.user == Sysno.mprotect.number && has (r.gpr.get .rdx) PROT_WRITE do none
  x.boot.lowestPage ≤ hint.first && x.allPages hint Option.isNone
  x.pending.any fun g =>
  { kernel A scope with
  | .anyErrno => EAGAIN
  | .bits width => Bits.ofNat width (if 64 ≤ width then unused else 0)
  | .bytes size => .replicate size 0
  | .chance (.immediate g) => fatalSignalPending (postSignal g false x)
  | .chance other => other == .orphaned
  | .cpu last | .index last => randomNat (seed + 6) 1 % (last + 1)
  | .errno usual _ => usual
  | .faultCode la => .ofBool 64 ((x.space.lookup .read la.toNat).isSome || taskSize ≤ la.toNat)
  | .growth lowest => [lowest]
  | .retries => unused
  | .uid => user.zext 32
  | .upTo _ => 0
  | .upTo most => guardThen (most + 1 == p.count) stop
  | .verdict .. => return .refuse (if x.surelyUnmapped (p.first + stop) then ENOMEM else EACCES)
  | .verdict hint count limit =>
  | 0 => none
  | 0 => none
  | _ => none
  | left + 1 =>
  | left + 1 =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Answers to the choices of the kernel. -/
/-- `mprotect` stops with EACCES where it would make a `sealed` mapping writable, or with ENOMEM
/-- A signal is about to kill the process. -/
/-- At a free hint, in the second GiB under a low `limit`, or else up to 16 pages into the first
/-- If searches go down, the highest room with 64 pages to spare replaces `place`, unless that is
/-- The first of `count` free pages in a row from `page` on, within `left` tries. -/
/-- The first of the last `count` free pages in a row below `stop`, within `left` tries. -/
/-- The first page that is used for mappings. -/
/-- The largest mapping, 16 GiB. More would be slow. -/
/-- The same kernel, quicker when the process of the thread is current already. -/
/-- The state as the first process sees it, until it ends. -/
/-- The thread that Linux wakes for a signal: the one it names, if that one can take it. -/
at a hole before that. -/
def fatalSignalPending (x : State) : Bool :=
def firstFit (pages : Linux.PageMap) (count page : Nat) : (left : Nat) → Option Nat
def free (x : State) (hint : PageRange) : Bool :=
def highestFit (pages : Linux.PageMap) (count stop : Nat) : (left : Nat) → Option Nat
def lowest (x : State) : Nat := x.stack.legacyBase
def maxMappingPages : Nat := 2 ^ 22
def overrule (sealed : List Nat) (x : State) (last : Thread interface κ) (c : KernelChoice) :
def ownSignals (i : Nat) (x : State) : State :=
def pick (user : U64) (x : State) (time : Nat) (seed : UInt64) (c : KernelChoice) : c.Ans :=
def placeMapping (x : State) (unused : Nat) (limit : Option Nat) (hint : PageRange) :
def quickKernel (A : Allocator) (scope : Scope) : Kernel interface State :=
def recipient (x : State) (g : SigInfo) : Option KernelTask :=
def rootOf (x : State) : Option State := x.focus x.spaces (·.isRoot)
def searchDown (x : State) (limit : Option Nat) (hint : PageRange) (place : Nat) : Option Nat :=
end X86.User.Runner
import X86Run.Run.Engine.Setup
import X86User.Linux.Kernel
namespace X86.User.Runner
open Linux
room with 64 to spare, for up to `maxMappingPages`. With no `limit` the place is fixed. -/
the hint, is fixed or must be low. -/
theorem quickKernel_eq (A scope) : quickKernel A scope = kernel A scope := by
