



























        reachable := x.extend (.step .start (.step _ (Fast.firstStep_sound cfg _ found) follow)) }
        state := x.state.install t, devices
      (0, { x with time := x.time + 1, count := x.count + 1 }.drain i)
      Wired cfg (s, d) () (t, e)
      { x with
    (sound : ∀ s, Fast.State.Reaches cfg s (f s)) : Reached cfg Start :=
    (x, x.waits i before && idle)
    (x.core i).status matches .running _ (.ask (.platform (.readMsr 0x8B)) _)
    devices := x.devices.tick x.time, reachable := x.extend (.step .start (.tick _))
    devices.serial.input := x.devices.serial.input ++ typed
    guardThen (Bits.toNat v == answer) d
    have := x.2
    if (x.core i).apic.timer.countdown.hasDeadline then x.act (.timer i .apic) else x
    let (answer, d) := d.read now port
    let before := (x.core i).regs
    let x := (x.setClock i).act (.timer i .preemption)
    let x := x.deliver
    let x := x.turn i (x.soonest.toList.foldl min (x.time + 200))
    Lts.Reachable (Wired cfg) (s, d) (t, d) := by
    match c.apic.timer.countdown with
    match follow : x.devices.follow x.time l with
    memo := y.memo
    pulsed := x.time, yields := false }
    reachable := x.extend (.step .start (.type _)) }
    refine .step ih (.step 0 x.1 ?_)
    split <;> first | rfl | cases this
    state := y.state, reachable := x.extend (Wired.internal (Fast.advance_reaches ..))
    time := x.time + y.retired.toNat, count := x.count + y.retired.toNat }
    unfold Devices.follow
    x.act (.deviceInterrupt ⟨.extInt (.ofNat 8 vector), .one (cfg.cpu i).apicId⟩)
    | .counting _ _ left => [(x.pulsed / x.divisor i + left.toNat) * x.divisor i]
    | .deadline 0 | .counting _ _ 0 => []
    | .deadline time => [x.time + (time.toNat - c.regs.timerTime x.time)]
    | .running (.exception _) (.exit (.raise _)) =>
    | .running _ (.ask (.platform q) _) => { x with yields := true }.serve i q
    | .running _ (.ask (.writeApic _) _) => (0, { x with yields := true })
    | .running _ (.ret _) | .running _ (.exit (.stop _)) | .running _ (.exit .resume)
    | _ => (0, x)
    | none => x
    | some devices =>
    ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) t :=
  !x.yields && (List.range 16).all fun k => same (.ofBits (.ofNat 5 k))
  (if let .due time := c.apic.preemptionTimer then [time] else []) ++
  (List.finRange n).foldl (init := (x, true)) fun (x, idle) i =>
  (time pulsed count : Nat := 0)
  (x.devices.timer.due.toList ++ (List.finRange n).flatMap x.deadlines).min?
  (x.state.mem.queue.get (.processor i)).foldl (fun x _ => x.act (.propagate (.processor i) 0)) x
  /-- Empty if the interpreter takes every step. -/
  /-- One clock for all: an instruction takes one tick. APIC timers have counted up to `pulsed`. -/
  /-- The turn is over, since the processor has used its APIC or the platform. -/
  2 ^ ((code % 4 + code / 8 * 4 + 1) % 8)
  devices : Devices := {}
  else x
  if (x.core i).outcome != .running then x.drain i else
  if ({ x with pulsed := x.time }.deadlines i).any (· ≤ x.time) then
  if revision then x.take (Interp.progress calm · i microcode) else x
  if x.yields || last ≤ x.time then x.drain i else x.turn i last
  induction h with
  let (value, x) := match (x.core i).status with
  let a := (x.core i).apic
  let c := x.core i
  let calm := { cfg with profile d := if cfg.profile d matches .always then .always else .never }
  let code := (x.core i).apic.divider.toNat
  let pin := a.lvt.get .lint0
  let policy := { wild _ := 0, drain := 0, depth := 16, walks := 64, calm := true }
  let pulses := x.time / x.divisor i - x.pulsed / x.divisor i
  let revision := (cfg.cpu i).vendor == .intel &&
  let same (k) := before.gpr.get k == (x.core i).regs.gpr.get k
  let time := x.time
  let x := (List.finRange n).foldl fireTimers x
  let x := (List.finRange n).foldl interrupt x
  let x := if x.memo.isEmpty then x else x.burst i last
  let x := x.step i
  let x := x.steps (·.countDown i pulses) (Fast.countDown_reaches cfg · i pulses)
  let x := x.take (Interp.progress calm · i value)
  let x := { x with
  let y := Fast.advance policy i (2 * (last - x.time)) 0 x.state x.memo
  let ⟨start, started, path⟩ := x.reachable
  match found : Fast.firstStep cfg x.state.machine (plan x.state.machine) with
  match x.devices.acknowledge.filter fun _ => x.wired i with
  memo : Fast.Memo cfg
  pin.mode == .extInt && !pin.masked && a.extIntPending.isNone
  reachable : ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) (state.machine, devices)
  state : Fast.State n Fast.Block
  x.state.platform.inFlight.foldl (fun x m => x.act (.processor m.1 (.receive m.2) 0)) x
  x.steps (·.tickTo i time) (Fast.tickTo_reaches cfg · i time)
  yields : Bool := false
  { x with
  { x with
  { x with state := f x.state, reachable := x.extend (Wired.internal (sound _)) }
  | .clock => (0, { x with time := x.time + 100 }.setClock i)
  | .device .. | .deviceInterrupt _ => none
  | .deviceInterrupt ⟨.extInt v, _⟩ => (d.acknowledge.filter (v == .ofNat 8 ·.1)).map (·.2)
  | .portIn port => ((x.devices.read x.time port).1, x)
  | .processor _ (.platform (.portIn port) v) =>
  | .processor _ (.platform (.portOut port v) _) => d.write now port v
  | .random => (2 * (Fast.mix x.time.toUInt64).toNat + 1, x)
  | @step _ _ l _ x ih =>
  | _ => (0, x)
  | _ => d
  | none => x
  | none => x
  | some (l, t) =>
  | some (vector, _) =>
  | start => exact .start
  | step {s l t d e} (now) (step : x86 cfg s l t) (follow : d.follow now l = some e) :
  | tick {s d} (now) : Wired cfg (s, d) () (s, d.tick now)
  | type {s d} (typed) : Wired cfg (s, d) () (s, { d with serial.input := d.serial.input ++ typed })
  ⟨start, started, path.trans more⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The pure part of the runner: the ways to get from one reached state to another. -/
/-- Clock ticks in one count of the APIC timer. -/
/-- Each processor takes a turn. The result says whether all of them wait. -/
/-- Fire the timers that are due and deliver every message. -/
/-- LINT0 of processor `i` is open to the 8259, and no interrupt from it is pending. -/
/-- Many steps of the fast engine. An instruction takes two units of fuel or more. -/
/-- One step of the interpreter. It takes no optional choice, and its answers other than those of
/-- Run processor `i` up to time `last`. -/
/-- The answer from outside. Reading the clock takes 100 ticks, which shortens delay loops. -/
/-- The devices after a step of the machine, if they can take part in it. -/
/-- The machine with its devices. Their clock and what is typed take any value. -/
/-- The turn left the general registers as they were, as when the processor stops or spins. -/
/-- When the timers of the processor are due. -/
@[inline] def steps (f : Fast.State n Fast.Block → Fast.State n Fast.Block)
@[noinline] def waits (before : Regs) : Bool :=
`serve` are 0. -/
def act (a : Action n) : Reached cfg Start := x.take fun _ => [a]
def burst (last : Nat) : Reached cfg Start :=
def core : Processor := x.state.cores.get i
def deadlines : List Nat :=
def deliver : Reached cfg Start :=
def Devices.follow (d : Devices) (now : Nat) : Label n → Option Devices
def divisor : Nat :=
def drain : Reached cfg Start :=
def fireTimers : Reached cfg Start :=
def interrupt : Reached cfg Start :=
def round : Reached cfg Start × Bool :=
def serve : PlatformReq → Nat × Reached cfg Start
def setClock : Reached cfg Start :=
def soonest : Option Nat :=
def step : Reached cfg Start :=
def take (plan : X86Machine n → List (Action n)) : Reached cfg Start :=
def type (typed : List UInt8) : Reached cfg Start :=
def wired : Bool :=
end Reached
end X86.Boot
import X86Run.Boot.Devices
import X86Run.Fast.Block
import X86Run.Fast.Engine
inductive Wired (cfg : Config n) : Lts Unit (X86Machine n × Devices)
namespace Reached
namespace X86.Boot
partial def turn (x : Reached cfg Start) (i : Fin n) (last : Nat) : Reached cfg Start :=
structure Reached (cfg : Config n) (Start : X86Machine n → Prop) where
theorem extend {t} (more : Lts.Reachable (Wired cfg) (x.state.machine, x.devices) t) :
theorem Wired.internal {cfg : Config n} {s t d} (h : (Fast.system cfg).Reachable s t) :
variable {cfg : Config n} {Start : X86Machine n → Prop} (x : Reached cfg Start) (i : Fin n)
variable {n : Nat}
