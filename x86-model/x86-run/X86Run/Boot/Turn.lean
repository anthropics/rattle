-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Devices
import X86Run.Fast.Block
import X86Run.Fast.Engine

/-! The pure part of the runner: the ways to get from one reached state to another. -/
namespace X86.Boot
variable {n : Nat}

/-- The devices after a step of the machine, if they can take part in it. -/
def Devices.follow (d : Devices) (now : Nat) : Label n → Option Devices
  | .processor _ (.platform (.portIn port) v) =>
    let (answer, d) := d.read now port
    guardThen (Bits.toNat v == answer) d
  | .processor _ (.platform (.portOut port v) _) => d.write now port v
  | .deviceInterrupt ⟨.extInt v, _⟩ => (d.acknowledge.filter (v == .ofNat 8 ·.1)).map (·.2)
  | .device .. | .deviceInterrupt _ => none
  | _ => d

/-- The machine with its devices. Their clock and what is typed take any value. -/
inductive Wired (cfg : Config n) : Lts Unit (X86Machine n × Devices)
  | step {s l t d e} (now) (step : x86 cfg s l t) (follow : d.follow now l = some e) :
      Wired cfg (s, d) () (t, e)
  | tick {s d} (now) : Wired cfg (s, d) () (s, d.tick now)
  | type {s d} (typed) : Wired cfg (s, d) () (s, { d with serial.input := d.serial.input ++ typed })

theorem Wired.internal {cfg : Config n} {s t d} (h : (Fast.system cfg).Reachable s t) :
    Lts.Reachable (Wired cfg) (s, d) (t, d) := by
  induction h with
  | start => exact .start
  | @step _ _ l _ x ih =>
    refine .step ih (.step 0 x.1 ?_)
    have := x.2
    unfold Devices.follow
    split <;> first | rfl | cases this

structure Reached (cfg : Config n) (Start : X86Machine n → Prop) where
  state : Fast.State n Fast.Block
  devices : Devices := {}
  reachable : ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) (state.machine, devices)
  /-- Empty if the interpreter takes every step. -/
  memo : Fast.Memo cfg
  /-- One clock for all: an instruction takes one tick. APIC timers have counted up to `pulsed`. -/
  (time pulsed count : Nat := 0)
  /-- The turn is over, since the processor has used its APIC or the platform. -/
  yields : Bool := false

namespace Reached
variable {cfg : Config n} {Start : X86Machine n → Prop} (x : Reached cfg Start) (i : Fin n)

def core : Processor := x.state.cores.get i

theorem extend {t} (more : Lts.Reachable (Wired cfg) (x.state.machine, x.devices) t) :
    ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) t :=
  let ⟨start, started, path⟩ := x.reachable
  ⟨start, started, path.trans more⟩

@[inline] def steps (f : Fast.State n Fast.Block → Fast.State n Fast.Block)
    (sound : ∀ s, Fast.State.Reaches cfg s (f s)) : Reached cfg Start :=
  { x with state := f x.state, reachable := x.extend (Wired.internal (sound _)) }

def take (plan : X86Machine n → List (Action n)) : Reached cfg Start :=
  match found : Fast.firstStep cfg x.state.machine (plan x.state.machine) with
  | none => x
  | some (l, t) =>
    match follow : x.devices.follow x.time l with
    | none => x
    | some devices =>
      { x with
        state := x.state.install t, devices
        reachable := x.extend (.step .start (.step _ (Fast.firstStep_sound cfg _ found) follow)) }

def type (typed : List UInt8) : Reached cfg Start :=
  { x with
    devices.serial.input := x.devices.serial.input ++ typed
    reachable := x.extend (.step .start (.type _)) }

def act (a : Action n) : Reached cfg Start := x.take fun _ => [a]

def setClock : Reached cfg Start :=
  let time := x.time
  x.steps (·.tickTo i time) (Fast.tickTo_reaches cfg · i time)

def drain : Reached cfg Start :=
  (x.state.mem.queue.get (.processor i)).foldl (fun x _ => x.act (.propagate (.processor i) 0)) x

/-- The answer from outside. Reading the clock takes 100 ticks, which shortens delay loops. -/
def serve : PlatformReq → Nat × Reached cfg Start
  | .portIn port => ((x.devices.read x.time port).1, x)
  | .random => (2 * (Fast.mix x.time.toUInt64).toNat + 1, x)
  | .clock => (0, { x with time := x.time + 100 }.setClock i)
  | _ => (0, x)

