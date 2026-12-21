-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Image
import X86Run.Boot.Turn
import X86Run.Run.Names

/-! Booting a kernel: options, the console and the loop. -/
namespace X86.Boot

def usage : String := "usage: x86-run --boot KERNEL [OPTIONS]
  KERNEL         a 64-bit Linux vmlinux or bzImage
  --initrd FILE  an initial RAM disk (a cpio archive)
  --append TEXT  text added to the kernel's command line
  --cores N      the number of processors (default: 1, at most 32)
  --memory N     the size of memory in MiB (default: 64, at most 3072)
  --steps N      stop after about N instructions
  --amd          AMD Zen 4 processors in place of Intel Sapphire Rapids
  --interpreter  use the model's interpreter, not the fast engine (over 10 times slower)"

structure Options where
  board : Board := ⟨.intel, 0, 64⟩
  initrd : Option String := none
  command : String := "console=ttyS0 noapic reboot=t panic=-1"
  fast : Bool := true
  steps : Option Nat := none

/-- Skips a read of AMD's chipset in device memory, which the model does not have. -/
def withoutChipset : String := "initcall_blacklist=print_s5_reset_status_mmio"

def Options.parse (o : Options) : List String → Option Options
  | "--initrd" :: file :: rest => parse { o with initrd := file } rest
  | "--append" :: text :: rest => parse { o with command := s!"{o.command} {text}" } rest
  | "--cores" :: k :: rest => do parse { o with board.others := (← upTo 32 k) - 1 } rest
  | "--memory" :: k :: rest => do parse { o with board.megabytes := ← upTo 3072 k } rest
  | "--steps" :: k :: rest => do parse { o with steps := some (← k.toNat?) } rest
  | "--amd" :: rest =>
    parse { o with board.vendor := .amd, command := s!"{o.command} {withoutChipset}" } rest
  | "--interpreter" :: rest => parse { o with fast := false } rest
  | [] => o
  | _ => none

variable {n : Nat} {cfg : Config n} {Start : X86Machine n → Prop}

/-- Waits for input until time `limit`, or for ever. Gives the input and the time reached, or
nothing to end the run. `quiet` is the time of the last input or output. -/
abbrev Console := (now quiet : Nat) → (limit : Option Nat) → IO (Option (List UInt8 × Nat))

/-- Waiting takes real time. Ctrl-] ends the run. -/
partial def terminal : Console := fun now quiet limit => do
  let typed := (← (← IO.getStdin).read 64).toList
  unless typed.isEmpty do return guardThen (!typed.contains 0x1D) (typed, now)
  let later := now + hertz / 1000
  if let some time := limit.filter (· < later) then return some ([], time)
  IO.sleep 1
  terminal later quiet limit

/-- Reads bytes, which need not be UTF-8, up to and including a newline, or to the end of the
input. Returns `[]` only at the end of the input. -/
partial def readLine (line : List UInt8 := []) : IO (List UInt8) := do
  let some byte := (← (← IO.getStdin).read 1).toList.head? | return line.reverse
  if byte == 10 then return (byte :: line).reverse else readLine (byte :: line)

/-- A line is typed once the machine waits and has been quiet for a second of its time. The end of
the input is typed as Ctrl-D. -/
def script : Console := fun now quiet limit => do
  let ready := max now (quiet + hertz)
  if let some time := limit.filter (· ≤ ready) then return some ([], time)
  let line ← readLine
  return some (if line.isEmpty then [4] else line, ready)

/-- A VMX guest that is shut down does not count while other processors run. -/
def Reached.faulted (x : Reached cfg Start) : Bool :=
  x.state.machine.outcome == .shutdown || (List.finRange n).any fun i =>
    (x.core i).outcome == .shutdown && !(x.core i).regs.virt.mode matches .vmxGuest _

/-- A processor is stuck or shut down, or all have stopped and no device can wake one. -/
def Reached.over (x : Reached cfg Start) : Bool :=
  match x.state.machine.outcome with
  | .running => x.faulted
  | .halted =>
