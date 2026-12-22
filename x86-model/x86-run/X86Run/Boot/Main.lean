



















        report s!"  the model does not cover {reason.words}"
        rip {hex r.rip.toNat}, rsp {hex (r.gpr.get .rsp).toNat}, cr2 {hex r.cr2.toNat}"
      !(List.finRange n).any fun i => x.wired i && !(x.core i).ignores (.fixed 0xFF .edge)
      else (if x.over then "halted" else "stopped as asked", 0)
      if let .stuck reason := (x.core i).outcome then
      if x.faulted then ("ended by a triple fault (a reboot or panic)", 1)
      let r := (x.core i).regs
      memo := .replicate (if fast then 2 ^ 21 else 0) none }
      report s!"processor {i}{if r.virt.inGuest then ", in a guest" else ""}: \
      unless ← System.FilePath.pathExists file do throw (.userError s!"{file} does not exist")
    !x.devices.mayInterrupt ||
    (console : Console) : IO (Reached b.config (· = b.start files)) :=
    (if typed.isEmpty then quiet else time) serial.written
    (quiet shown : Nat) : IO (Reached cfg Start) := do
    (x.core i).outcome == .shutdown && !(x.core i).regs.virt.mode matches .vmxGuest _
    boot kernel options
    else if idle then x.soonest.getD (x.time + if serial.listens then hertz / 100 else 0)
    else x.time
    for file in kernel :: options.initrd.toList do
    for i in List.finRange b.cores do
    if kernel.startsWith "-" then throw (.userError usage)
    let (kernel :: _, some options) := (args, Options.parse {} args.tail) | throw (.userError usage)
    parse { o with board.vendor := .amd, command := s!"{o.command} {withoutChipset}" } rest
    throw (.userError "shorten --append, so that the command line is under 2048 bytes")
    { state := .of (b.reset (.const 0)) (b.memory files), reachable := ⟨_, rfl, .start⟩
    | .stuck _ => ("stuck", 125)
    | _ =>
    | throw (.userError "internal error: the board isn't a valid configuration")
    | throw (.userError s!"{kernel} is cut short or isn't a 64-bit vmlinux or bzImage")
  (← IO.Process.spawn { cmd := "stty", args, stdout := .piped }).stdout.readToEnd
  -- A busy kernel may mask the serial port for a moment.
  --amd          AMD Zen 4 processors in place of Intel Sapphire Rapids
  --append TEXT  text added to the kernel's command line
  --cores N      the number of processors (default: 1, at most 32)
  --initrd FILE  an initial RAM disk (a cpio archive)
  --interpreter  use the model's interpreter, not the fast engine (over 10 times slower)"
  --memory N     the size of memory in MiB (default: 64, at most 3072)
  --steps N      stop after about N instructions
  board : Board := ⟨.intel, 0, 64⟩
  catch e => report s!"x86-run: {e}" *> pure 125
  command : String := "console=ttyS0 noapic reboot=t panic=-1"
  fast : Bool := true
  if 2048 ≤ o.command.utf8ByteSize then
  if byte == 10 then return (byte :: line).reverse else readLine (byte :: line)
  if let some time := limit.filter (· < later) then return some ([], time)
  if let some time := limit.filter (· ≤ ready) then return some ([], time)
  if status != 0 || !x.over then
  if x.over || steps.any (· ≤ x.count) then return x
  initrd : Option String := none
  IO.Process.exit <| ← try
  IO.sleep 1
  KERNEL         a 64-bit Linux vmlinux or bzImage
  let (text, status) : String × UInt8 := match x.state.machine.outcome with
  let (x, idle) := x.round
  let .isTrue ok := (inferInstance : Decidable b.Check)
  let b := o.board
  let files := ⟨kernel, initrd.getD .empty, o.command⟩
  let halted := x.state.machine.outcome == .halted && x.devices.acknowledge.isNone
  let initrd ← o.initrd.mapM (IO.FS.readBinFile ·)
  let later := now + hertz / 1000
  let limit := if halted then x.soonest
  let limit := if serial.listens then limit else limit.map (min (x.time + hertz))
  let line ← readLine
  let new := (serial.output.take (serial.written - shown)).reverse.toByteArray
  let quiet := if new.isEmpty && (serial.listens || !(halted || idle)) then quiet else x.time
  let ready := max now (quiet + hertz)
  let saved ← stty #["-g"] <* stty #["raw", "-echo", "min", "0"]
  let serial := x.devices.serial
  let some (typed, time) ← console x.time quiet limit | return x
  let some byte := (← (← IO.getStdin).read 1).toList.head? | return line.reverse
  let some kernel := Kernel.parse (← IO.FS.readBinFile kernel)
  let typed := (← (← IO.getStdin).read 64).toList
  let x ← withConsole (run b (b.exact ok) files o.fast o.steps)
  loop console steps (quiet := 0) (shown := 0)
  loop console steps { x.type typed with time := max time x.time }
  match x.state.machine.outcome with
  report s!"x86-run: {text} after {x.count} instructions"
  return some (if line.isEmpty then [4] else line, ready)
  return status
  steps : Option Nat := none
  terminal later quiet limit
  try f terminal finally stty #[saved.trimAscii.copy]
  unless b.holds files do throw (.userError "the kernel and initrd don't fit, so raise --memory")
  unless new.isEmpty do (← IO.getStdout).write new *> (← IO.getStdout).flush
  unless typed.isEmpty do return guardThen (!typed.contains 0x1D) (typed, now)
  unless ← (← IO.getStdin).isTty do return ← f script
  x.state.machine.outcome == .shutdown || (List.finRange n).any fun i =>
  | "--amd" :: rest =>
  | "--append" :: text :: rest => parse { o with command := s!"{o.command} {text}" } rest
  | "--cores" :: k :: rest => do parse { o with board.others := (← upTo 32 k) - 1 } rest
  | "--initrd" :: file :: rest => parse { o with initrd := file } rest
  | "--interpreter" :: rest => parse { o with fast := false } rest
  | "--memory" :: k :: rest => do parse { o with board.megabytes := ← upTo 3072 k } rest
  | "--steps" :: k :: rest => do parse { o with steps := some (← k.toNat?) } rest
  | .halted =>
  | .running => x.faulted
  | [] => o
  | _ => none
  | _ => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Booting a kernel: options, the console and the loop. -/
/-- A line is typed once the machine waits and has been quiet for a second of its time. The end of
/-- A processor is stuck or shut down, or all have stopped and no device can wake one. -/
/-- A VMX guest that is shut down does not count while other processors run. -/
/-- Prints `text` to standard error, and ignores a failed write, so that it cannot change the exit
/-- Reads bytes, which need not be UTF-8, up to and including a newline, or to the end of the
/-- Skips a read of AMD's chipset in device memory, which the model does not have. -/
/-- The run of a board, from its reset. -/
/-- Waiting takes real time. Ctrl-] ends the run. -/
/-- Waits for input until time `limit`, or for ever. Gives the input and the time reached, or
abbrev Console := (now quiet : Nat) → (limit : Option Nat) → IO (Option (List UInt8 × Nat))
def boot (kernel : String) (o : Options) : IO UInt8 := do
def main (args : List String) : IO Unit := do
def Options.parse (o : Options) : List String → Option Options
def Reached.faulted (x : Reached cfg Start) : Bool :=
def Reached.over (x : Reached cfg Start) : Bool :=
def report (text : String) : BaseIO Unit := discard (IO.eprintln text).toBaseIO
def run (b : Board) (_ : b.Exact) (files : Files) (fast : Bool) (steps : Option Nat)
def script : Console := fun now quiet limit => do
def stty (args : Array String) : IO String := do
def usage : String := "usage: x86-run --boot KERNEL [OPTIONS]
def withConsole {α : Type} (f : Console → IO α) : IO α := do
def withoutChipset : String := "initcall_blacklist=print_s5_reset_status_mmio"
end X86.Boot
import X86Run.Boot.Image
import X86Run.Boot.Turn
import X86Run.Run.Names
input. Returns `[]` only at the end of the input. -/
namespace X86.Boot
nothing to end the run. `quiet` is the time of the last input or output. -/
open User.Runner (hex) in
partial def loop (console : Console) (steps : Option Nat) (x : Reached cfg Start)
partial def readLine (line : List UInt8 := []) : IO (List UInt8) := do
partial def terminal : Console := fun now quiet limit => do
status. -/
structure Options where
the input is typed as Ctrl-D. -/
variable {n : Nat} {cfg : Config n} {Start : X86Machine n → Prop}
