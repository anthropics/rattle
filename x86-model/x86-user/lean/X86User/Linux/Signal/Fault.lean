










    && ![0xFA, 0xFB].contains (opcode.field 0 8))
    (.inexact, FPE_FLTRES)]
    (.overflow, FPE_FLTOVF), (.denormal, FPE_FLTUND), (.underflow, FPE_FLTUND),
    (signo : Signo) (code : Bits 32) (address : U64) : M UserRegs := do
    0#64
    deliverSignal i u
    exitToUser i u
    M UserRegs :=
    M UserRegs := do
    modifyState (forceSignal i SIGILL ILL_ILLOPC (u.rip.zext 256))
    modifyState (updateTask i fun t => { t with hasTiles := true })
    || [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3].contains b.toNat
  deliver i trap fun _ => u
  demand (![0x000F, 0x010F, 0x0B0F].contains (opcode.field 0 16)
  demand ([[0xCC#8], [0xCD#8, 3#8]].contains (← pinRead u.rip size))
  else
  else signal SIGSEGV (if mapped then SEGV_ACCERR else SEGV_MAPERR) la
  if (← get).tileGrant.isSome then
  if x.pastEof kind page then signal SIGBUS BUS_ADRERR la
  let access := Bits.ofFlags 64 [(2, true), (1, kind == .write), (4, kind == .execute)]
  let codes := [(FloatException.invalid, FPE_FLTINV), (.zeroDivide, FPE_FLTDIV),
  let counts ← chance .countsAsMapped
  let isPrefix := fun (b : Byte) => b.field 4 4 == 4
  let mapped := (x.pages.get page).any fun m => m.state != .guard || counts
  let opcode := u64At ((← pinRead rip (max (size .read) (size .execute))).dropWhile isPrefix) 0
  let page := pageOf la
  let reason := access ||| ((← choose (.faultCode la)) &&& 0x29#64)
  let signal := signalFault i u 14#8 [(Sigframe.err, reason), (Sigframe.cr2, la)]
  let size := fun kind => (((Buffer.mk rip 15 kind).addresses space).takeWhile Option.isSome).length
  let size := if (← pinRead u.rip 1) == [0xCD#8] then 2 else 1
  let space := (← get).space
  let trap := words.map fun x => (x.1, x.2.toBytes)
  let words := (Sigframe.trapno, vector.zext 64) :: (Sigframe.err, 0#64) :: more
  match codes.find? fun x => raised.get x.1 && !masked.get x.1 with
  modifyState (forceSignal i signo code (address.zext 256))
  signalFault i { clearResume u with rip := u.rip + Bits.ofNat 64 size } 3#8 [] SIGTRAP SI_KERNEL
  { u with systemFlags.rf := false }
  | none => exitToUser i u
  | some x => signalFault i u e.vector [] SIGFPE x.2 u.rip
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Faults that become signals. -/
/-- A guard may count as mapped or not. The error code shows the access, and may also show a present
/-- A trap clears the resume flag, and #GP may. -/
/-- INT3 has one byte, and INT 3 two. -/
/-- The first exception that is raised and not masked. With none, the fault is ignored. -/
/-- The frame shows the vector, and an error code of zero unless `more` has another. -/
/-- Undefined if Linux may emulate the instruction (UMIP: opcode 0F 00 or 0F 01, also after a prefix
/-- With permission, the thread gets tile data and the instruction starts again. -/
@[expose] public section
def breakpoint (i : Nat) (u : UserRegs) : M UserRegs := do
def clearResume (u : UserRegs) : UserRegs :=
def demandNotEmulated (rip : U64) : M Unit := do
def floatFault (i : Nat) (u : UserRegs) (e : Exception) (raised masked : FloatExceptions) :
def signalFault (i : Nat) (u : UserRegs) (vector : Byte) (more : List (Nat × U64))
def signalPageFault (i : Nat) (u : UserRegs) (la : U64) (kind : AccessKind) (x : MmState) :
def tileFault (i : Nat) (u : UserRegs) : M UserRegs := do
end X86.User.Linux
module
namespace X86.User.Linux
of Xen or KVM, which starts with 0F 0B) or skip it (CLI and STI, with I/O privilege). -/
page (bit 0), a reserved bit (3) or a protection key (5). -/
public import X86User.Linux.Return
