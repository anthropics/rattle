-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Signal.Fault

/-! The functions of the vDSO, the library that Linux maps into a process. Each counts as a stay in
the kernel, from its first instruction to its return. -/

@[expose] public section
namespace X86.User.Linux
open Insn

/-- The upper half of the result is lost. -/
def asInt (c : M U64) : M U64 := do
  let result ← toWord c
  pure ((← anyBits 32) ++ result.slice 0 32)

def returnWritten (pages : List Nat) : M Unit := forM (returnFreed fun _ => true) pages

/-- A failure comes from a system call, which does not return in a dying process. -/
def returning (i : Nat) (taken : List Nat) (c : M U64) : M U64 :=
  onFail (ensuring c (returnWritten taken)) fun _ => void (unlessGroupExit i)

/-! ## Random bytes -/

/-- The size of a seed, the state that `getrandom` keeps in memory of the process. -/
def seedBytes : Nat := 144

/-- A call for random bytes, which has the size of a seed in R8. -/
def drawsRandom (u : UserRegs) (call : Sysno) : Bool :=
  call == .getrandom && (u.gpr.get .r8).toNat == seedBytes

/-- All ones in R8 asks for the size of a seed, and the rights and flags with which to map it. -/
def describeSeed (u : UserRegs) : M U64 := do
  let r := u.gpr.get
  let told := [Bits.ofNat 64 seedBytes, readWrite, MAP_DROPPABLE ||| MAP_ANONYMOUS]
  demand (r .rdi == 0#64 && r .rsi == 0#64 && (r .rdx).field 0 32 == 0 && ~~~r .r8 == 0#64)
  returnZero (copyOut (r .rcx) (told.flatMap (·.toBytes.take 4) ++ Bits.toBytes 0#416))

/-- The place of a seed that lies within a droppable page. -/
def State.seed (x : State) (a : Nat) : Option Nat :=
  let holds := fun (m : UserPage) =>
    m.state == .droppable && m.writable && a % pageBytes + seedBytes ≤ᵇ pageBytes
  ((x.pages.get (a / pageBytes)).filter holds).map (·.frame * pageBytes + a % pageBytes)

/-- The seed overlaps no other and serves one thread at a time. -/
def withSeed (u : UserRegs) (c : M U64) : M U64 := do
  let a := u.gpr.get .rcx
  let place ← orUnmodelled ((← get).seed a.toNat)
  let mark := fun user (x : State) =>
    { x with seeds := (place, user) :: x.seeds.filter (·.1 != place) }
  demand ((← getModifyState (mark (some a.toNat))).seeds.all fun s =>
    if s.1 == place then s.2.isNone else PageRange.disjoint ⟨s.1, seedBytes⟩ ⟨place, seedBytes⟩)
  ensuring c (modifyState (mark none))

/-- More may be written than the result says. -/
def drawRandom (a size flags : U64) : M U64 := do
  let room ← Param.marshal [a, size] a ⟨a, size.toNat, .write⟩ (.outReceived 1)
  let args := [room, .value size, .value (Param.int.truncate flags)]
  let row := Signature.lockless .getrandom (.cutWith [EINTR] (.sameOrPages 1)) []
  let reply ← fillingFreed (← getMm) (outputs args) (row.filled args) do
    pinOutputs args
    askUninterruptibly .getrandom (row.result.allows [a, size]) args
  ofWord reply.result

/-- Drawing uses XMM0 to XMM9. -/
def loseVectors (u : UserRegs) (call : Sysno) : M UserRegs := do
  if drawsRandom u call then
    let lost ← anyBits 1280
    let low := fun (v : VReg) => (u.vec.get v).splice 0 (lost.slice (128 * v.toNat) 128)
    pure { u with vec := .ofFn fun v => if v.toNat <ᵇ 10 then low v else u.vec.get v }
  else pure u

/-! ## Calls -/

/-- The buffers that a function fills. Null is no buffer, but for `clock_gettime`. -/
def vdsoBuffers (u : UserRegs) (call : Sysno) : Option (List Buffer) :=
  let given := fun (sizes : List (Gpr × Nat)) =>
    some ((sizes.map fun x => Buffer.mk (u.gpr.get x.1) x.2 .write).filter (·.start != 0#64))
  match call with
  | .gettimeofday => given [(.rdi, 16), (.rsi, 8)]
  | .time => given [(.rdi, 8)]
  | .clock_gettime => some [⟨u.gpr.get .rsi, 16, .write⟩]
  | .clock_getres => given [(.rsi, 16)]
  | .getcpu => given [(.rdi, 4), (.rsi, 4)]
  | .getrandom =>
    given [if drawsRandom u call then (.rdi, (u.gpr.get .rsi).toNat) else (.rcx, 64)]
  | _ => none

def vdsoBody (i : Nat) (u : UserRegs) (call : Sysno) (taken : List Nat) : M U64 :=
  let r := u.gpr.get
  let ask := returning i taken (external i call [r .rdi, r .rsi])
  match call with
  | .time | .getcpu => ask
  | .getrandom =>
    if drawsRandom u call then
      returning i taken (withSeed u (drawRandom (r .rdi) (r .rsi) (r .rdx)))
    else describeSeed u
  | _ => asInt ask

def clobberRegs (u : UserRegs) : List Gpr → M UserRegs
  | [] => pure u
  | g :: rest => do clobberRegs { u with gpr := u.gpr.set g (← anyBits 64) } rest

def apxGprs : List Gpr := (List.range 16).map extendedGpr

def anyFlags : M Flags := do return { Flags.ofBits (← anyBits 64) with df := false }

/-- The arithmetic flags and the registers that a callee need not keep are lost. This is user code,
so it returns even in a dying process. -/
def vdsoReturn (i : Nat) (u : UserRegs) (rip result : U64) : M UserRegs := do
  let gpr := (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).set .rax result
  let v ← clobberRegs { u with rip := rip, gpr := gpr, flags := (← anyFlags) }
    ([.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] ++ apxGprs)
  returnLive i v (← get)

/-- The parts that lie in other pages. -/
def outsidePages (pages : List Nat) (buffers : List Buffer) : List Buffer :=
  if pages.isEmpty then buffers
  else (buffers.flatMap splitByPage).filter fun r => !pages.contains (pageOf r.start)

/-- What a stopped function needs to go on: its registers `v`, its buffers outside the pages that it
`spared`, and its stack within the `room` below that of its caller `u`. The first words are `room`,
the number of those pages, and the pages. -/
def vdsoSnapshot (u v : UserRegs) (room : Nat) (spared : List Nat) (x : State) : M (List Byte) := do
  let top := (u.gpr.get .rsp).toNat + 8
  let low := max ((v.gpr.get .rsp).toNat - redZone.toNat) (top - 8 - room)
  let steady := { v with systemFlags.rf := false }
  let buffers := outsidePages spared (((x.vdsoEntries.lookup u.rip).bind (vdsoBuffers u)).getD [])
  let bytes ← mapM pinReadBuffer (⟨Bits.ofNat 64 low, top - low, .write⟩ :: buffers)
  let words := (room :: spared.length :: spared).map (Bits.ofNat 64) ++ sigcontextWords steady
