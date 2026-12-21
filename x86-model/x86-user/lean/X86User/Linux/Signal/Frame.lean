-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Xsave.Fields
public import X86User.Abi.Sigframe
public import X86User.Linux.Mm.UserCopy
public import X86User.Linux.Signal.Pending

/-! What Linux puts on the stack for a handler, and takes back when it returns. -/

@[expose] public section
namespace X86.User.Linux
open Insn

def AltStack.contains (s : AltStack) (sp : U64) : Bool := s.base.ult sp && (sp - s.base).ule s.size

/-- It is given up while a handler runs. -/
def AltStack.autoDisarm (s : AltStack) : Bool := s.flags &&& SS_AUTODISARM != 0#32

def AltStack.mode (s : AltStack) : Bits 32 := s.flags &&& ~~~SS_AUTODISARM

def AltStack.inUse (s : AltStack) (sp : U64) : Bool := !s.autoDisarm && s.contains sp

def AltStack.read (bytes : List Byte) : AltStack :=
  ⟨u64At bytes 0, (u64At bytes 8).slice 0 32, u64At bytes 16⟩

def AltStack.errno (old new : AltStack) (sp : U64) (tiles : Option U64) : Option Errno :=
  let same := old.base == new.base && old.flags == new.flags && old.size == new.size
  let small := new.size.ult MINSIGSTKSZ || tiles.any new.size.ule
  if old.inUse sp then some EPERM
  else if SS_DISABLE.ult new.mode then some EINVAL
  else if new.mode != SS_DISABLE && !same && small then some ENOMEM else none

/-- Nothing changes if the new stack is refused. -/
def setAltStack (i : Nat) (new : AltStack) (sp : U64) (x : State) : State :=
  let set := if new.mode == SS_DISABLE then ⟨0#64, new.flags, 0#64⟩ else new
  let refused := fun (t : KernelTask) => (t.altStack.errno new sp x.tileGrant).isSome
  updateTask i (fun t => if refused t then t else { t with altStack := set }) x

/-! ## Registers that XSAVE stores -/

/-- Bytes by offset. -/
abbrev Overlay := List (Nat × List Byte)

def overlay (bytes : List Byte) (parts : Overlay) : List Byte :=
  parts.foldl (fun all x => all.take x.1 ++ x.2 ++ all.drop (x.1 + x.2.length)) bytes

/-- MXCSR and XMM0 to XMM15, at their offsets in the FXSAVE layout. -/
def sseImage (u : UserRegs) : Overlay :=
  (24, u.mxcsr.toBits.toBytes) :: (List.range 16).map fun v =>
    (160 + 16 * v, ((u.vec.get (Bits.ofNat 5 v)).slice 0 128).toBytes)

/-- The x87 and SSE registers. The other bytes are not described. -/
def fxsaveImage (u : UserRegs) : Overlay :=
  let f := u.x87
  (0, Bits.toBytes (f.shortTags ++ f.statusWord ++ f.control.toBits)) :: sseImage u
    ++ (List.range 8).map fun k => (32 + 16 * k, (f.reg.get (f.physical ⟨Bits.ofNat 3 k⟩)).toBytes)

/-- Linux adds a magic number and the size of the area. The size counts a final marker, even for an
area of 512 bytes, which has none. -/
def xsaveImage (size : Nat) (u : UserRegs) : Overlay :=
  (464, Bits.toBytes (Bits.ofNat 32 (max 516 size) ++ FP_XSTATE_MAGIC1)) :: fxsaveImage u

def readSse (bytes : List Byte) (u : UserRegs) : UserRegs :=
  let load := fun (t : Table VReg (Bits 512)) k =>
    let v := Bits.ofNat 5 k
    t.set v ((t.get v).splice 0 (Bits.ofBytes 128 (bytes.drop (160 + 16 * k))))
  { u with
    mxcsr := .ofBits ((u64At bytes 24).slice 0 32)
    vec := (List.range 16).foldl load u.vec }

def readX87 (bytes : List Byte) (f : X87) : X87 :=
  let words := u64At bytes 0
  let status := X87Status.ofBits (words.slice 16 16)
  { f.withShortTags (words.slice 32 8) with
    control := .ofBits (words.slice 0 16), status := status
    reg := .ofFn fun r => Bits.ofBytes 80 (bytes.drop (32 + 16 * (r - status.top).toNat)) }

/-- A handler may change the x87 and SSE registers, which fill the first 416 bytes. The upper half
of MXCSR must then be zero. -/
def restoreXsave (s : SavedRegs) : M UserRegs := do
  let bytes ← pinRead s.address s.bytes.length
  if bytes == s.bytes then pure s.regs
  else
    demand (bytes.drop 416 == s.bytes.drop 416 && (u64At bytes 24).field 16 16 == 0)
    let legacy := bytes.take 416
    pure { readSse legacy s.regs with x87 := readX87 legacy s.regs.x87 }

def resetXsave (keys : Bits 32) (u : UserRegs) : UserRegs :=
  { u with
    gpr := (List.range 16).foldl (fun t k => t.set (extendedGpr k) 0#64) u.gpr
    vec := .const 0#512, mask := .const 0#64, x87 := .initial, mxcsr := .initial
    tiles := .initial, pkru := keys }

def insertSaved (s : SavedRegs) (all : List SavedRegs) : List SavedRegs :=
  s :: all.filter (·.address != s.address)

/-! ## The frame -/

/-- In the order of the frame, with RSP last. -/
def sigcontextGprs : List Gpr :=
  [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rdi, .rsi, .rbp, .rbx, .rdx, .rax, .rcx, .rsp]

def sigcontextWords (u : UserRegs) : List U64 :=
  sigcontextGprs.map u.gpr.get ++ [u.rip, u.flags.toBits ||| u.systemFlags.toBits]

/-- SS, zeros for FS and GS, and CS in the low bits. -/
def selectors : U64 := USER_DS ++ 0#32 ++ USER_CS
