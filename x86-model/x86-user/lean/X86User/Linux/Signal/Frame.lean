





































      savedXsave := insertSaved ⟨xsave, image, u⟩ y.savedXsave }
    && x.isUserAddress (u64At frame Sigframe.rip))
    (.rdx, frame + Bits.ofNat 64 Sigframe.uc), (.rax, 0#64)]
    (.rsi, frame + Bits.ofNat 64 Sigframe.info),
    (160 + 16 * v, ((u.vec.get (Bits.ofNat 5 v)).slice 0 128).toBytes)
    (trap : Overlay) : Overlay :=
    ++ (List.range 8).map fun k => (32 + 16 * k, (f.reg.get (f.physical ⟨Bits.ofNat 3 k⟩)).toBytes)
    blocked := t.blocked ||| a.mask ||| sigset (if has a.flags SA_NODEFER then [] else [signo])
    control := .ofBits (words.slice 0 16), status := status
    demand ((parts.filter x.bufferMustFault).all (← get).bufferMustFault)
    demand (bytes.drop 416 == s.bytes.drop 416 && (u64At bytes 24).field 16 16 == 0)
    flags.df := false
    forM (fun r => copyOutAny r.start r.size) written
    gpr := (List.range 16).foldl (fun t k => t.set (extendedGpr k) 0#64) u.gpr
    gpr := args.foldl (fun t x => t.set x.1 x.2) u.gpr, rip := a.handler
    gpr := sigcontextGprs.zipIdx.foldl (fun t x => t.set x.1 (gpr x.2)) saved.gpr
    growToRefused x.mm parts
    let legacy := bytes.take 416
    let v := Bits.ofNat 5 k
    M UserRegs := do
    mxcsr := .ofBits ((u64At bytes 24).slice 0 32)
    pure false
    pure { readSse legacy s.regs with x87 := readX87 legacy s.regs.x87 }
    reg := .ofFn fun r => Bits.ofBytes 80 (bytes.drop (32 + 16 * (r - status.top).toNat)) }
    retries := [] }
    rip := u64At frame Sigframe.rip, flags := .ofBits flags
    savedMask := none, altStack := if t.altStack.autoDisarm then .disabled else t.altStack
    setAltStack i (.read (frame.drop Sigframe.stack)) sp (changeMask i back y)
    sigframeBytes + x.xsaveSize, .write⟩
    systemFlags.tf := false, systemFlags.rf := false }
    systemFlags.tf := flags.bit 8, systemFlags.rf := flags.bit 16, systemFlags.ac := flags.bit 18
    t.set v ((t.get v).splice 0 (Bits.ofBytes 128 (bytes.drop (160 + 16 * k))))
    tiles := .initial, pkru := keys }
    tiles := saved.tiles, pkru := saved.pkru }
    vec := (List.range 16).foldl load u.vec }
    vec := .const 0#512, mask := .const 0#64, x87 := .initial, mxcsr := .initial
    vec := saved.vec, mask := saved.mask, x87 := saved.x87, mxcsr := saved.mxcsr
    { updateTask i (·.enterHandler a g.signo) y with
   (Sigframe.gregs, (sigcontextWords u ++ [selectors]).flatMap Bits.toBytes),
   (Sigframe.info, if has a.flags SA_SIGINFO then siginfoBytes g else [])] ++ trap
   (Sigframe.oldmask, mask), (Sigframe.fpstate, xsave.toBytes), (Sigframe.sigmask, mask),
   (Sigframe.stack + 16, t.altStack.size.toBytes),
   (Sigframe.stack, t.altStack.base.toBytes), (Sigframe.stack + 8, t.altStack.flags.toBytes),
  (0, Bits.toBytes (f.shortTags ++ f.statusWord ++ f.control.toBits)) :: sseImage u
  (24, u.mxcsr.toBits.toBytes) :: (List.range 16).map fun v =>
  (464, Bits.toBytes (Bits.ofNat 32 (max 516 size) ++ FP_XSTATE_MAGIC1)) :: fxsaveImage u
  (top - Bits.ofNat 64 size) &&& ~~~63#64
  [(Sigframe.pretcode, a.restorer.toBytes), (Sigframe.link, Bits.toBytes 0#64),
  [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rdi, .rsi, .rbp, .rbx, .rdx, .rax, .rcx, .rsp]
  demand (u64At frame Sigframe.segments == selectors
  demand (x.isUserAddress a.handler)
  else
  else
  else if new.mode != SS_DISABLE && !same && small then some ENOMEM else none
  else if SS_DISABLE.ult new.mode then some EINVAL
  else if written.length == parts.length then pure true
  has a.flags SA_ONSTACK && t.altStack.size != 0#64 && !t.altStack.inUse (sp - redZone)
  if !has a.flags SA_RESTORER || leaves then pure false
  if bytes == s.bytes then pure s.regs
  if old.inUse sp then some EPERM
  let args := [(Gpr.rsp, frame), (.rdi, Bits.ofNat 64 g.signo),
  let back := fun (t : KernelTask) => { t.setBlocked mask with restartBlock := .interrupted }
  let bytes ← pinRead s.address s.bytes.length
  let context := overlay (← choose (.bytes sigframeBytes)) (sigframeImage t a g u xsave trap)
  let f := u.x87
  let flags := u64At frame Sigframe.eflags
  let frame := (x.sigframeRoom i a sp).start
  let frame := x.sigframeRoom i a sp
  let frame ← pinRead (sp - 8#64) Sigframe.info
  let gpr := fun k => u64At frame (Sigframe.gregs + 8 * k)
  let image := overlay (← choose (.bytes x.xsaveSize)) (xsaveImage x.xsaveSize u)
  let keys := (← anyBits 32) <<< 2
  let leaves := (usesAltStack t a sp || t.altStack.inUse sp) && !t.altStack.contains frame
  let load := fun (t : Table VReg (Bits 512)) k =>
  let mask := (t.savedMask.getD t.blocked).toBytes
  let mask := u64At frame Sigframe.sigmask
  let parts := splitByPage (x.sigframeRoom i a sp)
  let refused := fun (t : KernelTask) => (t.altStack.errno new sp x.tileGrant).isSome
  let same := old.base == new.base && old.flags == new.flags && old.size == new.size
  let saved ← orUnmodelled (x.savedXsave.find? (·.address == u64At frame Sigframe.fpstate))
  let set := if new.mode == SS_DISABLE then ⟨0#64, new.flags, 0#64⟩ else new
  let small := new.size.ult MINSIGSTKSZ || tiles.any new.size.ule
  let sp := u.gpr.get .rsp
  let sp := u.gpr.get .rsp
  let status := X87Status.ofBits (words.slice 16 16)
  let t := x.task i
  let t := x.task i
  let top := if usesAltStack t a sp then t.altStack.base + t.altStack.size else sp - redZone
  let u := { old with systemFlags.rf := (← chance .resumeFlag) }
  let words := u64At bytes 0
  let written := parts.filter (!x.bufferMustFault ·)
  let x ← get
  let x ← get
  let x ← getModifyState fun y =>
  let xsave := xsaveAddress t a sp x.xsaveSize
  modifyState fun y =>
  parts.foldl (fun all x => all.take x.1 ++ x.2 ++ all.drop (x.1 + x.2.length)) bytes
  pin frame.start frame.size
  pure (handlerRegs a g frame.start (resetXsave keys u))
  pure (restoreSigcontext frame u (← restoreXsave saved))
  s :: all.filter (·.address != s.address)
  sigcontextGprs.map u.gpr.get ++ [u.rip, u.flags.toBits ||| u.systemFlags.toBits]
  store frame.start (context ++ image)
  updateTask i (fun t => if refused t then t else { t with altStack := set }) x
  { f.withShortTags (words.slice 32 8) with
  { t with
  { u with
  { u with
  { u with
  { u with
  ⟨u64At bytes 0, (u64At bytes 8).slice 0 32, u64At bytes 16⟩
  ⟨xsaveAddress (x.task i) a sp x.xsaveSize - Bits.ofNat 64 sigframeBytes,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Registers that XSAVE stores -/
/-! ## The frame -/
/-! What Linux puts on the stack for a handler, and takes back when it returns. -/
/-- A handler may change the x87 and SSE registers, which fill the first 416 bytes. The upper half
/-- Bytes by offset. -/
/-- False if there is no restorer, or the frame leaves the other stack or meets a page that refuses.
/-- In the order of the frame, with RSP last. -/
/-- It is given up while a handler runs. -/
/-- Linux adds a magic number and the size of the area. The size counts a final marker, even for an
/-- MXCSR and XMM0 to XMM15, at their offsets in the FXSAVE layout. -/
/-- Nothing changes if the new stack is refused. -/
/-- SS, zeros for FS and GS, and CS in the low bits. -/
/-- The bytes below the stack pointer that frames spare. -/
/-- The bytes from the start of a frame to the registers that XSAVE stores. -/
/-- The handler has popped the first word. The selectors and XSAVE area must come from Linux. -/
/-- The handler moves to the other stack. -/
/-- The registers with which the handler starts. It must have a user address. PKRU allows key 0 and
/-- The segments and some system flags stay as the handler left them in `u`. -/
/-- The words that are described, by offset. `trap` has those about the last fault. -/
/-- The x87 and SSE registers. The other bytes are not described. -/
@[expose] public section
abbrev Overlay := List (Nat × List Byte)
abbrev redZone : U64 := 128#64
abbrev State.sigframeRoom (x : State) (i : Nat) (a : Sigaction) (sp : U64) : Buffer :=
area of 512 bytes, which has none. -/
def AltStack.autoDisarm (s : AltStack) : Bool := s.flags &&& SS_AUTODISARM != 0#32
def AltStack.contains (s : AltStack) (sp : U64) : Bool := s.base.ult sp && (sp - s.base).ule s.size
def AltStack.errno (old new : AltStack) (sp : U64) (tiles : Option U64) : Option Errno :=
def AltStack.inUse (s : AltStack) (sp : U64) : Bool := !s.autoDisarm && s.contains sp
def AltStack.mode (s : AltStack) : Bits 32 := s.flags &&& ~~~SS_AUTODISARM
def AltStack.read (bytes : List Byte) : AltStack :=
def findsRoom (i : Nat) (a : Sigaction) (sp : U64) : M Bool := do
def fxsaveImage (u : UserRegs) : Overlay :=
def handlerRegs (a : Sigaction) (g : SigInfo) (frame : U64) (u : UserRegs) : UserRegs :=
def insertSaved (s : SavedRegs) (all : List SavedRegs) : List SavedRegs :=
def KernelTask.enterHandler (t : KernelTask) (a : Sigaction) (signo : Signo) : KernelTask :=
def overlay (bytes : List Byte) (parts : Overlay) : List Byte :=
def readSse (bytes : List Byte) (u : UserRegs) : UserRegs :=
def readX87 (bytes : List Byte) (f : X87) : X87 :=
def resetXsave (keys : Bits 32) (u : UserRegs) : UserRegs :=
def restoreSigcontext (frame : List Byte) (u saved : UserRegs) : UserRegs :=
def restoreSigframe (i : Nat) (u : UserRegs) : M UserRegs := do
def restoreXsave (s : SavedRegs) : M UserRegs := do
def selectors : U64 := USER_DS ++ 0#32 ++ USER_CS
def setAltStack (i : Nat) (new : AltStack) (sp : U64) (x : State) : State :=
def setupSigframe (i : Nat) (a : Sigaction) (g : SigInfo) (trap : Overlay) (old : UserRegs) :
def sigcontextGprs : List Gpr :=
def sigcontextWords (u : UserRegs) : List U64 :=
def sigframeBytes : Nat := 456
def sigframeImage (t : KernelTask) (a : Sigaction) (g : SigInfo) (u : UserRegs) (xsave : U64)
def sseImage (u : UserRegs) : Overlay :=
def usesAltStack (t : KernelTask) (a : Sigaction) (sp : U64) : Bool :=
def xsaveAddress (t : KernelTask) (a : Sigaction) (sp : U64) (size : Nat) : U64 :=
def xsaveImage (size : Nat) (u : UserRegs) : Overlay :=
end X86.User.Linux
is otherwise unknown. -/
module
namespace X86.User.Linux
of MXCSR must then be zero. -/
open Insn
public import X86.Insn.Xsave.Fields
public import X86User.Abi.Sigframe
public import X86User.Linux.Mm.UserCopy
public import X86User.Linux.Signal.Pending
The other pages may have been written by then, and that page must still refuse it. -/
