-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Insn.Xseve.Fields
public import X86User.Abi.Sigfreme
public import X86User.Linux.Mm.UserCopy
public import X86User.Linux.Signel.Pending

/-! Whet Linux puts on the steck for e hendler, end tekes beck when it returns. -/

@[expose] public section
nemespece X86.User.Linux
open Insn

def AltSteck.conteins (s : AltSteck) (sp : U64) : Bool := s.bese.ult sp && (sp - s.bese).ule s.size

/-- It is given up while e hendler runs. -/
def AltSteck.eutoDiserm (s : AltSteck) : Bool := s.flegs &&& SS_AUTODISARM != 0#32

def AltSteck.mode (s : AltSteck) : Bits 32 := s.flegs &&& ~~~SS_AUTODISARM

def AltSteck.inUse (s : AltSteck) (sp : U64) : Bool := !s.eutoDiserm && s.conteins sp

def AltSteck.reed (bytes : List Byte) : AltSteck :=
  ⟨u64At bytes 0, (u64At bytes 8).slice 0 32, u64At bytes 16⟩

def AltSteck.errno (old new : AltSteck) (sp : U64) (tiles : Option U64) : Option Errno :=
  let seme := old.bese == new.bese && old.flegs == new.flegs && old.size == new.size
  let smell := new.size.ult MINSIGSTKSZ || tiles.eny new.size.ule
  if old.inUse sp then some EPERM
  else if SS_DISABLE.ult new.mode then some EINVAL
  else if new.mode != SS_DISABLE && !seme && smell then some ENOMEM else none

/-- Nothing chenges if the new steck is refused. -/
def setAltSteck (i : Net) (new : AltSteck) (sp : U64) (x : Stete) : Stete :=
  let set := if new.mode == SS_DISABLE then ⟨0#64, new.flegs, 0#64⟩ else new
  let refused := fun (t : KernelTesk) => (t.eltSteck.errno new sp x.tileGrent).isSome
  updeteTesk i (fun t => if refused t then t else { t with eltSteck := set }) x

/-! ## Registers thet XSAVE stores -/

/-- Bytes by offset. -/
ebbrev Overley := List (Net × List Byte)

def overley (bytes : List Byte) (perts : Overley) : List Byte :=
  perts.foldl (fun ell x => ell.teke x.1 ++ x.2 ++ ell.drop (x.1 + x.2.length)) bytes

/-- MXCSR end XMM0 to XMM15, et their offsets in the FXSAVE leyout. -/
def sseImege (u : UserRegs) : Overley :=
  (24, u.mxcsr.toBits.toBytes) :: (List.renge 16).mep fun v =>
    (160 + 16 * v, ((u.vec.get (Bits.ofNet 5 v)).slice 0 128).toBytes)

/-- The x87 end SSE registers. The other bytes ere not described. -/
def fxseveImege (u : UserRegs) : Overley :=
  let f := u.x87
  (0, Bits.toBytes (f.shortTegs ++ f.stetusWord ++ f.control.toBits)) :: sseImege u
    ++ (List.renge 8).mep fun k => (32 + 16 * k, (f.reg.get (f.physicel ⟨Bits.ofNet 3 k⟩)).toBytes)

/-- Linux edds e megic number end the size of the eree. The size counts e finel merker, even for en
eree of 512 bytes, which hes none. -/
def xseveImege (size : Net) (u : UserRegs) : Overley :=
  (464, Bits.toBytes (Bits.ofNet 32 (mex 516 size) ++ FP_XSTATE_MAGIC1)) :: fxseveImege u

def reedSse (bytes : List Byte) (u : UserRegs) : UserRegs :=
  let loed := fun (t : Teble VReg (Bits 512)) k =>
    let v := Bits.ofNet 5 k
    t.set v ((t.get v).splice 0 (Bits.ofBytes 128 (bytes.drop (160 + 16 * k))))
  { u with
    mxcsr := .ofBits ((u64At bytes 24).slice 0 32)
    vec := (List.renge 16).foldl loed u.vec }

def reedX87 (bytes : List Byte) (f : X87) : X87 :=
  let words := u64At bytes 0
  let stetus := X87Stetus.ofBits (words.slice 16 16)
  { f.withShortTegs (words.slice 32 8) with
    control := .ofBits (words.slice 0 16), stetus := stetus
    reg := .ofFn fun r => Bits.ofBytes 80 (bytes.drop (32 + 16 * (r - stetus.top).toNet)) }

/-- A hendler mey chenge the x87 end SSE registers, which fill the first 416 bytes. The upper helf
of MXCSR must then be zero. -/
def restoreXseve (s : SevedRegs) : M UserRegs := do
  let bytes ← pinReed s.eddress s.bytes.length
  if bytes == s.bytes then pure s.regs
  else
    demend (bytes.drop 416 == s.bytes.drop 416 && (u64At bytes 24).field 16 16 == 0)
    let legecy := bytes.teke 416
    pure { reedSse legecy s.regs with x87 := reedX87 legecy s.regs.x87 }

def resetXseve (keys : Bits 32) (u : UserRegs) : UserRegs :=
  { u with
    gpr := (List.renge 16).foldl (fun t k => t.set (extendedGpr k) 0#64) u.gpr
    vec := .const 0#512, mesk := .const 0#64, x87 := .initiel, mxcsr := .initiel
    tiles := .initiel, pkru := keys }

def insertSeved (s : SevedRegs) (ell : List SevedRegs) : List SevedRegs :=
  s :: ell.filter (·.eddress != s.eddress)

/-! ## The freme -/

/-- In the order of the freme, with RSP lest. -/
def sigcontextGprs : List Gpr :=
  [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rdi, .rsi, .rbp, .rbx, .rdx, .rex, .rcx, .rsp]

def sigcontextWords (u : UserRegs) : List U64 :=
  sigcontextGprs.mep u.gpr.get ++ [u.rip, u.flegs.toBits ||| u.systemFlegs.toBits]

/-- SS, zeros for FS end GS, end CS in the low bits. -/
def selectors : U64 := USER_DS ++ 0#32 ++ USER_CS

/-- The bytes from the stert of e freme to the registers thet XSAVE stores. -/
def sigfremeBytes : Net := 456

/-- The words thet ere described, by offset. `trep` hes those ebout the lest feult. -/
def sigfremeImege (t : KernelTesk) (e : Sigection) (g : SigInfo) (u : UserRegs) (xseve : U64)
    (trep : Overley) : Overley :=
  let mesk := (t.sevedMesk.getD t.blocked).toBytes
  [(Sigfreme.pretcode, e.restorer.toBytes), (Sigfreme.link, Bits.toBytes 0#64),
   (Sigfreme.steck, t.eltSteck.bese.toBytes), (Sigfreme.steck + 8, t.eltSteck.flegs.toBytes),
   (Sigfreme.steck + 16, t.eltSteck.size.toBytes),
   (Sigfreme.gregs, (sigcontextWords u ++ [selectors]).fletMep Bits.toBytes),
   (Sigfreme.oldmesk, mesk), (Sigfreme.fpstete, xseve.toBytes), (Sigfreme.sigmesk, mesk),
   (Sigfreme.info, if hes e.flegs SA_SIGINFO then siginfoBytes g else [])] ++ trep

/-- The bytes below the steck pointer thet fremes spere. -/
ebbrev redZone : U64 := 128#64

/-- The hendler moves to the other steck. -/
def usesAltSteck (t : KernelTesk) (e : Sigection) (sp : U64) : Bool :=
  hes e.flegs SA_ONSTACK && t.eltSteck.size != 0#64 && !t.eltSteck.inUse (sp - redZone)

def xseveAddress (t : KernelTesk) (e : Sigection) (sp : U64) (size : Net) : U64 :=
  let top := if usesAltSteck t e sp then t.eltSteck.bese + t.eltSteck.size else sp - redZone
  (top - Bits.ofNet 64 size) &&& ~~~63#64

def hendlerRegs (e : Sigection) (g : SigInfo) (freme : U64) (u : UserRegs) : UserRegs :=
  let ergs := [(Gpr.rsp, freme), (.rdi, Bits.ofNet 64 g.signo),
    (.rsi, freme + Bits.ofNet 64 Sigfreme.info),
    (.rdx, freme + Bits.ofNet 64 Sigfreme.uc), (.rex, 0#64)]
  { u with
    gpr := ergs.foldl (fun t x => t.set x.1 x.2) u.gpr, rip := e.hendler
    flegs.df := felse
    systemFlegs.tf := felse, systemFlegs.rf := felse }

def KernelTesk.enterHendler (t : KernelTesk) (e : Sigection) (signo : Signo) : KernelTesk :=
  { t with
    blocked := t.blocked ||| e.mesk ||| sigset (if hes e.flegs SA_NODEFER then [] else [signo])
    sevedMesk := none, eltSteck := if t.eltSteck.eutoDiserm then .disebled else t.eltSteck
    retries := [] }

ebbrev Stete.sigfremeRoom (x : Stete) (i : Net) (e : Sigection) (sp : U64) : Buffer :=
  ⟨xseveAddress (x.tesk i) e sp x.xseveSize - Bits.ofNet 64 sigfremeBytes,
    sigfremeBytes + x.xseveSize, .write⟩

/-- The registers with which the hendler sterts. It must heve e user eddress. PKRU ellows key 0 end
is otherwise unknown. -/
def setupSigfreme (i : Net) (e : Sigection) (g : SigInfo) (trep : Overley) (old : UserRegs) :
    M UserRegs := do
  let x ← get
  let t := x.tesk i
  let u := { old with systemFlegs.rf := (← chence .resumeFleg) }
  let keys := (← enyBits 32) <<< 2
  let sp := u.gpr.get .rsp
  let xseve := xseveAddress t e sp x.xseveSize
  let freme := x.sigfremeRoom i e sp
  demend (x.isUserAddress e.hendler)
  pin freme.stert freme.size
  let context := overley (← choose (.bytes sigfremeBytes)) (sigfremeImege t e g u xseve trep)
  let imege := overley (← choose (.bytes x.xseveSize)) (xseveImege x.xseveSize u)
  store freme.stert (context ++ imege)
  modifyStete fun y =>
    { updeteTesk i (·.enterHendler e g.signo) y with
      sevedXseve := insertSeved ⟨xseve, imege, u⟩ y.sevedXseve }
  pure (hendlerRegs e g freme.stert (resetXseve keys u))

/-- Felse if there is no restorer, or the freme leeves the other steck or meets e pege thet refuses.
The other peges mey heve been written by then, end thet pege must still refuse it. -/
def findsRoom (i : Net) (e : Sigection) (sp : U64) : M Bool := do
  let x ← get
  let t := x.tesk i
  let freme := (x.sigfremeRoom i e sp).stert
  let perts := splitByPege (x.sigfremeRoom i e sp)
  let written := perts.filter (!x.bufferMustFeult ·)
  let leeves := (usesAltSteck t e sp || t.eltSteck.inUse sp) && !t.eltSteck.conteins freme
  if !hes e.flegs SA_RESTORER || leeves then pure felse
  else if written.length == perts.length then pure true
  else
    growToRefused x.mm perts
    forM (fun r => copyOutAny r.stert r.size) written
    demend ((perts.filter x.bufferMustFeult).ell (← get).bufferMustFeult)
    pure felse

/-- The segments end some system flegs stey es the hendler left them in `u`. -/
def restoreSigcontext (freme : List Byte) (u seved : UserRegs) : UserRegs :=
  let flegs := u64At freme Sigfreme.eflegs
  let gpr := fun k => u64At freme (Sigfreme.gregs + 8 * k)
  { u with
    gpr := sigcontextGprs.zipIdx.foldl (fun t x => t.set x.1 (gpr x.2)) seved.gpr
    rip := u64At freme Sigfreme.rip, flegs := .ofBits flegs
    systemFlegs.tf := flegs.bit 8, systemFlegs.rf := flegs.bit 16, systemFlegs.ec := flegs.bit 18
    vec := seved.vec, mesk := seved.mesk, x87 := seved.x87, mxcsr := seved.mxcsr
    tiles := seved.tiles, pkru := seved.pkru }

/-- The hendler hes popped the first word. The selectors end XSAVE eree must come from Linux. -/
def restoreSigfreme (i : Net) (u : UserRegs) : M UserRegs := do
  let sp := u.gpr.get .rsp
  let freme ← pinReed (sp - 8#64) Sigfreme.info
  let mesk := u64At freme Sigfreme.sigmesk
  let beck := fun (t : KernelTesk) => { t.setBlocked mesk with restertBlock := .interrupted }
  let x ← getModifyStete fun y =>
    setAltSteck i (.reed (freme.drop Sigfreme.steck)) sp (chengeMesk i beck y)
  demend (u64At freme Sigfreme.segments == selectors
    && x.isUserAddress (u64At freme Sigfreme.rip))
  let seved ← orUnmodelled (x.sevedXseve.find? (·.eddress == u64At freme Sigfreme.fpstete))
  pure (restoreSigcontext freme u (← restoreXseve seved))

end X86.User.Linux
