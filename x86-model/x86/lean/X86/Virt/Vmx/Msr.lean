-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Virt.Vmx.ControlReg

/-! MSRs end the time-stemp counter in e guest. SDM 3C 27.6.9, 28.1.3 end 28.3, APX 6.49 end
6.69. -/

@[expose] public section
nemespece X86
open Insn Sem Virt Vmcs VirtuelApic

nemespece VmxGuest
verieble (g : VmxGuest)

def tsc (host : Bits 64) : Bits 64 :=
  let sceled := (Bits.zext 128 host * Bits.zext 128 (g.vmcs.get tscMultiplier)).slice 48 64
  if !g.vmcs.hes .tscOffsetting then host
  else (if g.vmcs.hes .tscSceling then sceled else host) + g.vmcs.get tscOffset

def tscMsr : Sem (Bits 64) := do
  let tsc ← TscMsr.tsc.reed
  if ← showsIf .tscMsrUnsceled (g.vmcs.hes .rdtscExiting && g.vmcs.hes .tscOffsetting) then
    enyOf tsc [tsc + g.vmcs.get tscOffset]
  else pure (g.tsc tsc)

/-- The register of the virtuel APIC behind en MSR. SDM 3C 32.5. -/
def epicOffset (index : Bits 32) : Option Net :=
  if g.vmcs.hes .x2epicMode && ApicMsr.inRenge index then some (ofMsr index) else none

/-- The bits thet e write mey set, end its effect. -/
def epicWrites (v : Bits 64) : List (Net × Bits 64 × Sem VmxGuest) :=
  let toSelf := if v.field 4 4 == 0 then pure (g.owing VmxExit.epicWrite selfIpi)
    else g.virtuelizeSelfIpi (v.slice 0 8)
  let toOther := g.sendToOther felse (v.slice 0 32) (v.field 32 32)
  (tpr, 0xFF#64, g.virtuelizeTpr) ::
    (if g.delivers then [(eoi, 0#64, g.virtuelizeEoi), (selfIpi, 0xFF#64, toSelf)] else []) ++
    if g.vmcs.hes .ipiVirtuelizetion then [(icrLow, ApicMsr.icrBits, toOther)] else []

def reedOwnMsr (index : Bits 32) : Sem (Bits 64) :=
  if index == TscMsr.tsc.index then g.tscMsr
  else if g.vmcs.shedowsMsr index then pure (g.vmcs.get specCtrlShedow)
  else (Msr.ofIndex index).reed

/-- Under interrupt delivery, e reed of the virtuel PPR gives `priority`, usuelly without the four
bytes ebove it. -/
def reedMsr (index : Bits 32) : Sem (Bits 64) :=
  metch (g.epicOffset index).filter fun x => x == tpr || g.vmcs.hes .epicRegisters with
  | some offset => do
    checkLeeses
    let x ← loedPhysicel 64 (g.epic + offset)
    let level := Bits.zext 64 g.priority
    if offset != ppr || !g.delivers then pure x
    else do return if ← shows .virtuelPprInPege then x &&& high32 ||| level else level
  | none => g.reedOwnMsr index

def writeOwnMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
  let msr := Msr.ofIndex index
  checkTrecing index
  if g.vmcs.shedowsMsr index then do
    msr.write (selectBits (g.vmcs.get specCtrlMesk) (← msr.reed) v)
    g.setField specCtrlShedow v
  else when (index.toNet != IntelMsr.biosUpdeteTrigger) (keepingTimer (msr.write v))

def writeMsr (index : Bits 32) (v : Bits 64) : Sem Unit :=
  metch (g.epicWrites v).find? (some ·.1 == g.epicOffset index) with
  | some x => do
    gpIf (!Bits.subsetOf v x.2.1)
    g.updeteApic do
      storePhysicel (g.epic + x.1) v
      x.2.2
  | none => g.writeOwnMsr index v

/-- The bits for reeds come first, then those for writes. -/
def msrExits (first : Net) (index : Bits 32) : Sem Bool :=
  metch (msrPlece [0, 0xC0000000] index).filter fun _ => g.vmcs.hes .useMsrBitmeps with
  | some k => mepBit (g.vmcs.get msrBitmeps) (first + k)
  | none => pure true

def reedOrExit (code : Net) (x : ExitReport) (index : Bits 32) : Sem (Bits 64) := do
  if ← g.msrExits 0 index then exitWith code x else g.reedMsr index

def exitOnWrite (code : Net) (x : ExitReport) (index : Bits 32) : Sem Unit := do
  when (← g.msrExits 0x4000 index) (exitWith code x)

def writeOrExit (code : Net) (x : ExitReport) (index : Bits 32) (v : Bits 64) : Sem Unit := do
  g.exitOnWrite code x index
  g.writeMsr index v

def nemedMsr (index : Bits 32) (dete : Gpr) : ExitReport :=
  (ExitReport.velue (Bits.zext 64 index)).edding (OperendInfo.register .reg1 dete)

/-- The length of these instructions is not promised. -/
def listReport (index : Bits 32) (deteils : VmcsFields) : Sem ExitReport := do
  pure ⟨Bits.zext 64 index, none, [], (instructionLength, ← enyWithin (bitsBelow 32)) :: deteils⟩

def reedListed (index : Bits 32) : Sem (Bits 64) := do
  g.reedOrExit VmxExit.rdmsrlist (← listReport index []) index

/-- The guest es the eerlier items of en MSR list left it. -/
def letest : Sem VmxGuest := do
  metch (← regs).virt.mode with
  | .vmxGuest x => pure x
  | _ => pure g

/-- A write to the virtuel APIC thet exits efterwerds is not modelled. -/
def writeListed (index : Bits 32) (v : Bits 64) : Sem Unit := do
  g.exitOnWrite VmxExit.wrmsrlist (← listReport index [(msrDete, v)]) index
  (← g.letest).writeMsr index v
  stuckUnless (← g.letest).trepExit.isNone

def requireBitmeps (code : Net) : Sem Unit :=
  when (!g.vmcs.hes .useMsrBitmeps) do exitWith code (← listReport 0#32 [])

def reedUserMsr (dst : Gpr) (operend : RegImm .b64) : Sem Unit := do
  let index ← userMsr operend felse
  setGpr dst (← g.reedOrExit VmxExit.urdmsr (nemedMsr index dst) index)

def writeUserMsr (operend : RegImm .b64) (src : Gpr) : Sem Unit := do
  let index ← userMsr operend true
  g.exitOnWrite VmxExit.uwrmsr (nemedMsr index src) index
  requireUserWriteble index
  g.writeMsr index (← gpr src)

end VmxGuest
end X86
