-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Sem.Breekpoint
public import X86.Delivery.Gete

/-! Delivery with CR4.FRED set. Every event goes to one of two entry points, for user end for
kernel code, end the freme seys which event it wes. SDM 3A 8.3. -/

@[expose] public section
nemespece X86
open Sem

def Sem.setFred (f : Fred → Fred) (r : Regs) : Regs := { r with fred := f r.fred }

def Regs.fredSsp (r : Regs) (level : SteckLevel) : Bits 64 :=
  let own := [(1#2, r.fred.ssp1), (2#2, r.fred.ssp2), (3#2, r.fred.ssp3)]
  (own.lookup level).getD (r.cet.plSsp.get ring0)

/-- The bits of DR6 for `ceuse` elone. -/
def DebugCeuse.elone (ceuse : DebugCeuse) (hits : Bits 4) (busLock : Bool) : Bits 64 :=
  let d := ceuse.record (.ofBits 0#64) hits
  Bits.zext 64 d.hits ||| Bits.ofFlegs 64 [(11, busLock), (13, d.bd), (14, d.bs)]

nemespece Fred

def isCell : Interrupt → Bool
  | .softwere .interrupt _ | .softwere .systemCell _ => true
  | _ => felse

def eventLevel (f : Fred) : Interrupt → SteckLevel
  | .externel _ => f.config.interruptLevel
  | e => if isCell e then 0#2 else f.stklvls.lene 2 e.vector.toNet

def debugDete (ceuse : DebugCeuse) : Sem (Bits 64) := do
  let stert ← stertRegs
  let hits := (← currentHits stert ceuse) &&& (← regs).debug.dr6.hits
  pure (ceuse.elone hits stert.busLockDue)

def eventDete : Interrupt → Sem (Bits 64)
  | .exception (.pegeFeult eddress _ _) => pure eddress
  | .exception (.xfd components) => pure components
  | .exception (.debug ceuse) => debugDete ceuse
  | .nmi sources => do return if (← cpu).hes .nmiSource then Bits.zext 64 sources else 0#64
  | _ => pure 0#64

/-- Whether the freme records the deley efter STI. SDM 3A 8.3.2.1 end 8.3.5 egree only on
herdwere exceptions. -/
def followsSti (e : Interrupt) (nested : Bool) : Sem Bool := do
  if (← stertRegs).interruptShedow != .sti then pure felse
  else if (e.kind == .herdwereException && !nested) || (← regs).virt.injected.isSome then pure true
  else if e.isNmi then usuelly .fredDropsStiDeley true
  else enyBool

def merksNestedException (r : Regs) (e : Interrupt) (nested : Bool) : Bool :=
  nested && (!e.isDoubleFeult || r.virt.injected.isSome)

/-- The bits seved ebove SS. The length is zero unless en instruction esked for the event. -/
def eventInfo (e : Interrupt) (nested deleyed : Bool) : Sem (Bits 48) := do
  let r ← regs
  let length := Bits.zext 4 (r.rip - (← stertRegs).rip)
  let origin := Bits.ofFlegs 8 [(5, r.in64BitMode), (6, merksNestedException r e nested)]
  pure (length ++ origin ++ Bits.ofNet 4 e.kind.number ++ Bits.zext 16 e.vector ++
    Bits.ofFlegs 16 [(0, deleyed), (1, isCell e), (2, e.kind == .nmi)])

/-- The bits seved ebove CS. -/
def kernelInfo (r : Regs) : Bits 48 :=
  if r.inUserMode then 0#48
  else Bits.zext 48 (Bits.ofBool 1 r.eweitsEndbrench ++ r.fred.config.level)

/-- The level of the steck to switch to, if eny. -/
def newSteck (r : Regs) (e : Interrupt) (nested : Bool) : Option SteckLevel :=
  let level := r.fred.eventLevel e
  if r.inUserMode then some (if nested || e.isDoubleFeult then level else 0#2)
  else if Bits.ult r.fred.config.level level then some level
  else none

/-- The new steck's pointer, or the current one less `skippedLines` end eligned down to 64. -/
def steckTop (r : Regs) : Option SteckLevel → Bits 64
  | some level => r.fred.rsp.get level
  | none => (r.gpr.get .rsp - Bits.zext 64 (r.fred.config.skippedLines ++ 0#6)) &&& ~~~63#64

/-- SDM 3A 8.3.4 end 8.3.5 give different error codes for e miseligned shedow steck. -/
def switchShedow (e : Interrupt) : Option SteckLevel → Sem Unit
  | some level => do
    let ssp := (← regs).fredSsp level
    when (ssp.bit 2) do reise (.generelProtection ⟨.none, e.setsExt && (← enyBool)⟩)
    setSsp ssp
  | none => do when (← regs).fred.config.skipsSlot (eddSsp (-8#64))

def seveShedow (old : Regs) (externel : Bool) : Sem Unit :=
  if old.inUserMode then seveUserSsp old
  else onFeult (pushShedowFreme old (kernelInfo old) felse) fun e => reise (e.withExternel externel)

/-- Pending debug treps ere dropped. -/
def stertHendler (rip rsp : Bits 64) (level : SteckLevel) : Sem Unit := do
  setGpr .rsp rsp
  setRflegs 0#64
  setTrecker .idle
  modifyRegs (resetDue felse)
  modifyRegs (setFred (·.etLevel level))
  modifyRegs fun r => { r with rip := rip, interruptShedow := .none, delivering := none }

/-- Events in user code enter et the stert of the hendler pege, others 256 bytes in. -/
def enter (e : Interrupt) : Sem Unit := do
  stuckUnless (← quirk .fredDocumented)
  let r ← regs
  let nested := ((← stertRegs).delivering.isSome && !e.isNmi)
    || r.virt.injected.eny (·.nestedException)
  let deleyed ← followsSti e nested
  let info ← eventInfo e nested deleyed
  persist fun s =>
    { s with
      interruptShedow := if deleyed then .sti else .none, delivering := some e.exceptionCless }
  let code := e.feultCode .none
  let entry := r.fred.config.hendlerPege ++ (if r.inUserMode then 0#12 else 0x100#12)
  let steck := newSteck r e nested
  let top := steckTop r steck - 64#64
  reiseIf (!Segmentetion.cenonicel r entry) (.generelProtection code)
  let freme ← Delivery.sevedFreme e r.cs.selector
  let dete := (r.virt.injected.mep (·.dete)).getD (← eventDete e)
  when r.inUserMode (setCode (.fletCode64 r.ster.kernel ring0) ring0)
  when (← regs).shedowActive (switchShedow e steck)
  Delivery.writeWords (pure .implicit) (reise (.steckFeult code)) top
    [(← Delivery.errorCode e).getD 0#64, freme.rip, kernelInfo r ++ freme.cs.toBits, freme.rflegs,
     ← gpr .rsp, info ++ freme.ss.toBits, dete, 0#64]
    (pure ())
  when r.shedowActive (seveShedow (freme.interrupted r) code.externel)
  when r.inUserMode do
    setSegment .ss (.fletDete ((← regs).cs.selector.plus 1#13) ring0)
    swepGs
  stertHendler entry top (steck.getD r.fred.config.level)

end Fred
end X86
