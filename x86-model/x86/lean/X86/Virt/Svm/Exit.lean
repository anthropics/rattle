

























             leases := s.leases.filter (·.start / pageBytes == g.saveArea / pageBytes) }
      (exitInfo2, ← orZero x.info2 (reservedInfo x).2), (exitIntInfo, event)] ++
    (fun x => g.adjusted.contains (x.offset, x.value) || unused.contains x.offset) all
    (setVirt fun s => { s with vmcbCache := (g.address, copy) :: s.vmcbCache.filter other })
    (SvmExit.incompleteIpi, 0#64, 0xFFFFF000#64),
    (SvmExit.ioio, high32 ||| bitsAt [1, 13, 14, 15], 0#64),
    (SvmExit.noAcceleration, ~~~0x100000FF0#64, ~~~bitsBelow 8)].lookup x.code).getD (0#64, 0#64)
    (SvmExit.taskSwitch, ~~~bitsBelow 16, high32 &&& ~~~bitsAt [36, 38, 44, 48]),
    else usual (word &&& ~~~unused) (unused ||| bitsBelow 19 <<< 12)
    else x)
    if c.has .lbrStack && x.offset == Save.debugExtnCtl then ⟨x.offset, 8, x.value &&& kept⟩
    if copied then pure g.vmcb.injected
    let copied := (← beganInjecting) && !(← shows .svmReportsFree)
    let unused := if word.hasErrorCode then 0#64 else high32
    let word : EventWord ← eventWord (reportedKind x.1) x.1
    lost
    maybe do storePhysical (g.address + Save.start) (← anyBits (8 * (pageBytes - Save.start)))
    pure (saved ^^^ (← anyBits 16384) <<< (8 * Save.start))
    pure [⟨pmlIndex, 2, ← closeLog (g.vmcb.word pmlBase) g.vmcb.logIndex⟩]
    slotsIf ((← cpu).has .busLockThreshold) [⟨busLocks, 2, g.vmcb.word busLocks⟩])
    slotsIf (c.has .decodeAssists) (← codeSlots x.bytes))
    slotsIf (c.has .nrips) (words [(nextRip, x.nextRip.getD 0#64)]) ++
    { r with debug := DebugReg.dr6.assign c status { r.debug with dr7 := control } }
    { s with mode := .bare, gif := false
  ([(SvmExit.crRead 0, unnamed), (SvmExit.crWrite 0, unnamed), (SvmExit.cr0Selective, unnamed),
  checkLeases
  discardPrefetch
  dropAny (fun _ => true) (fields.filter fun x => g.vmcb.fill [x] != g.vmcb)
  else if code != SvmExit.invalid then do pure (state ++ (← g.spentControls))
  else if ← shows .refusedVmrunSaves then lost else pure []
  fence .drain
  g.cache x.code state.isEmpty slots
  g.host.restoreSpeculation
  g.loadHost
  if !g.vmcb.logs || code == SvmExit.invalid then pure [] else do
  if e.byInstruction && e.kind != .softwareInterrupt then .hardwareException else e.kind
  if free == 0#64 then pure (x.getD 0#64) else usual (x.getD 0#64) free
  if ← showsIf .shutdownLosesGuest (code == SvmExit.shutdown) then do
  keepInterruptShadow during
  leaveLongModeUnless (Efer.known (g.host.word Save.efer)).lma
  leaveSpace none
  let all := Bits.ofNat 8 bytes.length :: bytes ++ spare.drop bytes.length
  let all := ⟨intControl, 2, pending⟩ :: ⟨interruptShadow, 1, shadow⟩ :: (← g.vmcb.exchanged)
  let bits := [(attrib Save.cs, code), (interruptShadow, 2#64)].lookup x.offset
  let c ← cpu
  let c ← cpu
  let c ← cpu
  let code := (pack (rights (← regs).cs) ^^^ x.value) ||| bitsAt [0, 8, 11]
  let control := Dr7.ofBits (rest &&& ~~~(bitsBelow 8 ||| bitsAt [11, 13]))
  let copy ← if code != SvmExit.shutdown then pure saved else do
  let cutNmi := event.isOneOf [.nmi] && unmasks
  let event ← g.interrupted during
  let fields : List Slot := [⟨vmgexitRax, 8, 0#64⟩, ⟨vmgexitCpl, 1, 0#64⟩]
  let free := if x.isSome then reserved else everyBit
  let idle := !(← cpu).has .vnmi || (← shows .svmReportsFree)
  let kept := (g.vmcb.word Save.debugExtnCtl).setBit 6 true
  let log ← g.logged x.code
  let lost : Sem (List Slot) := do pure ((← scrambled state) ++ (← g.spentControls))
  let masked := g.vmcb.flag vNmiMask && !cutNmi
  let other := fun (x : PAddr × Vmcb) => x.1 != g.address || x.2.guestAsid != copy.guestAsid
  let pending := ((g.vmcb.word intControl).setBit vNmiMask masked).setBit vIrq request
  let r := g.vmcb.restore g.host c (← regs)
  let r ← regs
  let r ← regs
  let records ← g.branchStack
  let records ← scrambled (slotsIf g.vmcb.swapsBranches (branchStackSlots c))
  let request := g.requested != (← showsIf .avicFree (g.vmcb.flag avicEnable))
  let rest ← if ← shows .svmEffectsFree then anyBits 64 else pure 0#64
  let saved := g.vmcb.fill slots
  let shadow := Bits.ofBool 64 ((← regs).interruptShadow != .none)
  let slots := log ++ state ++ (← report x event) ++ (← g.cleared)
  let spare ← if ← shows .svmReportsFree then do pure (← anyBits 120).toBytes else pure []
  let stale ← showsIf .refusedVmrunKeepsCopy idle
  let state ← g.guestState event
  let state ← g.savedState x.code event
  let status ← anyBits 64
  let unmasks := g.vmcb.flag vNmiEnable || !idle
  let unnamed := (if x.info1.any (·.msb) then 0#64 else 15#64, 0#64)
  let unused := if (← regs).in64BitMode then [limit Save.cs, base Save.cs] else []
  let written ← dropAny
  match (← startRegs).virt.mode with
  match during.event with
  mayDropUpperRsp
  misusedIf ((← PlatformMsr.setting AmdMsr.vmHsavePa) != some (Bits.ofNat 64 g.saveArea))
  modifyRegs fun _ =>
  onFault checkHost fun _ => resume .shutdown
  pure ((← Sem.mapM unobserved (← Sem.mapM openBits written)) ++ records)
  pure ((← startRegs).interruptShadow != .none && (← regs).interruptShadow == .none)
  pure (all.zipIdx.map fun x => ⟨instructionBytes + x.2, 1, x.1.zext 64⟩)
  pure (records.map fun x =>
  pure (words [(exitCode, Bits.ofNat 64 x.code), (exitInfo1, ← orZero x.info1 (reservedInfo x).1),
  pure (⟨eventInj, 8, 0#64⟩ ::
  pure { x with value := ← (bits.map (usual x.value)).getD (pure x.value) }
  resume .active
  Sem.forM (fun seg => do setSegment seg (← loadData seg (r.segment seg).selector)) [.ds, .es]
  Sem.forM (fun seg => do setSegment seg (← savedSegment seg)) [.es, .ss, .ds]
  setSegment .cs (← loadSegment r.cs.selector false Segment.isCode .segmentNotPresent)
  setSegment .ss (← loadStack r.ss.selector)
  setVirt fun s =>
  storeSlots g.address slots
  when (!(← regs).in64BitMode) (usuallyKeepUpperHalves .exitLosesUpperHalves)
  when (!stale)
  when (during.event.isSome && (← leftShadow)) regainShadow
  when (← regs).stepsInstructions singleStepTrap
  when (← regs).systemFlags.tf (maybe singleStepTrap)
  when g.vmcb.swapsBranches g.host.restoreBranches
  whenShown .exitReadsDescriptors reloadSegments
  whenShownIf .vmrunChecksPdptes r.paging.usesPae do gpIf (← hasBadPdpte r.paging)
  | .svmGuest x => pure x.owesEvent
  | _ => pure false
  | none => usual 0#64 (~~~bitsAt [31])
  | some x => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! #VMEXIT. APM 2 15.6 to 15.8 and 15.14.3, APM 3 VMRUN. -/
/-- A fault here shuts the processor down. -/
/-- After a shutdown the copy holds any guest state. A refusal that saved no state (`idle`) may
/-- An injected event is usually reported as it was written. -/
/-- An undefined value and `reserved` bits are usually clear. -/
/-- Breakpoints are disabled. APM 2 15.6. -/
/-- INT1, INT3 and INTO count as exceptions. -/
/-- The bits of EXITINFO1 and EXITINFO2 that carry nothing. LMSW, SMSW and CLTS name no register.
/-- The control of the stack of branch records gains no reserved bit. -/
/-- The count, the bytes, and unusually anything after them. -/
/-- The guest's state as an exit saves it. A virtual NMI whose delivery is cut short does not mask
/-- The shadow comes back as the delay after STI. -/
/-- The shadow lasts until an event in it has been delivered. -/
/-- To the host VMRUN is one instruction, so a single-step trap follows the exit, perhaps also
/-- Two fields for encrypted guests may be cleared. -/
/-- Unusually CS keeps more of its attributes or has any A, AVL and G, and the interrupt mask of
@[expose] public section
APM 2 15.8.1, 15.10.2, 15.14.1 and 15.29.9. -/
def beganInjecting : Sem Bool := do
def branchStack : Sem (List Slot) := do
def cache (code : Nat) (idle : Bool) (slots : List Slot) : Sem Unit := do
def checkHost : Sem Unit := do
def cleared : Sem (List Slot) :=
def codeSlots (bytes : List Byte) : Sem (List Slot) := do
def exit (x : SvmExit) (during : ExitContext) : Sem α := do
def guestState (event : EventWord) : Sem (List Slot) := do
def interrupted (during : ExitContext) : Sem EventWord :=
def keepInterruptShadow (during : ExitContext) : Sem Unit := do
def leftShadow : Sem Bool := do
def loadHost : Sem Unit := do
def logged (code : Nat) : Sem (List Slot) := do
def openBits (x : Slot) : Sem Slot := do
def orZero (x : Option (Bits 64)) (reserved : Bits 64) : Sem (Bits 64) :=
def regainShadow : Sem Unit := persist fun r => { r with interruptShadow := .sti }
def reloadSegments : Sem Unit := do
def report (x : SvmExit) (event : EventWord) : Sem (List Slot) := do
def reportedKind (e : Interrupt) : EventKind :=
def reservedInfo (x : SvmExit) : Bits 64 × Bits 64 :=
def savedState (code : Nat) (event : EventWord) : Sem (List Slot) := do
def spentControls : Sem (List Slot) := do
encrypted guests is set. -/
end SvmGuest
end X86
if only branches are stepped. The exit serializes (APM 2 7.5.1), and the guest's stores land before
its ASID is given up. -/
keep an older copy. -/
module
namespace SvmGuest
namespace X86
open Insn Sem
open Virt Vmcb
public import X86.Insn.Xsave.Area
public import X86.Machine.Guest.SvmRoute
public import X86.Virt.Svm.Swap
the next. An unchanged field need not be written, nor the base and limit of 64-bit code. -/
variable {α : Type} (g : SvmGuest)
