





































        whenShown .partialStoreOnFault (void (locatePart a headerStart 8 .read))⟩,
      (op == .xrstors || !Bits.subsetOf (xstateBv header) enabled || header.slice 64 128 != 0#128)
      (r.withXsaveState last.result)
      (Sem.forM (fun c => when (early c.offset) (void (c.load a))) fields)
      (← inUse ⟨c, r.mode, .b64, .compacted enabled⟩ (XsaveComponent.among enabled)))
      ++ (← valueWrites (headerStart + 8) 8 (Bits.zext 512 format)))
      last.address == (← areaAddress a) && last.xcompBv == view.format.toBits
      let again := do loadAs .bytewise 64 (← locatePart a headerStart 8 .read)
      let old ← if ← shows .partialStoreOnFault then again else loadAs .bytewise 64 loc
      let x ← anyBits 64
      storeAs .bytewise .plain loc ((old &&& ~~~requested) ||| used)⟩]
      storeAs .bytewise .plain loc (if k == .pt && i == 0 then x.setBit 0 false else x)⟩)
      when (← usually .areaChecksFree (← quirk .areaProbedUpwards)) do
    (c, if moved && c.offset == mxcsrStart then mxcsr else k.source a (header.bit k.number) c)
    (par (headerWord a 0) (if xfdFirst then headerWord a 1 else formatWord doubt enabled a))
    (Sem.forM (fun i => maybe (keepLowBits 256 (Bits.ofNat 5 i))) (List.range 16))
    ++ (← headerWrites a requested (XsaveComponent.toBits used) view.format))
    -- The tags may be read before MXCSR.
    [last, firstUsed requested view.format]
    checkHeader op enabled (header ||| word) view.format)
    compacted || (← shows .headerTailChecked) || (← usually doubt (← quirk .headerReadWhole))
    dropAny (fun k => same && k.isIn listed) ks
    gpIf
    gpIf (!Bits.subsetOf (xstateBv header) present || header >>> 128 != 0#512)
    gpIf (!x.consistent)
    gpIf ((op == .xrstor && !(← cpu).has .xsavec) || !Bits.subsetOf present enabled)
    gpIf ((← readGpr .b32 .rcx) != 0#32 || !Bits.subsetOf v (← cpu).reportedComponents)
    gpIf (index != 1#32 || !c.has .xgetbvInUse)
    if view.cpu.hasQuirk .mxcsrSavedApart && skipped.contains .sse then [.mxcsr view.cpu] else []
    if view.cpu.hasQuirk .mxcsrSavedApart then .standard else XsaveFormat.ofBits last.xcompBv
    if ← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr) then [] else [XsaveComponent.sse]
    let early := fun (k : Nat) => k == mxcsrStart || (upwards && k <ᵇ mxcsrStart)
    let fields ← legacyFields pointers dst
    let format := (XsaveFormat.compacted present).toBits
    let listed := if view.mode.is64Bit then last.components else last.components >>> 32
    let same := last.cpl == (← regs).cpl && last.inGuest == (← regs).virt.inGuest &&
    let upwards ← showsIf .accessesReorder (← quirk .areaProbedUpwards)
    let v ← readEdxEax
    let word ← loadLate (← orLoad (headerWord a) x) (headerWord a x.1)
    let x ← orStuck (Xcr0.ofBits v)
    maybe (void (locatePart a 4 4 .read))
    Option XrstorInfo → Sem (List XsaveComponent)
    pure ((← valueWrites headerStart 8 (Bits.zext 512 used))
    pure (XsaveComponent.toBits
    requireCpl0
    SaveOp → List XsaveField
    SaveOp → Sem (List XsaveComponent)
    Sem RegUpdate := do
    setXcr0 x
    stuckUnless (Bits.subsetOf v (← cpu).userComponents)
    touchLegacy a .read
    touchLegacy dst .write
    unlessShown .mxcsrCheckFree
    whenShownIf .headerTailChecked (header >>> 192 != 0#512) gp
    writeArea .accessesReorder dst (← fieldWrites (← savedRegs) fields)
    XsaveComponent.agrees { view with format := format, mode := mode } r
    XsaveComponent.toBits ((XsaveComponent.among set).filter (same mode))
    { r with xrstorInfo := some ⟨r.cpl, r.virt.inGuest, address, word, listed, r.xsaveState⟩ }
    ⟨headerStart, 0, fun _ => do
    ⟨headerStart, 8, fun loc => do
    ⟨start + 8 * i, 8, fun loc => do
  checkXfd loaded
  dropAny (XsaveComponent.agrees view r r.xsaveInitial) ks
  dropAny (·.offset != start) ((List.range (view.cpu.componentSize k.number / 8)).map fun i =>
  else if movesMxcsr format.isCompacted used then mxcsrStart else headerStart
  else { last with result.mxcsr := r.mxcsr }
  gpIf (busy && saved)
  if index == 0#32 then pure enabled else do
  if r.cr4.osfxsr || r.mxcsr.toBits != Mxcsr.initial.toBits then last
  if saved then c.load a else c.reset
  if supervisor then .supervisorAreaChecksFree else .areaChecksFree
  if XsaveComponent.x87.isIn used then 0
  let (reserved, words) ← parUnder .loadsReorder (loadAhead ahead (headerWord a) (List.range' 2 6))
  let address ← areaAddress a
  let ahead := if op == .xrstors then doubt else .loadsReorder
  let busy := k == .uintr && (← regs).uintr.uinv != 0#8
  let c ← cpu
  let check := parAll ((reserved.take (if whole then 6 else 1)).map fun x => do
  let compacted := namesCompacted header
  let controls :=
  let doubt := areaDoubt (op == .xrstors)
  let early := !compacted || (← quirk .compactedMxcsrFirst)
  let enabled := r.xcr0.toBits
  let enabled ← enabledComponents (op == .xrstors) a
  let enables := x.zmmHi256 && !(← regs).xcr0.zmmHi256
  let fast := r.efer.ffxsr && r.in64BitMode && r.cpl == ring0
  let fields := (written.filter (·.tracked)).flatMap (XsaveComponent.fields view)
  let fields ← legacyFields pointers a
  let format :=
  let header : Bits 512 := words.1 ||| words.2
  let kept := fun (mode : Mode) (set : Bits 64) =>
  let kept := if !view.mode.is64Bit then requested else loaded
  let kept ← parUnder .loadsReorder check (loadAhead .loadsReorder load (if moved then [0] else []))
  let ks := XsaveComponent.among requested
  let ks := XsaveComponent.among requested
  let last := op.probedEnd view requested live - 1
  let late := if op == .xrstors then doubt else .mxcsrCheckFree
  let listed := kept ||| kept <<< 32
  let live := requested &&& ~~~(← regs).xfd
  let load := fun (_ : Nat) => (XsaveField.mxcsr view.cpu).load a
  let loaded := requested &&& xstateBv header
  let loose := op.looseFields view ks (used.filter fun k => !written.contains k)
  let moved := movesMxcsr compacted read
  let mxcsr := orLoad load (kept.2.headD (0, none))
  let narrow := kept .compat32 (last.components >>> 32)
  let present := if compacted then xcompBv header else enabled
  let probe := do
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← savedRegs
  let read := if compacted then loaded else requested
  let refused := namesCompacted word && !Bits.subsetOf ((xcompBv word).setBit 63 false) enabled
  let registers := if wide then [XsaveComponent.x87, .sse] else [.x87]
  let requested := enabled &&& (← readEdxEax)
  let requested ← requestedComponents (← enabledComponents (op == .xsaves) a)
  let requested ← requestedComponents enabled
  let same := fun (mode : Mode) =>
  let saved ← savedRegs
  let size := view.extent requested
  let sources := ks.flatMap fun k => (k.fields view).map fun c =>
  let start := k.start view
  let unknown ← Sem.mapM (XsaveComponent.anyWrites view) (written.filter (!·.tracked))
  let used ← inUse view (XsaveComponent.among live)
  let view ← areaView pointers (op.format requested)
  let view ← areaView pointers (XsaveFormat.ofBits (xcompBv header))
  let view ← areaView pointers .standard
  let whole :=
  let wide := !fast && (r.cr4.osfxsr || (← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr)))
  let word := view.format.toBits
  let word ← headerWord a 1
  let written ← op.written view a ks used
  let xfdFirst ← showsIf .xfdCheckedFirst ((← regs).xfd != 0#64)
  mayGpIf (busy || (saved && !k.tracked))
  modifyRegs fun r =>
  modifyRegs fun r => { r with xcr0 := x }
  modifyRegs fun r => { r with xrstorInfo := r.xrstorInfo.map (XrstorInfo.afterFxrstor r) }
  modifyRegs fun r => { r with xrstorInfo := r.xrstorInfo.map (XrstorInfo.unmodified view r) }
  noteRestore view a requested loaded
  probeArea (areaDoubt (op == .xsaves)) a .write (view.extent requested) 1 [0, last]
  probeArea doubt a .read headerEnd 8 [0, headerStart] [headerStart + 8]
  probeArea doubt a .read size 1 [] [size - 1, firstUsed (requested &&& present) view.format]
  probeArea doubt a .read size 1 [view.extent read - 1] []
  pure ((← loadPart a (headerStart + 8 * k) 8) <<< (64 * k))
  pure (if supervisor then r.xcr0.toBits ||| r.xss else r.xcr0.toBits)
  pure (registers.flatMap (XsaveComponent.fields view) ++ view.looseFields controls)
  pure (Segmentation.untag (← regs) (← linearStart a))
  pure requested
  pure word
  requireAreaAligned a 16
  requireAreaAligned a 64
  restoreFields (ks.contains .tiledata) (pure ()) (sources ++ (view.looseFields ks).map (·, mxcsr))
  restoreFields false probe (loadedFrom a fields)
  Sem.forM (keepLowBits n) ((List.range (← regs).mode.lowVectors).map (Bits.ofNat 5))
  stuckUnless (!requested.bit 9 || (← cpu).componentSize 9 ≤ᵇ 8)
  stuckUnless (XsaveComponent.toBits (XsaveComponent.among requested) == requested)
  touchSmallArea a kind headerStart [(headerStart - 1, 1), (0, 1)]
  unlessShown doubt do gpIf (refused && !(← quirk .headerReadWhole))
  when (enables && (← quirk .disabledHalfCleared))
  when (used.contains .uintr) (maybe stopNotifications)
  when (written.contains .uintr) stopNotifications
  when (← usuallyIf late early moved) (void mxcsr)
  when supervisor requireCpl0
  when xfdFirst (checkXfd loaded)
  writeArea .accessesReorder a ((← fieldWrites saved (fields ++ loose)) ++ unknown.flatten
  XsaveComponent.sse.isIn set || (!compacted && XsaveComponent.avx.isIn set)
  { last with components := kept view.mode last.components ||| narrow <<< 32 }
  | .compacted present => do
  | .compacted present => do
  | .emms => modifyRegs fun r => { r with x87 := r.x87.withShortTags 0#8 }
  | .fxrstor pointers src => execFxrstor pointers src
  | .fxsave pointers dst => do
  | .ldmxcsr src | .vldmxcsr src => do modifyRegs (← parseMxcsr (← readMem .b32 src))
  | .standard => do
  | .standard => pure [
  | .stmxcsr dst | .vstmxcsr dst => do store (← locateMem dst 4 .write) (← regs).mxcsr.toBits
  | .vzeroall => vzero 0
  | .vzeroupper => vzero 128
  | .xgetbv => do writeEdxEax (← execXgetbv (← readGpr .b32 .rcx))
  | .xrstor op pointers src => execXrstor op pointers src
  | .xsave => pure requested
  | .xsave => view.extent requested
  | .xsave op pointers dst => execXsave op pointers dst
  | .xsave | .xsaveopt => .standard
  | .xsave | .xsaveopt | .xsavec => view.looseFields requested
  | .xsavec => pure used
  | .xsavec | .xsaves => .compacted requested
  | .xsavec | .xsaves => view.extent live
  | .xsaveopt => if live == requested then view.extent live else XsaveComponent.tiledata.start view
  | .xsaveopt | .xsaves => do modifiedSince view a used (← regs).xrstorInfo
  | .xsaves =>
  | .xsetbv => do
  | none => pure ks
  | some last => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Managing x87 and vector state. SDM 1 10.5 and 13.6 to 13.12, APM 2 11.4.4 and 11.5. -/
/-- A component in its initial state may be reported as in use. -/
/-- A component may be skipped if the last restore was from this area and still lists it. -/
/-- A later save may skip the components noted here. SDM 1 13.8.3. -/
/-- Any values for the first word of an untracked component and some of the others. Bit 0 of trace
/-- Clear all but the low `n` bits of the registers that VEX can name. -/
/-- Forget the components that are no longer as the restore left them. AMD does not count MXCSR
/-- MXCSR is stored apart from the SSE registers in the standard layout, and by AMD's XSAVES
/-- MXCSR, and perhaps what lies before it, is checked before the rest unless `mxcsrCheckFree`. -/
/-- Refuse a bad header. The last 40 bytes of a standard one may be ignored. SDM 1 13.8. -/
/-- Register 1 reads as the components in use, counting MXCSR as the compacted layout does. -/
/-- Saving user-interrupt state turns notifications off, perhaps even if the save is skipped or
/-- The choice under which an area is checked in any order. -/
/-- The components the instruction may act on. -/
/-- The end that a save checks. Only XSAVE counts tile data that XFD disables. -/
/-- The fields of FXSAVE and FXRSTOR. Without CR4.OSFXSR the SSE registers, MXCSR or both may be
/-- The first byte that these components use, up to the header. -/
/-- The first word of a header lists the saved components. -/
/-- The first word of a standard header may be checked for reading before it is written. -/
/-- The header, the ends of the area and XFD are checked before anything is restored. So is MXCSR,
/-- The second word, which may be refused at once if it names a component that is not enabled. -/
/-- Those selected by EDX:EAX. Components that no manual describes are not modelled, such as one
/-- Upper halves that are enabled again may have been cleared meanwhile. APM 4 1.2.2. -/
/-- User-interrupt state faults if it is loaded while notifications are on, and may fault if it is
/-- Without CR4.OSFXSR, a later save may miss that FXRSTOR loaded MXCSR with 1F80H.
/-- Word `k` of the header, in its place. -/
@[expose] public section
def areaAddress (a : Address) : Sem (Bits 64) := do
def areaDoubt (supervisor : Bool) : Choice :=
def checkHeader (op : RestoreOp) (enabled : Bits 64) (header : Bits 512) : XsaveFormat → Sem Unit
def enabledComponents (supervisor : Bool) (a : Address) : Sem (Bits 64) := do
def execFxrstor (pointers : Size32Up) (a : Address) : Sem Unit := do
def execXgetbv (index : Bits 32) : Sem (Bits 64) := do
def execXrstor (op : RestoreOp) (pointers : Size32Up) (a : Address) : Sem Unit := do
def execXsave (op : SaveOp) (pointers : Size32Up) (a : Address) : Sem Unit := do
def firstUsed (used : Bits 64) (format : XsaveFormat) : Nat :=
def formatWord (doubt : Choice) (enabled : Bits 64) (a : Address) : Sem (Bits 512) := do
def headerWord (a : Address) (k : Nat) : Sem (Bits 512) := do
def headerWrites (a : Address) (requested used : Bits 64) : XsaveFormat → Sem (List AreaWrite)
def inUse (view : XsaveView) (ks : List XsaveComponent) : Sem (List XsaveComponent) := do
def legacyFields (pointers : Size32Up) (a : Address) : Sem (List XsaveField) := do
def modifiedSince (view : XsaveView) (a : Address) (ks : List XsaveComponent) :
def movesMxcsr (compacted : Bool) (set : Bits 64) : Bool :=
def namesCompacted (header : Bits 512) : Bool := header.bit 127
def noteRestore (view : XsaveView) (a : Address) (requested loaded : Bits 64) : Sem Unit := do
def requestedComponents (enabled : Bits 64) : Sem (Bits 64) := do
def SaveOp.format (requested : Bits 64) : SaveOp → XsaveFormat
def SaveOp.looseFields (view : XsaveView) (requested skipped : List XsaveComponent) :
def SaveOp.probedEnd (view : XsaveView) (requested live : Bits 64) : SaveOp → Nat
def SaveOp.written (view : XsaveView) (a : Address) (requested used : List XsaveComponent) :
def setXcr0 (x : Xcr0) : Sem Unit := do
def StateInstr.run : StateInstr → Sem Unit
def touchLegacy (a : Address) (kind : AccessKind) : Sem Unit :=
def vzero (n : Nat) : Sem Unit := do
def xcompBv (header : Bits 512) : Bits 64 := header.lane 64 1
def XrstorInfo.afterFxrstor (r : Regs) (last : XrstorInfo) : XrstorInfo :=
def XrstorInfo.unmodified (view : XsaveView) (r : Regs) (last : XrstorInfo) : XrstorInfo :=
def XsaveComponent.anyWrites (view : XsaveView) (k : XsaveComponent) : Sem (List AreaWrite) :=
def XsaveComponent.source (k : XsaveComponent) (a : Address) (saved : Bool) (c : XsaveField) :
def xstateBv (header : Bits 512) : Bits 64 := header.zext 64
end Insn
end X86
except in the compacted layout without the quirk `compactedMxcsrFirst`. The reserved words of the
faults. SDM 1 13.5.11. -/
header may be loaded before its first two words or after MXCSR. -/
left out, and EFER.FFXSR leaves out the registers in a 64-bit kernel. -/
module
namespace Insn
namespace X86
of over 8 bytes in the place of PKRU. -/
open Insn Sem
public import X86.Insn.Simd.VecOperand
public import X86.Insn.Xsave.Area
public import X86.Syntax.System
reset (SDM 1 13.5.11). Any value of an untracked component may be refused. -/
SDM 2A FXRSTOR. -/
state is clear, since tracing is off. -/
when it skips them. -/
with the SSE registers, as in the standard layout. -/
