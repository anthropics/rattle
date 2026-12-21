-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Insn.Xsave.Area
public import X86.Syntax.System

/-! Managing x87 and vector state. SDM 1 10.5 and 13.6 to 13.12, APM 2 11.4.4 and 11.5. -/

@[expose] public section
namespace X86
open Insn Sem

/-- Forget the components that are no longer as the restore left them. AMD does not count MXCSR
with the SSE registers, as in the standard layout. -/
def XrstorInfo.unmodified (view : XsaveView) (r : Regs) (last : XrstorInfo) : XrstorInfo :=
  let format :=
    if view.cpu.hasQuirk .mxcsrSavedApart then .standard else XsaveFormat.ofBits last.xcompBv
  let same := fun (mode : Mode) =>
    XsaveComponent.agrees { view with format := format, mode := mode } r
      (r.withXsaveState last.result)
  let kept := fun (mode : Mode) (set : Bits 64) =>
    XsaveComponent.toBits ((XsaveComponent.among set).filter (same mode))
  let narrow := kept .compat32 (last.components >>> 32)
  { last with components := kept view.mode last.components ||| narrow <<< 32 }

/-- Without CR4.OSFXSR, a later save may miss that FXRSTOR loaded MXCSR with 1F80H.
SDM 2A FXRSTOR. -/
def XrstorInfo.afterFxrstor (r : Regs) (last : XrstorInfo) : XrstorInfo :=
  if r.cr4.osfxsr || r.mxcsr.toBits != Mxcsr.initial.toBits then last
  else { last with result.mxcsr := r.mxcsr }

namespace Insn

/-- The fields of FXSAVE and FXRSTOR. Without CR4.OSFXSR the SSE registers, MXCSR or both may be
left out, and EFER.FFXSR leaves out the registers in a 64-bit kernel. -/
def legacyFields (pointers : Size32Up) (a : Address) : Sem (List XsaveField) := do
  let r ← regs
  requireAreaAligned a 16
  let view ← areaView pointers .standard
  let fast := r.efer.ffxsr && r.in64BitMode && r.cpl == ring0
  let wide := !fast && (r.cr4.osfxsr || (← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr)))
  let registers := if wide then [XsaveComponent.x87, .sse] else [.x87]
  let controls :=
    if ← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr) then [] else [XsaveComponent.sse]
  pure (registers.flatMap (XsaveComponent.fields view) ++ view.looseFields controls)

def touchLegacy (a : Address) (kind : AccessKind) : Sem Unit :=
  touchSmallArea a kind headerStart [(headerStart - 1, 1), (0, 1)]

/-- MXCSR, and perhaps what lies before it, is checked before the rest unless `mxcsrCheckFree`. -/
def execFxrstor (pointers : Size32Up) (a : Address) : Sem Unit := do
  let fields ← legacyFields pointers a
  let probe := do
    touchLegacy a .read
    -- The tags may be read before MXCSR.
    maybe (void (locatePart a 4 4 .read))
    let upwards ← showsIf .accessesReorder (← quirk .areaProbedUpwards)
    let early := fun (k : Nat) => k == mxcsrStart || (upwards && k <ᵇ mxcsrStart)
    unlessShown .mxcsrCheckFree
      (Sem.forM (fun c => when (early c.offset) (void (c.load a))) fields)
  restoreFields false probe (loadedFrom a fields)
  modifyRegs fun r => { r with xrstorInfo := r.xrstorInfo.map (XrstorInfo.afterFxrstor r) }

/-- The choice under which an area is checked in any order. -/
def areaDoubt (supervisor : Bool) : Choice :=
  if supervisor then .supervisorAreaChecksFree else .areaChecksFree

/-- The components the instruction may act on. -/
def enabledComponents (supervisor : Bool) (a : Address) : Sem (Bits 64) := do
  let r ← regs
  when supervisor requireCpl0
  requireAreaAligned a 64
  pure (if supervisor then r.xcr0.toBits ||| r.xss else r.xcr0.toBits)

/-- Those selected by EDX:EAX. Components that no manual describes are not modelled, such as one
of over 8 bytes in the place of PKRU. -/
def requestedComponents (enabled : Bits 64) : Sem (Bits 64) := do
  let requested := enabled &&& (← readEdxEax)
  stuckUnless (XsaveComponent.toBits (XsaveComponent.among requested) == requested)
  stuckUnless (!requested.bit 9 || (← cpu).componentSize 9 ≤ᵇ 8)
  pure requested

/-- A component in its initial state may be reported as in use. -/
def inUse (view : XsaveView) (ks : List XsaveComponent) : Sem (List XsaveComponent) := do
  let r ← savedRegs
  dropAny (XsaveComponent.agrees view r r.xsaveInitial) ks

def areaAddress (a : Address) : Sem (Bits 64) := do
  pure (Segmentation.untag (← regs) (← linearStart a))

/-- A component may be skipped if the last restore was from this area and still lists it. -/
def modifiedSince (view : XsaveView) (a : Address) (ks : List XsaveComponent) :
    Option XrstorInfo → Sem (List XsaveComponent)
  | none => pure ks
  | some last => do
    let same := last.cpl == (← regs).cpl && last.inGuest == (← regs).virt.inGuest &&
      last.address == (← areaAddress a) && last.xcompBv == view.format.toBits
    let listed := if view.mode.is64Bit then last.components else last.components >>> 32
    dropAny (fun k => same && k.isIn listed) ks

def SaveOp.format (requested : Bits 64) : SaveOp → XsaveFormat
  | .xsave | .xsaveopt => .standard
  | .xsavec | .xsaves => .compacted requested

def SaveOp.written (view : XsaveView) (a : Address) (requested used : List XsaveComponent) :
    SaveOp → Sem (List XsaveComponent)
  | .xsave => pure requested
  | .xsavec => pure used
  | .xsaveopt | .xsaves => do modifiedSince view a used (← regs).xrstorInfo

/-- MXCSR is stored apart from the SSE registers in the standard layout, and by AMD's XSAVES
when it skips them. -/
def SaveOp.looseFields (view : XsaveView) (requested skipped : List XsaveComponent) :
    SaveOp → List XsaveField
  | .xsaves =>
    if view.cpu.hasQuirk .mxcsrSavedApart && skipped.contains .sse then [.mxcsr view.cpu] else []
  | .xsave | .xsaveopt | .xsavec => view.looseFields requested

/-- The first word of a standard header may be checked for reading before it is written. -/
def headerWrites (a : Address) (requested used : Bits 64) : XsaveFormat → Sem (List AreaWrite)
  | .standard => pure [
    ⟨headerStart, 0, fun _ => do
      when (← usually .areaChecksFree (← quirk .areaProbedUpwards)) do
        whenShown .partialStoreOnFault (void (locatePart a headerStart 8 .read))⟩,
    ⟨headerStart, 8, fun loc => do
      let again := do loadAs .bytewise 64 (← locatePart a headerStart 8 .read)
      let old ← if ← shows .partialStoreOnFault then again else loadAs .bytewise 64 loc
      storeAs .bytewise .plain loc ((old &&& ~~~requested) ||| used)⟩]
  | .compacted present => do
    let format := (XsaveFormat.compacted present).toBits
    pure ((← valueWrites headerStart 8 (Bits.zext 512 used))
      ++ (← valueWrites (headerStart + 8) 8 (Bits.zext 512 format)))

/-- Any values for the first word of an untracked component and some of the others. Bit 0 of trace
state is clear, since tracing is off. -/
def XsaveComponent.anyWrites (view : XsaveView) (k : XsaveComponent) : Sem (List AreaWrite) :=
  let start := k.start view
  dropAny (·.offset != start) ((List.range (view.cpu.componentSize k.number / 8)).map fun i =>
    ⟨start + 8 * i, 8, fun loc => do
      let x ← anyBits 64
      storeAs .bytewise .plain loc (if k == .pt && i == 0 then x.setBit 0 false else x)⟩)

def movesMxcsr (compacted : Bool) (set : Bits 64) : Bool :=
  XsaveComponent.sse.isIn set || (!compacted && XsaveComponent.avx.isIn set)

/-- The first byte that these components use, up to the header. -/
def firstUsed (used : Bits 64) (format : XsaveFormat) : Nat :=
  if XsaveComponent.x87.isIn used then 0
  else if movesMxcsr format.isCompacted used then mxcsrStart else headerStart

/-- The end that a save checks. Only XSAVE counts tile data that XFD disables. -/
def SaveOp.probedEnd (view : XsaveView) (requested live : Bits 64) : SaveOp → Nat
  | .xsave => view.extent requested
  | .xsaveopt => if live == requested then view.extent live else XsaveComponent.tiledata.start view
  | .xsavec | .xsaves => view.extent live
