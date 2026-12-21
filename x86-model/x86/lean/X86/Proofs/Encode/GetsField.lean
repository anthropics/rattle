-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsBase

/-! What the readers of several fields yield. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size} {w : Seen} {T U : Slots}
variable {b : Bool}

def rightSlots (imm : Bool) : Slots := if imm then immSlots else regSlots
def nddSlots : Slots := [.nd, .vvvv, .lock]
def lastSlots (broadcast : Bool) : Slots :=
  rmSlots ++ if broadcast then [.rounding, .static, .broadcast] else [.rounding, .static]
def laneSlots (broadcast : Bool) : Slots := [.reg, .vvvv, .mask, .zeroing] ++ lastSlots broadcast
def vectorSlots (broadcast : Bool) : Slots := .length :: laneSlots broadcast
def formSlots : Slots := [.length, .modrm, .mask, .zeroing]
def shiftSlots : Slots := [.length, .vvvv, .mask, .zeroing] ++ lastSlots true

namespace Undoes

theorem possible {m : DecodeM α} {write R} (h : Undoes w T m write)
    (k : ∀ a, (write a).needs.any Need.never = false → R a (write a)) : Gets w T m R :=
  ⟨fun p a => (h.gets.out p a).mono fun _ _ ⟨_, n, rfl, l, ok, x⟩ =>
    ⟨_, n, k _ (List.any_eq_false.2 fun c m => by
      have := ok.needs c m
      cases c <;> first | exact Bool.false_ne_true | cases this), l, ok, x⟩⟩

theorem modeByte : Undoes w immSlots Field.imm8 fun b => Encode.imm8 (modeByte (Field.modeIn b)) :=
  ⟨.anyByte _ fun _ => rfl⟩

theorem rm : Undoes w rmSlots (Field.rm (sz := sz)) Encode.rm :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
theorem rmSource : Undoes w rmSlots (Field.rmSource (sz := sz)) Encode.rmSource :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
theorem exchanged : Undoes w rmSlots (Decode.exchanged (sz := sz)) Encode.exchanged :=
  ⟨.isRegister (fun _ => rm.gets) (.consume rm.gets) rfl⟩
theorem mmxMem : Undoes w rmSlots Field.mmxMem Encode.mmxMem :=
  ⟨.isRegister (fun r => .map (threeBits r).gets) (.map mem.gets) rfl⟩
theorem regMem16 : Undoes w (sizeSlots ++ rmSlots) Field.regMem16 Encode.regMem16 :=
  ⟨.isRegister (fun r => .step opSize (fun _ => .step (knownGpr r) (fun _ => .pure rfl) rfl) rfl)
    (.map mem.gets) rfl⟩
theorem rmwDest : Undoes w (.lock :: rmSlots) (Field.rmwDest (sz := sz)) Encode.rmwDest :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.step lock (fun _ => .step mem (fun _ => .pure rfl) rfl)
    rfl) rfl⟩
theorem moffs : Undoes w [.addr, .seg, .imm, .immFirst] DecodeM.moffs Encode.moffs :=
  ⟨.widen (.step addressSize (fun s => .step dataSeg
    (fun _ => .step (offset (by cases s <;> decide)) (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
theorem regSource : Undoes w (rightSlots false) (Field.regSource (sz := sz)) Encode.regSource :=
  ⟨.map reg.gets⟩
theorem fullImm : Undoes w (rightSlots true) (Field.fullImm (sz := sz)) Encode.fullImm :=
  ⟨.map imm.gets⟩
theorem byteImm : Undoes w (rightSlots true) (Field.byteImm (sz := sz)) Encode.byteImm :=
  ⟨.map signedImm8.gets⟩
theorem bitIndex : Undoes w (rightSlots true) (Decode.bitIndex (sz := sz)) Encode.bitIndex :=
  ⟨.map (.map (widened (by cases sz <;> decide)).gets)⟩
theorem rowInImm : Undoes w (rightSlots true) Decode.rowInImm Encode.rowInImm :=
  ⟨.map (.map (widened (by decide)).gets)⟩
theorem rmOperands {m write} (h : Undoes w (rightSlots b) m write) :
    Undoes w (seq rmSlots (rightSlots b)) (Field.rmOperands (sz := sz) m)
      (Encode.rmOperands write) := by
  cases b <;> exact ⟨.isRegister
    (fun _ => .step rmReg (fun _ => .step h (fun | .reg _ | .imm _ => .pure rfl) rfl) rfl)
    (.step mem (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl⟩
theorem rmwOperands {m write} (h : Undoes w (rightSlots b) m write) :
    Undoes w (.lock :: seq rmSlots (rightSlots b)) (Field.rmwOperands (sz := sz) m)
      (Encode.rmwOperands write) := by
  cases b <;> exact ⟨.widen (.step (U := [.lock]) (rmOperands h) (fun
    | .reg .. => .widen (.pure rfl) rfl
    | .mem .. => .widen (.step lock (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
theorem ndd {m : DecodeM α} {write} (h : Undoes w T m write)
    (k : widens none T (nddSlots ++ rmSlots)) :
    Undoes w (nddSlots ++ rmSlots) (Field.ndd (sz := sz) m) (Encode.ndd write) :=
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step rm (fun _ => .pure rfl) rfl) rfl)
    rfl) rfl) (.widen (.map h.gets) k)⟩
theorem gprDest : Undoes w [.nd, .vvvv, .reg, .modrm] Field.gprDest Encode.gprDest :=
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step regGpr (fun _ => .pure rfl) rfl)
    rfl) rfl) rfl) (.widen (.map regGpr.gets) rfl)⟩
theorem vecMem : Undoes w (lastSlots false) Field.vecMem Encode.vecMem :=
  ⟨.isRegister (fun _ => .map vecRm.gets) (.map mem.gets) rfl⟩
theorem gprMem : Undoes w (lastSlots false) Field.gprMem Encode.gprMem :=
  ⟨.isRegister (fun _ => vectorGpr.possible fun
    | .reg _, _ | .anyRsp, _ => rfl
    | .mem _, n => nomatch n) (.map mem.gets) rfl⟩
theorem vecSource : Undoes w (lastSlots true) Field.vecSource Encode.vecSource :=
  ⟨.isRegister (fun _ => .map vecRm.gets) (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
theorem floatSource {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots true) (Field.floatSource m) (Encode.floatSource write) :=
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl)
    (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
theorem floatScalar {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots false) (Field.floatScalar m) (Encode.floatScalar write) :=
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) (.map
    mem.gets) rfl⟩
theorem scalarSource {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots false) (Field.scalarSource m) (Encode.scalarSource write) :=
  ⟨.byEncoding (.step vecMem (fun _ => .pure rfl) rfl) (.step vecMem (fun _ => .pure rfl) rfl)
    (.step (floatScalar h) (fun _ => .pure rfl) rfl) rfl⟩
theorem form {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
    Undoes w formSlots (Field.form m) (Encode.form write) :=
  ⟨.byEncoding (.pure rfl) (.step vexLength (fun _ => .pure rfl) rfl) (.step length (fun _ => .step
    ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl) rfl⟩
theorem form_invalid :
    Undoes w formSlots (Field.form (α := α) DecodeM.invalid) (Encode.form Encode.invalid) :=
  form (T := maskSlots) invalid rfl
theorem scalarForm {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
    Undoes w maskSlots (Decode.scalarForm m) (Encode.scalarForm write) :=
  ⟨.byEncoding (.pure rfl) (.pure rfl) (.step ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl⟩
theorem unary {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.unary m) (Encode.unary write) := by
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step vecReg (fun _ => .step h (fun _
    => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem unary_invalid : Undoes w (vectorSlots false)
    (Field.unary (α := α) DecodeM.invalid) (Encode.unary Encode.invalid) :=
  unary invalid
theorem packed {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.packed m) (Encode.packed write) := by
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem
    (fun _ => .pure rfl) rfl) rfl) rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step
    vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl)
    rfl⟩
theorem packed_invalid : Undoes w (vectorSlots false)
    (Field.packed (α := α) DecodeM.invalid) (Encode.packed Encode.invalid) :=
  packed invalid
theorem unmasked : Undoes w (vectorSlots false) Field.unmasked Encode.unmasked :=
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vexLength
    (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) rfl) rfl) (.step length (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step
    vecMem (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem scalar {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
    Undoes w (laneSlots false) (Field.scalar m) (Encode.scalar write) :=
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vecReg
    (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) rfl) (.step
    masking (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl)
    rfl) rfl) rfl) rfl) rfl⟩
theorem scalar_invalid : Undoes w (laneSlots false)
    (Field.scalar (α := α) DecodeM.invalid) (Encode.scalar Encode.invalid) :=
  scalar invalid
theorem maskOperands {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.maskOperands m) (Encode.maskOperands write) := by
  cases b <;> exact ⟨.widen (.step length (fun _ => .step mergeMask (fun _ => .step maskReg (fun _
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem mergeInto {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
    Undoes w (laneSlots false) (Field.mergeInto m) (Encode.mergeInto write) :=
  ⟨.byEncoding (.step vecReg (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) (.step vecReg (fun _
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) (.step pure (fun _ =>
    .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl)
    rfl⟩
theorem orMmx {m : DecodeM α} {write} (h : Undoes w (vectorSlots b) m write) :
    Undoes w (.split :: vectorSlots b) (Field.orMmx m) (Encode.orMmx write) := by
  cases b <;> exact ⟨.ifMmx (.step mmxReg (fun _ => .step mmxMem (fun _ => .pure rfl) rfl) rfl)
