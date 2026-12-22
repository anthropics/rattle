


















      (Encode.rmOperands write) := by
      (Encode.rmwOperands write) := by
      cases c <;> first | exact Bool.false_ne_true | cases this), l, ok, x⟩⟩
      Encode.fromGprRounding z p (.static mode), vecReg x, vvvvVec y, vectorGpr g])) :
      Gets w T (k (.static x)) R) (b : Gets w T (k .mxcsr) R) (e : T.contains .modrm) :
      have := ok.needs c m
      masking k, vecRm x, vecReg y, imm8 (modeByte mode)])) :
      return .imulImm s (← Field.regGpr) (← Field.rm) (← m s.size) (← Field.flagEffect)) R :=
    (.map (.undoes .lock a))) rfl)
    (.map mem.gets) rfl⟩
    (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
    (.pure a) rfl)
    (.step (floatScalar h) (fun _ => .pure rfl) rfl) rfl⟩
    (.step .vecReg (fun _ => .step .vvvvVec (fun _ => .step .vectorGpr (fun _ => .pure (b ..)) rfl)
    (.step mem (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl⟩
    (.widen (.step h (fun _ => .pure rfl) rfl) rfl) rfl⟩
    (a : R (.inPlace (.reg x y)) (nddOperands (.inPlace (.reg x y))))
    (a : ∀ g x v e, R (.imulzu g x v e) (join [nd, regGpr g, rm x, write v, flagEffect e]))
    (a : ∀ l, R (.inPlace (.mem l x y)) (nddOperands (.inPlace (.mem l x y))))
    (a : ∀ r g, R (.movbeLoad s g (.reg (.low r))) (join [regGpr r, rmGpr g]))
    (a : ∀ r x, R (.cfcmovcc c s (.toReg r x)) (join [regGpr r, rm x]))
    (a : ∀ x mode, R (.vcvtps2ph x mode) (join [vecDest x, imm8 (modeByte mode)]))
    (a : ∀ x, Gives w roundSlots (Encode.fromGprRounding z p (.static x)) 0 →
    (a : ∀ z x, R (.fromGpr s z p x) (join [opSize32or64 z, mergeInto gprMem x]))
    (b : ∀ c x, R (.setcc c x) (join [Encode.cond c, rm x])) :
    (b : ∀ g x v e, R (.imulImm .b16 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    (b : ∀ g x v e, R (.imulImm .b32 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    (b : ∀ g x v e, R (.imulImm .b64 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    (b : ∀ g x v e, R (.imulImm s g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    (b : ∀ g, R (.into g (.mem x y)) (nddOperands (.into g (.mem x y)))) :
    (b : ∀ g, R (.into g (.reg x y)) (nddOperands (.into g (.reg x y)))) :
    (b : ∀ k x y mode, R (.vcvtps2phSae k x y mode) (join [sae .sae, encoding .evex, length .v512,
    (b : ∀ r g, R (.cfcmovcc c s (.toReg g (.reg (.low r)))) (join [regGpr r, nf, rmGpr g]))
    (b : ∀ r x, R (.movbeStore s x r) (join [regGpr r, mem x])) :
    (b : ∀ x y, R (.fromMem x y) (join [maskReg x, mem y])) :
    (b : ∀ x, R (.mem x) (Encode.rmSource (sz := sz) (.mem x))) :
    (b : ∀ z mode x y g, R (.fromGprStatic s z p mode x y g) (join [opSize32or64 z,
    (d : ∀ r x, R (.cfcmovcc c s (.toMem x r)) (join [regGpr r, nf, mem x]))
    (e : ∀ r g x, R (.cmovcc c s (.into g r) x) (join [regGpr r, nd, vvvvGpr g, rm x]))
    (Encode.merged Encode.masking Encode.vecReg Encode.vecRm) :=
    (Encode.merged Encode.masking Encode.vecRm Encode.vecReg) :=
    (evex_of (.inr (.inr r.1))) rfl) (.add (.longest r) (.step .masking (fun _ => .step .vecRm (fun
    (f : ∀ r g x, R (.cfcmovcc c s (.select g r x)) (join [regGpr r, nd, nf, vvvvGpr g, rm x])) :
    (Field.merged Field.masking Field.vecReg Field.vecRm)
    (Field.merged Field.masking Field.vecRm Field.vecReg)
    (Field.packed (α := α) DecodeM.invalid) (Encode.packed Encode.invalid) :=
    (Field.scalar (α := α) DecodeM.invalid) (Encode.scalar Encode.invalid) :=
    (Field.unary (α := α) DecodeM.invalid) (Encode.unary Encode.invalid) :=
    (fun _ => .pure rfl) rfl) rfl) rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step
    (fun _ => .step (offset (by cases s <;> decide)) (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
    (fun _ => .step rmReg (fun _ => .step h (fun | .reg _ | .imm _ => .pure rfl) rfl) rfl)
    (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    (fun _ => .step vecRm (fun _ => .step vvvvVec (fun _ => .step vecReg (fun _ => .pure rfl) rfl)
    (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) rfl) (.step
    (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) rfl) (.step
    (k : widens none T (nddSlots ++ rmSlots)) :
    (k : ∀ a, (write a).needs.any Need.never = false → R a (write a)) : Gets w T m R :=
    .pure (a ..)) rfl) (.step .mem (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl
    .pure (a ..)) rfl) rfl) rfl) (.step .cond (fun _ => .step .rm (fun _ => .pure (b ..)) rfl) rfl)
    .pure (b ..)) rfl) rfl) rfl) rfl) rfl
    .step .flagEffect (fun _ => .pure (a ..)) rfl) rfl) rfl) rfl) rfl) rfl) (multiply h b)
    .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl)
    => .pure (a ..)) rfl) (.step .mem (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl
    => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
    => .step (.knownGpr r) (fun _ => .pure (b ..)) rfl) (.step .mem (fun _ => .pure (d ..)) rfl)
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) (.step pure (fun _ =>
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl) rfl⟩
    [Encode.registerPair, e.2] at this) (.ndBit e.1) rfl) rfl) rfl) rfl)
    _ => .pure rfl) rfl) rfl) rfl) (.step (form mergeMask rfl) (fun _ => .step mem (fun _ => .step
    _ => .step .vecReg (fun _ => .step .modeByte (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl) rfl)
    _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) rfl) (.step length (fun _ => .step vvvvVec (fun
    _ => .step vecSource (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
    _ => .step vvvvVec (fun _ => .step vecReg (fun _ => .pure rfl) rfl) rfl) rfl) (.step masking
    first | exact ifRounds (fun r x => a x (.rounding r)) b e | exact ifRounds (fun _ _ => b) b e
    Gets w (.imm :: vectorSlots false) Decode.convertToHalves R :=
    Gets w (.loose :: inRmSlots) (Field.ignoringOperand x) R :=
    Gets w (.loose :: memSlots) (Field.ignoringOperand x) R :=
    Gets w (.reg :: inRmSlots) Decode.gprToMask R :=
    Gets w (.reg :: rmSlots) (Decode.movbeStore s) R :=
    Gets w (.reg :: rmSlots) Decode.intoMask R :=
    Gets w (.w :: laneSlots false) (Decode.convertFromGpr s p) R :=
    Gets w ([.nd, .low, .low16] ++ rmSlots) Decode.setOrSetzu R :=
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (do
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b16) R :=
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b32) R :=
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b64) R :=
    Gets w ([.nd, .vvvv, .loose] ++ inRmSlots) Decode.registerPair R :=
    Gets w ([.reg, .nd, .mask, .vvvv] ++ rmSlots) (Decode.promotedMove c s) R :=
    Gets w immSlots (Decode.farConstant sz) R :=
    Gets w nddSlots (Field.nddOperands (.mem x y)) R :=
    Gets w nddSlots (Field.nddOperands (.reg x y)) R :=
    Gets w rmSlots (Field.rmSource (sz := sz)) R :=
    Gets w T (Decode.fromGprRounding z p >>= k) R := by
    Gets w T (DecodeM.isRegister >>= k) R :=
    have e := Bool.and_eq_true_iff.1 (Bool.and_assoc .. ▸ e); .give (by have := k x y; rwa
    masking (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl)
    masking (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure
    mem.gets) rfl⟩
    rfl
    rfl) (.anyKind (fun _ => .widen (.step .cond (fun _ => .step .rm (fun _ => .pure (b ..)) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem
    rfl) (.step vexLength (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure rfl) rfl)
    rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step vecReg (fun _ => .step h (fun _
    rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step vvvvVec (fun _ => .step
    rfl) rfl) (.widen (.map h.gets) k)⟩
    rfl) rfl) rfl
    rfl) rfl) rfl)
    rfl) rfl) rfl) (.step length (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step
    rfl) rfl) rfl) (.widen (.map regGpr.gets) rfl)⟩
    rfl) rfl) rfl) (.widen (.step .vecDest (fun _ => .step .modeByte (fun _ => .pure (a ..)) rfl)
    rfl) rfl) rfl) rfl) (.widen (.add x (.step .vvvvGpr (fun _ => .step .rm (fun _ => .pure (e ..))
    rfl) rfl) rfl) rfl) (.widen (.step (.mergeInto .gprMem) (fun _ => .pure (a ..)) rfl) rfl) rfl)
    rfl) rfl) rfl) rfl) rfl) rfl⟩
    rfl) rfl) rfl) rfl) rfl⟩
    rfl) rfl) rfl) rfl)) (.ifNf (fun y => .widen (.add y (.map (.isRegister (V := rmSlots) (fun r
    rfl) rfl) rfl) rfl⟩
    rfl) rfl⟩
    rfl)) rfl) rfl) (.widen (.step .rm (fun _ => .pure (a ..)) rfl) rfl))) rfl) rfl
    rfl⟩
    rfl⟩
    Undoes w (.lock :: seq rmSlots (rightSlots b)) (Field.rmwOperands (sz := sz) m)
    Undoes w (.split :: vectorSlots b) (Field.orMmx m) (Encode.orMmx write) := by
    Undoes w (laneSlots false) (Field.mergeInto m) (Encode.mergeInto write) :=
    Undoes w (laneSlots false) (Field.scalar m) (Encode.scalar write) :=
    Undoes w (lastSlots false) (Field.floatScalar m) (Encode.floatScalar write) :=
    Undoes w (lastSlots false) (Field.scalarSource m) (Encode.scalarSource write) :=
    Undoes w (lastSlots true) (Field.floatSource m) (Encode.floatSource write) :=
    Undoes w (nddSlots ++ rmSlots) (Field.ndd (sz := sz) m) (Encode.ndd write) :=
    Undoes w (seq rmSlots (rightSlots b)) (Field.rmOperands (sz := sz) m)
    Undoes w (vectorSlots b) (Field.maskOperands m) (Encode.maskOperands write) := by
    Undoes w (vectorSlots b) (Field.packed m) (Encode.packed write) := by
    Undoes w (vectorSlots b) (Field.unary m) (Encode.unary write) := by
    Undoes w formSlots (Field.form (α := α) DecodeM.invalid) (Encode.form Encode.invalid) :=
    Undoes w formSlots (Field.form m) (Encode.form write) :=
    Undoes w maskSlots (Decode.scalarForm m) (Encode.scalarForm write) :=
    vecMem (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
    vecReg (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
    vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl)
    vecSource (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl) rfl⟩
    y => .widen (.add x (.add y (.step .vvvvGpr (fun _ => .step .rm (fun _ => .pure (f ..)) rfl)
    | .mem .. => .widen (.step lock (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
    | .mem _, n => nomatch n) (.map mem.gets) rfl⟩
    | .reg .. => .widen (.pure rfl) rfl
    | .reg _, _ | .anyRsp, _ => rfl
    ⟨_, n, k _ (List.any_eq_false.2 fun c m => by
    ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl) rfl⟩
  .widen (.step (U := [.nd, .mask, .vvvv] ++ rmSlots) .regGpr (fun _ => .ifNd (fun x => .ifNf (fun
  .widen (.step .maskReg (fun _ => .isRegister (V := rmSlots) (fun _ => .step .maskRm (fun _ =>
  .widen (.step .maskReg (fun _ => .step .checkedGpr (fun _ => .pure (k ..)) rfl) rfl) rfl
  .widen (.step .regGpr (fun _ => .isRegister (V := rmSlots) (fun e => .step (.knownGpr e) (fun _
  .widen (.step .regGpr (fun _ => .step .rm (fun _ => .step h (fun _ => .step .flagEffect (fun _ =>
  .widen (.step .unsigned (fun _ => .step .unsigned (fun _ => .pure (k ..)) rfl) rfl) rfl
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
  cases b <;> exact ⟨.ifMmx (.step mmxReg (fun _ => .step mmxMem (fun _ => .pure rfl) rfl) rfl)
  cases b <;> exact ⟨.isRegister
  cases b <;> exact ⟨.widen (.step (U := [.lock]) (rmOperands h) (fun
  cases b <;> exact ⟨.widen (.step length (fun _ => .step mergeMask (fun _ => .step maskReg (fun _
  cases z <;> cases p <;>
  consume (.widen (.step .vvvvGpr (fun x => .step .rmGpr (fun y => .head fun _ => .require fun e =>
  form (T := maskSlots) invalid rfl
  ifNd (fun _ => multiply h b) (multiply h b)
  ifNd (fun _ => multiply h b) (multiply h b)
  ifNd (fun g => .isRegister (fun r => .add g (.step .cond (fun _ => .step (.knownGpr r) (fun _ =>
  ifNd (fun g => .widen (.add g (.step .regGpr (fun _ => .step .rm (fun _ => .step h (fun _ =>
  ifNd (fun g => .widen (.add g (.step .vvvvGpr (fun _ => .pure (b _)) rfl) rfl) rfl) (.widen
  ifNd (fun g => .widen (.add g (.step .vvvvGpr (fun _ => .pure (b _)) rfl) rfl) rfl) (.widen (.map
  ifRounds (fun r _ => .widen (.add (.rounding (x := .sae) r) (.add (.need (c := .encoding .evex)
  isRegister (fun _ => map (undoes .rmReg a)) (map (undoes .mem b)) rfl
  map (g := fun _ => x) (skipOperand_memory k)
  map (g := fun _ => x) (skipOperand_register k)
  packed invalid
  rmSlots ++ if broadcast then [.rounding, .static, .broadcast] else [.rounding, .static]
  scalar invalid
  step (U := laneSlots false) .opSize32or64 (fun _ => fromGprRounding (fun _ g => .widen (.add g
  unary invalid
  ⟨.anyByte _ fun _ => rfl⟩
  ⟨.byEncoding (.pure rfl) (.pure rfl) (.step ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl⟩
  ⟨.byEncoding (.pure rfl) (.step vexLength (fun _ => .pure rfl) rfl) (.step length (fun _ => .step
  ⟨.byEncoding (.step vecMem (fun _ => .pure rfl) rfl) (.step vecMem (fun _ => .pure rfl) rfl)
  ⟨.byEncoding (.step vecReg (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) (.step vecReg (fun _
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vecReg
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vexLength
  ⟨.byEncoding (.step vecReg (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) (.step vecReg
  ⟨.byEncoding (.step vecRm (fun _ => .pure rfl) rfl) (.step vexLength (fun _ => .step vvvvVec (fun
  ⟨.byEncoding (.step vecRm (fun _ => .step vecReg (fun _ => .pure rfl) rfl) rfl) (.step vecRm (fun
  ⟨.ifMmx (.step mmxRm (fun _ => .pure rfl) rfl) (.byEncoding (.step vecRm (fun _ => .pure rfl)
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step regGpr (fun _ => .pure rfl) rfl)
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step rm (fun _ => .pure rfl) rfl) rfl)
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
  ⟨.isRegister (fun _ => .map rmReg.gets) (.step lock (fun _ => .step mem (fun _ => .pure rfl) rfl)
  ⟨.isRegister (fun _ => .map vecRm.gets) (.map mem.gets) rfl⟩
  ⟨.isRegister (fun _ => .map vecRm.gets) (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
  ⟨.isRegister (fun _ => .step (form masking rfl) (fun _ => .step vecRm (fun _ => .step vecReg (fun
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl)
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) (.map
  ⟨.isRegister (fun _ => rm.gets) (.consume rm.gets) rfl⟩
  ⟨.isRegister (fun _ => vectorGpr.possible fun
  ⟨.isRegister (fun r => .map (threeBits r).gets) (.map mem.gets) rfl⟩
  ⟨.isRegister (fun r => .step opSize (fun _ => .step (knownGpr r) (fun _ => .pure rfl) rfl) rfl)
  ⟨.map (.map (widened (by cases sz <;> decide)).gets)⟩
  ⟨.map (.map (widened (by decide)).gets)⟩
  ⟨.map imm.gets⟩
  ⟨.map reg.gets⟩
  ⟨.map signedImm8.gets⟩
  ⟨.widen (.step addressSize (fun s => .step dataSeg
  ⟨fun p a => (h.gets.out p a).mono fun _ _ ⟨_, n, rfl, l, ok, x⟩ =>
  ⟨fun p a => .bind (.map (.peek (a.modrm e) ((h _).out p a)))⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What the readers of several fields yield. -/
@[expose] public section
def formSlots : Slots := [.length, .modrm, .mask, .zeroing]
def laneSlots (broadcast : Bool) : Slots := [.reg, .vvvv, .mask, .zeroing] ++ lastSlots broadcast
def lastSlots (broadcast : Bool) : Slots :=
def nddSlots : Slots := [.nd, .vvvv, .lock]
def rightSlots (imm : Bool) : Slots := if imm then immSlots else regSlots
def shiftSlots : Slots := [.length, .vvvv, .mask, .zeroing] ++ lastSlots true
def vectorSlots (broadcast : Bool) : Slots := .length :: laneSlots broadcast
end
end Gets
end Undoes
end X86.Encode
module
namespace Gets
namespace Undoes
namespace X86.Encode
open Insn Decode
public import X86.Proofs.Encode.GetsBase
section
theorem anyKind {k : Bool → DecodeM α} {R} (h : ∀ b, Gets w T (k b) R) (e : T.contains .modrm) :
theorem bitIndex : Undoes w (rightSlots true) (Decode.bitIndex (sz := sz)) Encode.bitIndex :=
theorem byteImm : Undoes w (rightSlots true) (Field.byteImm (sz := sz)) Encode.byteImm :=
theorem convertFromGpr {s p R}
theorem convertToHalves {R}
theorem exchanged : Undoes w rmSlots (Decode.exchanged (sz := sz)) Encode.exchanged :=
theorem farConstant {R} (k : ∀ s x, R (.imm s x) (Encode.farConstant (.imm s x))) :
theorem floatScalar {m write} (h : Undoes w roundSlots m write) :
theorem floatSource {m write} (h : Undoes w roundSlots m write) :
theorem form {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
theorem form_invalid :
theorem fromGprRounding {z p} {k : Rounding → DecodeM α} {R}
theorem fullImm : Undoes w (rightSlots true) (Field.fullImm (sz := sz)) Encode.fullImm :=
theorem gprDest : Undoes w [.nd, .vvvv, .reg, .modrm] Field.gprDest Encode.gprDest :=
theorem gprMem : Undoes w (lastSlots false) Field.gprMem Encode.gprMem :=
theorem gprToMask {R} (k : ∀ x g, R (.fromGpr x g) (join [maskReg x, rmGpr g])) :
theorem ignoringOperand_memory {x : α} {R} (k : R x anyMemory) :
theorem ignoringOperand_register {x : α} {R} (k : R x anyRegister) :
theorem intoMask {R} (a : ∀ x y, R (.copy x y) (join [maskReg x, maskRm y]))
theorem maskOperands {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
theorem merged_load : Undoes w ([.reg, .vvvv, .mask, .zeroing] ++ inRmSlots)
theorem merged_store : Undoes w ([.reg, .vvvv, .mask, .zeroing] ++ inRmSlots)
theorem mergeInto {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
theorem mmxMem : Undoes w rmSlots Field.mmxMem Encode.mmxMem :=
theorem modeByte : Undoes w immSlots Field.imm8 fun b => Encode.imm8 (modeByte (Field.modeIn b)) :=
theorem moffs : Undoes w [.addr, .seg, .imm, .immFirst] DecodeM.moffs Encode.moffs :=
theorem movbeStore {s R}
theorem multiply {s : Size16Up} {write} (h : Undoes w immSlots (m s.size) write)
theorem multiplyBy_b16 {write} (h : Undoes w immSlots (m .b16) write)
theorem multiplyBy_b32 {write} (h : Undoes w immSlots (m .b32) write)
theorem multiplyBy_b64 {write} (h : Undoes w immSlots (m .b64) write)
theorem ndd {m : DecodeM α} {write} (h : Undoes w T m write)
theorem nddOperands_mem {x} {y : RegImm sz} {R}
theorem nddOperands_reg {x : Reg sz} {y R}
theorem orMmx {m : DecodeM α} {write} (h : Undoes w (vectorSlots b) m write) :
theorem packed {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
theorem packed_invalid : Undoes w (vectorSlots false)
theorem possible {m : DecodeM α} {write R} (h : Undoes w T m write)
theorem promotedMove {c s R}
theorem registerPair {R} (k : ∀ a b, R (a, b) (Encode.registerPair a b)) :
theorem regMem16 : Undoes w (sizeSlots ++ rmSlots) Field.regMem16 Encode.regMem16 :=
theorem regSource : Undoes w (rightSlots false) (Field.regSource (sz := sz)) Encode.regSource :=
theorem rm : Undoes w rmSlots (Field.rm (sz := sz)) Encode.rm :=
theorem rmOperands {m write} (h : Undoes w (rightSlots b) m write) :
theorem rmSource : Undoes w rmSlots (Field.rmSource (sz := sz)) Encode.rmSource :=
theorem rmSource {R} (a : ∀ r, R (.reg r) (Encode.rmSource (.reg r)))
theorem rmwDest : Undoes w (.lock :: rmSlots) (Field.rmwDest (sz := sz)) Encode.rmwDest :=
theorem rmwOperands {m write} (h : Undoes w (rightSlots b) m write) :
theorem rowInImm : Undoes w (rightSlots true) Decode.rowInImm Encode.rowInImm :=
theorem scalar {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
theorem scalar_invalid : Undoes w (laneSlots false)
theorem scalarForm {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
theorem scalarSource {m write} (h : Undoes w roundSlots m write) :
theorem setOrSetzu {R} (a : ∀ c g, R (.setzucc c g) (join [nd, Encode.cond c, rmGpr g]))
theorem shifted : Undoes w (.split :: shiftSlots) Decode.shifted Encode.shifted :=
theorem shiftedUnmasked : Undoes w shiftSlots Decode.shiftedUnmasked Encode.shiftedUnmasked :=
theorem unary {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
theorem unary_invalid : Undoes w (vectorSlots false)
theorem unmasked : Undoes w (vectorSlots false) Field.unmasked Encode.unmasked :=
theorem vecDest : Undoes w (vectorSlots false) Field.vecDest Encode.vecDest :=
theorem vecMem : Undoes w (lastSlots false) Field.vecMem Encode.vecMem :=
theorem vecSource : Undoes w (lastSlots true) Field.vecSource Encode.vecSource :=
variable {b : Bool}
variable {m : (sz : Size) → DecodeM (Bits sz.bits)} {R : Arithmetic → Operands → Prop}
variable {α β : Type} {sz : Size} {w : Seen} {T U : Slots}
