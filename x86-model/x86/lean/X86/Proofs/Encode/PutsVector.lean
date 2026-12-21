
















































        .done) k₃
        Encode.vecRm dst, Encode.vecReg src, Encode.imm8 (modeByte r)]) :=
        Encode.vecRm dst, Encode.vecReg src, Encode.imm8 (modeByte r)]) := by
        Encode.vvvvVec left, Encode.vectorGpr src]) :=
      (.fromGpr g s p x) (join [Encode.opSize32or64 s, Encode.mergeInto Encode.gprMem x]) :=
      (.fromGprStatic g s p r dst left src)
      (.vcvtps2ph (.reg (.evex .v128 k) dst src) r) _ :=
      (.vcvtps2phSae k dst src r)
      (join [Encode.opSize32or64 s, Encode.fromGprRounding s p (.static r), Encode.vecReg dst,
      (join [Encode.sae .sae, Encode.encoding .evex, Encode.length .v512, Encode.masking k,
      (join [Encode.sae .sae, Encode.encoding .evex, Encode.length .v512, Encode.masking k,
      (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) :=
      (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) := by
      (last x).next .done) k₃
      (last x).next x fun _ => .done) k₃
      .done) k₂
      .done) k₂
      join [Encode.vecDest (shortened x), Encode.imm8 (modeByte r)] := by
      Puts.vecMem.still rfl fun _ => .done) k₂
      Puts.vecReg.still rfl fun _ => Puts.vvvvVec.still rfl fun _ => (last x).next x fun _ =>
      Puts.vvvvVec.still rfl fun _ => (last x).next x fun _ => .done) k₃
      Steps.to (maskReg.next <| onlyGpr.next .done) (by rfl)
      vecReg.next .done) (by rfl)
      vecReg.next .done) (by rfl)
      vecSource.next .done) (by rfl))
    (do return g (Field.modeIn (← Field.imm8))) (g r) (join [Encode.imm8 (modeByte r)]) :=
    (dst : ∀ a, Puts D d a (wd a)) (src : ∀ a, Puts S s a (ws a))
    (join [Encode.maskReg dst, Encode.maskRm src]) :=
    (join [Encode.maskReg dst, Encode.mem src]) := Steps.to (maskReg.next orMem.last.one) (by rfl)
    (join [Encode.maskReg dst, Encode.rmGpr src]) :=
    (k : fit (some .legacy) [regSlots, rmSlots] (.split :: T)) :
    (k : fit none [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    (k : fit none [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    (k₁ : fit (some .legacy) [D, S] (.vvvv :: T ++ D ++ S))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (packedSlots T))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (packedSlots T))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (scalarSlots T))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (scalarSlots T))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (unarySlots T))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (unarySlots T))
    (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
    (k₁ : fitReg [T, inRmSlots] (T ++ sourceSlots))
    (k₁ : fitReg [T, inRmSlots] (T ++ sourceSlots))
    (k₂ : fit (some .vex) [[.length], regSlots, [.vvvv], rmSlots] (packedSlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, [.vvvv], rmSlots] (packedSlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, rmSlots] (unarySlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, rmSlots] (unarySlots T))
    (k₂ : fit (some .vex) [[.length]] (.length :: T))
    (k₂ : fit (some .vex) [] T) (k₃ : fit (some .evex) [T] T) :
    (k₂ : fit (some .vex) [D, [.vvvv], S] (.vvvv :: T ++ D ++ S))
    (k₂ : fit (some .vex) [regSlots, [.vvvv], rmSlots] (scalarSlots T))
    (k₂ : fit (some .vex) [regSlots, [.vvvv], rmSlots] (scalarSlots T))
    (k₂ : fitMem [.broadcast :: memSlots] (T ++ sourceSlots)) :
    (k₂ : fitMem [.broadcast :: memSlots] (T ++ sourceSlots)) :
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) (k₃ : fit (some .legacy) [rmSlots] (T ++ rmSlots))
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) :
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) :
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, T] (unarySlots T)) :
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, T] (unarySlots T)) :
    (k₃ : fit (some .evex) [[.length], T] (.length :: T)) :
    (k₃ : fit (some .evex) [maskSlots, regSlots, [.vvvv], T] (scalarSlots T)) :
    (k₃ : fit (some .evex) [maskSlots, regSlots, [.vvvv], T] (scalarSlots T)) :
    (k₃ : fit (some .evex) [T, D, [.vvvv], S] (.vvvv :: T ++ D ++ S)) :
    (k₄ : fit (some .vex) [rmSlots] (T ++ rmSlots))
    (k₅ : fit (some .evex) [T ++ rmSlots] (T ++ rmSlots)) :
    (mergeInto fun _ => gprMem).next .done) (by rfl)
    Decode.shifted x (Encode.shifted x)
    masking.next <| vecRm.next <| vecReg.next mode) (by rfl)
    notMmx (Steps.evex (length.next <| masking.next <| vvvvVec.next <|
    Puts (.length :: .vvvv :: sourceSlots) Decode.shiftedUnmasked x (Encode.shiftedUnmasked x)
    Puts (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
    Puts (.rounding :: .imm :: unarySlots rmSlots) Decode.convertToHalves (.vcvtps2ph x r)
    Puts (.vvvv :: regSlots ++ rmSlots) (Field.mergeInto m) x (Encode.mergeInto w x) :=
    Puts (.w :: .rounding :: .static :: .reg :: .vvvv :: inRmSlots) (Decode.convertFromGpr g p)
    Puts (.w :: .rounding :: .static :: .reg :: .vvvv :: rmSlots) (Decode.convertFromGpr g p)
    Puts (packedSlots rmSlots) (Field.packed DecodeM.invalid) x (Encode.packed Encode.invalid x) :=
    Puts (packedSlots T) (Field.maskOperands m) x (Encode.maskOperands w x) :=
    Puts (scalarSlots rmSlots) (Field.scalar DecodeM.invalid) x (Encode.scalar Encode.invalid x) :=
    Puts (unarySlots inRmSlots) Field.vecDest (.reg f dst src) (Encode.vecDest (.reg f dst src)) :=
    Puts (unarySlots rmSlots) (Field.unary DecodeM.invalid) x (Encode.unary Encode.invalid x) :=
    Puts [.length] (Field.form DecodeM.invalid) x (Encode.form Encode.invalid x) :=
    Puts [.rounding, .static] (Decode.fromGprRounding s p) .mxcsr blank
    Puts [.rounding, .static] (Decode.fromGprRounding s p) r (Encode.fromGprRounding s p r)
    Puts.maskReg.still rfl fun _ =>
    Puts.vecMem.still rfl fun _ =>
    Puts.vecMem.still rfl fun _ =>
    Puts.vecReg.still rfl fun _ =>
    Puts.vvvvVec.still rfl fun _ =>
    Puts.vvvvVec.still rfl fun _ => (last _).next x.right fun _ => .done) k
    rcases x with ⟨_ | _ | ⟨_, _ | _ | _⟩⟩ | ⟨_ | _ | _, ⟨_, _, _, _ | _ | _⟩⟩ <;> rfl
    Steps (T :: Ts) m a (o.merge o') := h.next (k := fun _ => m) r
    Steps.evex ((mask k).next <| (dst a).next <| vvvvVec.next <| (src b).next .done) k₃
    Steps.evex (length.next <| masking.next <| vecReg.next <| (last x).next .done) k₃
    Steps.evex (length.next <| masking.next <| vecReg.next <| vvvvVec.next <|
    Steps.evex (masking.next <| vecReg.next <| vvvvVec.next <| (last x).next .done) k₃
    Steps.ifMem ((form (fun _ => mergeMask) rfl rfl rfl).next <| mem.next <|
    Steps.ifReg ((form (fun _ => masking) rfl rfl rfl).next <| vecRm.next <|
    Steps.to ((Puts.sae (r := .mxcsr)).over <| Puts.registerDest.next Puts.mode) (by rfl)
    Twin (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
    Twin (.rounding :: .imm :: unarySlots rmSlots) Decode.convertToHalves
    Twin (packedSlots T) (Field.maskOperands m) (Encode.maskOperands w x) :=
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
    vecMem.next .done) (by rfl)
    vecMem.next .done) (by rfl)
    vecReg.next .done) (by rfl)
    vectorGpr.next .done) (by rfl)
    {x : _} → Puts (.length :: .reg :: .vvvv :: rmSlots) Field.unmasked x (Encode.unmasked x)
    {x : _} → Puts (.length :: T) (Field.form m) x (Encode.form w x)
    {x : _} → Puts (.split :: T) (Field.orMmx m) x (Encode.orMmx w x)
    {x : _} → Puts (.vvvv :: T ++ D ++ S) (Field.merged m d s) x (Encode.merged w wd ws x)
    {x : _} → Puts (packedSlots T) (Field.packed m) x (Encode.packed w x)
    {x : _} → Puts (scalarSlots T) (Field.scalar m) x (Encode.scalar w x)
    {x : _} → Puts (T ++ rmSlots) (Field.floatScalar m) x (Encode.floatScalar w x)
    {x : _} → Puts (T ++ rmSlots) (Field.scalarSource m) x (Encode.scalarSource w x)
    {x : _} → Puts (T ++ sourceSlots) (Field.floatSource m) x (Encode.floatSource w x)
    {x : _} → Puts (unarySlots T) (Field.unary m) x (Encode.unary w x)
    {x : _} → Puts T (Decode.scalarForm m) x (Encode.scalarForm w x)
    {x : _} → Twin (packedSlots T) (Field.packed m) (Encode.packed w x)
    {x : _} → Twin (scalarSlots T) (Field.scalar m) (Encode.scalar w x)
    {x : _} → Twin (T ++ rmSlots) (Field.floatScalar m) (Encode.floatScalar w x)
    {x : _} → Twin (T ++ sourceSlots) (Field.floatSource m) (Encode.floatSource w x)
    {x : _} → Twin (unarySlots T) (Field.unary m) (Encode.unary w x)
  (mergeMask (k := some k)).bind (k := orInvalid) (pure rfl) rfl
  cases k <;> exact .other this
  exact .other (this ▸ Puts.convertToHalves_plain)
  form (fun _ => impossible rfl) rfl rfl rfl
  form (fun _ => pure rfl) rfl rfl rfl
  have : Puts (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
  have : relax (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) =
  imm8.next ⟨fun _ => pure (congrArg g (modeIn_modeByte r))⟩
  merged (T := []) (fun _ => pure rfl) (fun _ => vecReg) last rfl rfl rfl
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ _ => .pure
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ _ => .pure
  packed (fun _ => impossible rfl) rfl rfl rfl
  scalar (fun _ => impossible rfl) rfl rfl rfl
  Steps.ifReg ((form (fun _ => masking) rfl rfl rfl).next <| vecRm.next <|
  Steps.to ((sae (r := .mxcsr)).over <| vecDest.next mode) (by rfl)
  Steps.to (length.next <| mergeMask.next <| maskReg.next <| vvvvVec.next <| (last _).next .done) k
  Steps.to (maskReg.next (orReg maskRm.map).last.one) (by rfl)
  Steps.to (opSize32or64.next <| fromGprRounding.next <| vecReg.next <| vvvvVec.next <|
  Steps.to (opSize32or64.next <| fromGprRounding_none.over <|
  Steps.to (sae.next <| unreadEncoding.unread <| unreadLength.unread <|
  Twins.to (length.next .v128 fun _ => Puts.mergeMask.still rfl fun _ =>
  unary (fun _ => impossible rfl) rfl rfl rfl
  | .b32, .double => ignoredEr.widen rfl
  | .b32, .double => ignoredEr.widen rfl
  | .b32, .half | .b32, .single | .b64, _ => er
  | .b32, .half | .b32, .single | .b64, _ => er
  | .broadcast _ => (same .lane rfl).one.ifMem k₂
  | .broadcast _ => lane.one.ifMem k₂
  | .broadcast _ => lane.one.ifMem rfl
  | .evex .. =>
  | .evex .. => Steps.evex (length.next <| vecReg.next <| vvvvVec.next <|
  | .evex _ .none .. => Steps.evex (length.next <| vvvvVec.next <| vecSource.next .done) (by rfl)
  | .evex _ => Steps.evex ((floatScalar last k₁ k₂).next .done) k₅
  | .evex _ _ _ _ x =>
  | .evex _ _ _ _ x => Twins.evex (length.next .v128 fun _ => Puts.masking.still rfl fun _ =>
  | .evex _ _ _ x =>
  | .evex _ _ _ x =>
  | .evex _ _ _ x => Twins.evex (length.next .v128 fun _ => Puts.masking.still rfl fun _ =>
  | .evex _ _ _ x => Twins.evex (Puts.masking.still rfl fun _ => Puts.vecReg.still rfl fun _ =>
  | .evex _ k => .evex .v128 k
  | .evex _ k => Steps.evex (length.next <| (last k).next .done) k₃
  | .evex k => Steps.evex ((last k).next .done) k₃
  | .evex k a _ b =>
  | .legacy .. =>
  | .legacy .. =>
  | .legacy .. =>
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) (by rfl)
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .legacy => .legacy
  | .legacy => Steps.done.legacy k₁
  | .legacy => Steps.done.legacy k₁
  | .legacy _ => notMmx (Steps.legacy (vecRm.next .done) (by rfl))
  | .legacy _ => Steps.legacy (vecMem.next .done) k₃
  | .legacy _ => Steps.legacy (vecRm.next .done) (by rfl)
  | .legacy a b => Steps.legacy ((dst a).next <| (src b).next .done) k₁
  | .masked | .sae | .static _ => impossible rfl
  | .mem .. =>
  | .mem _ => (same .whole rfl).one.ifMem k₂
  | .mem _ => (same Puts.mem.map rfl).one.ifMem k₂
  | .mem _ => mem.map.one.ifMem k₂
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => whole.one.ifMem k₂
  | .mem _ => whole.one.ifMem rfl
  | .mem f dst src => .mem (shortForm f) dst src
  | .mmx .. => Steps.mmx (mmxReg.next <| mmxMem.next .done) k
  | .mmx _ => Steps.mmx (mmxRm.next .done) (by rfl)
  | .mmx _ | .evex _ (.merge _) .. | .evex _ (.zero _) .. => impossible rfl
  | .mxcsr => pure rfl
  | .reg .. =>
  | .reg _ => rmBits.map.one.ifReg rfl
  | .reg _ => vecRm.map.one.ifReg rfl
  | .reg _ => vecRm.map.one.ifReg rfl
  | .reg f dst src => .reg (shortForm f) dst src
  | .reg r _ => Steps.ifReg ((last r).next <| vecRm.next .done) k₁
  | .reg r _ => Steps.ifReg ((last r).next <| vecRm.next .done) k₁
  | .reg r _ => Twins.ifReg ((last r).next r fun _ => Puts.vecRm.still rfl fun _ => .done) k₁
  | .reg r _ => Twins.ifReg ((last r).next r fun _ => Puts.vecRm.still rfl fun _ => .done) k₁
  | .vec x => (last x).map.last.notMmx
  | .vex .. => notMmx (Steps.vex (vexLength.next <| vvvvVec.next <| vecRm.next .done) (by rfl))
  | .vex .. => Steps.vex (vecReg.next <| vvvvVec.next <| vecMem.next .done) k₂
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vecMem.next .done) k₂
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vvvvVec.next <|
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vvvvVec.next <| vecMem.next .done) k₂
  | .vex .. => Steps.vex (vexLength.next <| vvvvVec.next <| vecRm.next .done) (by rfl)
  | .vex .. => Twins.vex (Puts.vecReg.still rfl fun _ => Puts.vvvvVec.still rfl fun _ =>
  | .vex .. => Twins.vex (vexLength.next .v128 fun _ => Puts.vecReg.still rfl fun _ =>
  | .vex .. => Twins.vex (vexLength.next .v128 fun _ => Puts.vecReg.still rfl fun _ =>
  | .vex => Steps.done.vex k₂
  | .vex _ => .vex .v128
  | .vex _ => Steps.vex (vecMem.next .done) k₄
  | .vex _ => Steps.vex (vexLength.next .done) k₂
  | .vex a _ b => Steps.vex ((dst a).next <| vvvvVec.next <| (src b).next .done) k₂
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers of vector operands, built from the rules. -/
@[expose] public section
abbrev packedSlots (T : Slots) : Slots := .length :: scalarSlots T
abbrev scalarSlots (T : Slots) : Slots := .mask :: .zeroing :: .reg :: .vvvv :: T
abbrev sourceSlots : Slots := .broadcast :: rmSlots
abbrev unarySlots (T : Slots) : Slots := .length :: .mask :: .zeroing :: .reg :: T
def shortened : VecDest → VecDest
def shortForm : VecForm α → VecForm α
end Puts
end Twin
end X86.Encode
module
namespace Puts
namespace Twin
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.PutsGeneral
theorem convertFromGpr_plain {g p s x} :
theorem convertFromGpr_static {g p s r dst left src} :
theorem convertToHalves_plain {x r} :
theorem convertToHalves_plain {x r} :
theorem convertToHalves_sae {k dst src r} :
theorem convertToHalves_sae {k dst src r} :
theorem floatScalar {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
theorem floatScalar {m w} (last : ∀ a, Twin T m (w a)) (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
theorem floatSource {m w} (last : ∀ a, Puts T m a (w a))
theorem floatSource {m w} (last : ∀ a, Twin T m (w a))
theorem form (last : ∀ a, Puts T m a (w a)) (k₁ : fit (some .legacy) [] (.length :: T))
theorem form_invalid {x : VecForm α} :
theorem form_nothing {x} : Puts [.length] (Field.form (Pure.pure ())) x (Encode.form nothing x) :=
theorem fromGprRounding {r} : {s p : _} →
theorem fromGprRounding_none : {s p : _} →
theorem gprToMask {dst src} : Puts (.reg :: inRmSlots) Decode.gprToMask (.fromGpr dst src)
theorem intoMask_copy {dst src} : Puts (.reg :: inRmSlots) Decode.intoMask (.copy dst src)
theorem intoMask_mem {dst src} : Puts (.reg :: memSlots) Decode.intoMask (.fromMem dst src)
theorem maskOperands {x} (last : ∀ a, Puts T m a (w a))
theorem maskOperands {x} (last : ∀ a, Twin T m (w a))
theorem maskReg {v} : Puts regSlots Field.maskReg v (Encode.maskReg v) := maskOrTileReg.map
theorem merged {d wd} {s : DecodeM β} {ws} (mask : ∀ a, Puts T m a (w a))
theorem mergeInto {x} (last : ∀ a, Puts rmSlots m a (w a)) :
theorem mmxMem : {x : _} → Puts rmSlots Field.mmxMem x (Encode.mmxMem x)
theorem mmxReg {v} : Puts regSlots Field.mmxReg v (Encode.mmxReg v) := regBits.map
theorem mode {g : Option RoundMode → α} {r} : Steps [immSlots]
theorem neededMask {k} : Puts maskSlots Decode.neededMask k (Encode.neededMask k) :=
theorem noEr : {r : _} → Puts [] Field.noEr r (Encode.noEr r)
theorem orMmx (last : ∀ a, Puts T m a (w a))
theorem packed (last : ∀ a, Puts T m a (w a))
theorem packed (last : ∀ a, Twin T m (w a))
theorem packed_invalid {x : Packed α} :
theorem registerDest {f dst src} :
theorem scalar (last : ∀ a, Puts T m a (w a))
theorem scalar (last : ∀ a, Twin T m (w a))
theorem scalar_invalid {x : Scalar α} :
theorem scalarForm (last : ∀ a, Puts T m a (w a)) (k₁ : fit (some .legacy) [] T)
theorem scalarSource {m w} (last : ∀ a, Puts T m a (w a))
theorem shifted : {x : _} → Puts (.split :: .length :: .mask :: .zeroing :: .vvvv :: sourceSlots)
theorem shiftedUnmasked : {x : _} →
theorem tileReg {v} : Puts regSlots Decode.tileReg v (Encode.tileReg v) := maskOrTileReg.map
theorem unary (last : ∀ a, Puts T m a (w a))
theorem unary (last : ∀ a, Twin T m (w a))
theorem unary_invalid {x : Unary α} :
theorem unmasked :
theorem unread {Ts o'} {m : DecodeM α} {a} (h : Puts T (Pure.pure ()) () o) (r : Steps Ts m a o') :
theorem unreadEncoding {e} : Puts [] (Pure.pure ()) () (Encode.encoding e) :=
theorem unreadLength {l} : Puts [.length] (Pure.pure ()) () (Encode.length l) :=
theorem vecDest : {x : _} → Puts (unarySlots rmSlots) Field.vecDest x (Encode.vecDest x)
theorem vecMem : {x : _} → Puts rmSlots Field.vecMem x (Encode.vecMem x)
theorem vecSource : {x : _} → Puts sourceSlots Field.vecSource x (Encode.vecSource x)
theorem vvvvMask {v} : Puts [.vvvv] Field.vvvvMask v (Encode.vvvvMask v) := vvvvBits.map
theorem vvvvTile {v} : Puts [.vvvv] Decode.vvvvTile v (Encode.vvvvTile v) := vvvvBits.map
variable {m : DecodeM α} {w : α → Operands}
variable {m : DecodeM α} {w : α → Operands}
variable {α β : Type} {T D S : Slots} {o : Operands}
