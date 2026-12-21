




































      (.cfcmovcc c s (.select dst other src))
      (.cmovcc c s (.into dst other) src)
      (join [Encode.regGpr dst, Encode.rm src, o, Encode.flagEffect e]) :=
      (join [Encode.regGpr other, nd, Encode.vvvvGpr dst, Encode.rm src]) :=
      (join [Encode.regGpr other, nd, nf, Encode.vvvvGpr dst, Encode.rm src]) :=
      (join [nd, Encode.regGpr dst, Encode.rm src, o, Encode.flagEffect e]) :=
      (offset (by cases s <;> simp [Width])).next .done) (by rfl)
    (.cfcmovcc c s (.toMem a other)) (join [Encode.regGpr other, nf, Encode.mem a]) :=
    (.cfcmovcc c s (.toReg dst (.reg (.low other))))
    (.cfcmovcc c s (.toReg dst src)) (join [Encode.regGpr dst, Encode.rm src]) :=
    (.movbeLoad s dst (.reg (.low src))) (join [Encode.regGpr src, Encode.rmGpr dst]) :=
    (.movbeStore s dst src) (join [Encode.regGpr src, Encode.mem dst]) :=
    (cond.next <| rmGpr.next .done) (by rfl)) rfl
    (join [Encode.cond c, Encode.rm x]) :=
    (join [Encode.regGpr other, nf, Encode.rmGpr dst]) :=
    (join [nd, Encode.cond c, Encode.rmGpr dst]) :=
    (k₁ : fitReg [inRmSlots, T] (seq rmSlots T)) (k₂ : fitMem [memSlots, T] (seq rmSlots T))
    (k₂ : fit none [[.nd], [.vvvv], rmSlots] (.nd :: .vvvv :: T)) :
    (k₂ : fitMem [memSlots, T] (seq rmSlots T)) (k₃ : wellFormed (seq rmSlots T)) :
    (k₃ : wellFormed (seq rmSlots T)) (k₄ : apart (seq rmSlots T) [.lock]) :
    Puts (.nd :: .reg :: .imm :: .mask :: rmSlots) (Decode.multiplyBy m .b16) (.imulzu dst src v e)
    Puts (.nd :: .reg :: .imm :: .mask :: rmSlots) (Decode.multiplyBy m s) (.imulImm s dst src v e)
    Puts (.reg :: .nd :: .mask :: .vvvv :: rmSlots) (Decode.promotedMove c s)
    Puts (.reg :: .nd :: .mask :: .vvvv :: rmSlots) (Decode.promotedMove c s)
    Puts (seq (seq rmSlots T) [.lock]) (Field.rmwOperands m) x (Encode.rmwOperands w x) :=
    Puts [.lock] (Field.inPlace (unlocked x)) x (Encode.inPlace x)
    Puts [.nd, .vvvv, .lock] (Field.nddOperands (sources x)) x (Encode.nddOperands x)
    Puts immSlots (Decode.farConstant sz) x (Encode.farConstant x)
    Puts immSlots (do return g (Bits.zext n (← Field.unsigned bits))) (g v) (narrowed bits v) :=
    Puts inRmSlots (regOrMem m g) a o := h.one.ifReg rfl
    Steps.to (addressSize.next <| dataSeg.next <|
    {x : _} → Twin (.size :: .w :: rmSlots) Field.regMem16 (Encode.regMem16 x)
    {x : Ndd α (RegMem sz)} → Puts (.nd :: .vvvv :: T) (Field.ndd m) x (Encode.ndd w x)
    {x : RegImm sz} → Puts immSlots (Field.immSource m) x (Encode.immSource w x)
    {x : TwoOperands sz} → Puts (seq rmSlots T) (Field.rmOperands m) x (Encode.rmOperands w x)
  (rmOperands last k₁ k₂ k₃).bind inPlace.last k₄
  immSource fun _ => imm
  immSource fun _ => narrowed (g := id) rfl
  immSource fun _ => narrowed (g := id) rfl
  immSource fun _ => signedImm8
  mem.map.one.ifMem rfl
  nd_on.bind (Steps.ifReg (U := .low :: .low16 :: inRmSlots)
  skipOperand_at.map (g := fun _ => x)
  skipOperand_memory.map (g := fun _ => x)
  skipOperand_register.map (g := fun _ => x)
  Steps.to ((unsigned k).next <| .doneIf fun e => congrArg g (eq_of_beq e)) (by rfl)
  Steps.to (nd_off.over <| .peek fun _ => cond.next <| rm.next .done) (by rfl)
  Steps.to (nd_off.over <| regGpr.next <| rm.next <| h.next <| flagEffect.next .done) (by rfl)
  Steps.to (nd_on.next <| regGpr.next <| rm.next <| h.next <| flagEffect.next .done) (by rfl)
  Steps.to (regGpr.next (orReg rmGpr.map).last.one) (by rfl)
  Steps.to (regGpr.next <| nd_off.over <| nf_off.over <| rm.next .done) (by rfl)
  Steps.to (regGpr.next <| nd_off.over <| nf_on.next <| (orReg rmGpr.map).next .done) (by rfl)
  Steps.to (regGpr.next <| nd_off.over <| nf_on.next <| orMem.next .done) (by rfl)
  Steps.to (regGpr.next <| nd_on.next <| nf_off.over <| vvvvGpr.next <| rm.next .done) (by rfl)
  Steps.to (regGpr.next <| nd_on.next <| nf_on.next <| vvvvGpr.next <| rm.next .done) (by rfl)
  Steps.to (regGpr.next orMem.last.one) (by rfl)
  | .b16 => (opSize (s := .b16)).map
  | .b16 => (opSize (s := .b16)).map
  | .b16 => (opSizeOrByte (sz := .b16)).map
  | .b32 => (opSize (s := .b32)).map
  | .b32 => (opSize (s := .b32)).map
  | .b32 => (opSizeOrByte (sz := .b32)).map
  | .b8 => (opSizeOrByte (sz := .b8)).map
  | .imm .. => Steps.to ((unsigned (size_bytes sz)).next <| (unsigned rfl).next .done) (by rfl)
  | .imm _ => impossible rfl
  | .imm _ => impossible rfl
  | .imm v => (last v).map
  | .inPlace _ => Steps.to (nd_off.over inPlace.map.one) (by rfl)
  | .inPlace _ => Steps.to (nd_off.over regGpr.map.one) (by rfl)
  | .inPlace x => Steps.to (nd_off.over (last x).map.one) k₁
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next .done) (by rfl)
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next <| regGpr.next .done) (by rfl)
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next <| rm.next .done) k₂
  | .keep => nf_on.map
  | .mem .. => lock.map
  | .mem .. => Steps.ifMem (lock.next <| mem.next .done) (by rfl)
  | .mem _ => (Twin.same mem.map rfl).one.ifMem rfl
  | .mem _ => impossible rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .mem _ => Steps.ifMem (consume.over orMem.one) (by rfl)
  | .mem _ r => Steps.ifMem (mem.next <| (last r).next .done) k₂
  | .reg .. => Steps.done.to rfl
  | .reg .. => Steps.ifReg (opSize.next <| rmGpr.next .done) (by rfl)
  | .reg _ (.imm v) => Steps.ifReg (rmReg.next <| (last (.imm v)).next .done) k₁
  | .reg _ (.mem _) => impossible k₃
  | .reg _ (.reg r) => Steps.ifReg (rmReg.next <| (last (.reg r)).next .done) k₁
  | .reg _ => (orReg rmReg.map).one.ifReg rfl
  | .reg _ => impossible rfl
  | .reg _ => reg.map
  | .reg _ => rmReg.map.one.ifReg rfl
  | .reg _ => rmReg.map.one.ifReg rfl
  | .reg _ => rmReg.map.one.ifReg rfl
  | .reg _ | .anyRsp => vectorGpr.one.ifReg rfl
  | .reg s _ => Twins.ifReg (Twin.opSize.next s fun _ => rmGpr.still rfl fun _ => .done) (by rfl)
  | .set => nf_off.map
  | ⟨_, .regs none (some _), _, _⟩ | ⟨_, .regs (some _) _, _, _⟩ | ⟨_, .rip, _, _⟩ => impossible rfl
  | ⟨_, .regs none none, _, s⟩ =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers of general-purpose operands, built from the rules. -/
@[expose] public section
end
end Puts
end X86.Encode
module
namespace Puts
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.PutsConstant
public import X86.Proofs.Encode.PutsOperand
section
theorem _root_.X86.Encode.Twin.regMem16 :
theorem bitIndex {x : RegImm sz} : Puts immSlots Decode.bitIndex x (Encode.bitIndex x) :=
theorem byteImm {x : RegImm sz} : Puts immSlots Field.byteImm x (Encode.byteImm x) :=
theorem exchanged : {x : RegMem sz} → Puts rmSlots Decode.exchanged x (Encode.exchanged x)
theorem farConstant : {x : FarPointer sz} →
theorem flagEffect : {e : _} → Puts [.mask] Field.flagEffect e (Encode.flagEffect e)
theorem fullImm {x : RegImm sz} : Puts immSlots Field.fullImm x (Encode.fullImm x) :=
theorem gprDest : {x : _} → Puts (.nd :: .vvvv :: regSlots) Field.gprDest x (Encode.gprDest x)
theorem gprMem : {x : _} → Puts rmSlots Field.gprMem x (Encode.gprMem x)
theorem ignoringOperand_at {x : α} {y} : Puts memSlots (Field.ignoringOperand x) x (memoryAt y) :=
theorem ignoringOperand_memory {x : α} : Puts memSlots (Field.ignoringOperand x) x anyMemory :=
theorem ignoringOperand_register {x : α} : Puts inRmSlots (Field.ignoringOperand x) x anyRegister :=
theorem immSource {m w} (last : ∀ a, Puts immSlots m a (w a)) :
theorem inPlace : {x : RmwOperands sz} →
theorem moffs : {a : _} → Puts (.addr :: .seg :: immSlots) DecodeM.moffs a (Encode.moffs a)
theorem movbeStore_mem {s dst src} : Puts (.reg :: memSlots) (Decode.movbeStore s)
theorem movbeStore_reg {s dst src} : Puts (.reg :: inRmSlots) (Decode.movbeStore s)
theorem multiplyBy_plain {m src v e} (h : Puts immSlots (m s.size) v o) :
theorem multiplyBy_zu {m src v e} (h : Puts immSlots (m .b16) v o) :
theorem narrowed {n bits} {v : Bits n} {g : Bits n → α} (k : bits % 8 == 0 && bits ≤ᵇ 64) :
theorem ndd {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fit none [[.nd], T] (.nd :: .vvvv :: T))
theorem nddOperands : {x : Ndd (RmwOperands sz) (TwoOperands sz)} →
theorem opSize16or32 : {s : _} → Puts sizeSlots Field.opSize16or32 s (Encode.opSize16or32 s)
theorem orMem {m} {g : Address → α} {a} : Puts memSlots (regOrMem m g) (g a) (Encode.mem a) :=
theorem orReg {m} {g : Address → α} {a} (h : Puts inRmSlots m a o) :
theorem portSize : {s : _} → Puts [.size, .w, .low, .low2] Decode.portSize s (Encode.portSize s)
theorem promotedMove_copy : Puts (.reg :: .nd :: .mask :: inRmSlots) (Decode.promotedMove c s)
theorem promotedMove_into {src} :
theorem promotedMove_load {src} : Puts (.reg :: .nd :: .mask :: rmSlots) (Decode.promotedMove c s)
theorem promotedMove_select {src} :
theorem promotedMove_store {a} : Puts (.reg :: .nd :: .mask :: memSlots) (Decode.promotedMove c s)
theorem regMem16 : {x : _} → Puts (.size :: .w :: rmSlots) Field.regMem16 x (Encode.regMem16 x)
theorem regSource : {x : RegImm sz} → Puts regSlots Field.regSource x (Encode.regSource x)
theorem rm : {x : RegMem sz} → Puts rmSlots Field.rm x (Encode.rm x)
theorem rmOperands {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fitReg [inRmSlots, T] (seq rmSlots T))
theorem rmSource : {x : RegMemImm sz} → Puts rmSlots Field.rmSource x (Encode.rmSource x)
theorem rmwDest : {x : RmwDest sz} → Puts (.lock :: rmSlots) Field.rmwDest x (Encode.rmwDest x)
theorem rmwOperands {m w} {x : RmwOperands sz} (last : ∀ a, Puts T m a (w a))
theorem rowInImm {x} : Puts immSlots Decode.rowInImm x (Encode.rowInImm x) :=
theorem setOrSetzu_set {x} : Puts (.nd :: .low :: .low16 :: rmSlots) Decode.setOrSetzu (.setcc c x)
theorem setOrSetzu_zu : Puts (.nd :: .low :: .low16 :: inRmSlots) Decode.setOrSetzu (.setzucc c dst)
theorem stackPos {i} : Puts inRmSlots Decode.stackPos i (Encode.stackPos i) := rmBits.map
theorem x87Layout : {s : _} → Puts sizeSlots Decode.x87Layout s (Encode.x87Layout s)
variable {c s} {dst other : Gpr}
variable {α : Type} {sz : Size} {T : Slots} {o : Operands}
