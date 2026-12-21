-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsOperand
public import X86.Proofs.Encode.PutsConstant

/-! Readers of general-purpose operands, built from the rules. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size} {T : Slots} {o : Operands}

namespace Puts

theorem opSize16or32 : {s : _} → Puts sizeSlots Field.opSize16or32 s (Encode.opSize16or32 s)
  | .b16 => (opSize (s := .b16)).map
  | .b32 => (opSize (s := .b32)).map

theorem x87Layout : {s : _} → Puts sizeSlots Decode.x87Layout s (Encode.x87Layout s)
  | .b16 => (opSize (s := .b16)).map
  | .b32 => (opSize (s := .b32)).map

theorem portSize : {s : _} → Puts [.size, .w, .low, .low2] Decode.portSize s (Encode.portSize s)
  | .b8 => (opSizeOrByte (sz := .b8)).map
  | .b16 => (opSizeOrByte (sz := .b16)).map
  | .b32 => (opSizeOrByte (sz := .b32)).map

theorem moffs : {a : _} → Puts (.addr :: .seg :: immSlots) DecodeM.moffs a (Encode.moffs a)
  | ⟨_, .regs none none, _, s⟩ =>
    Steps.to (addressSize.next <| dataSeg.next <|
      (offset (by cases s <;> simp [Width])).next .done) (by rfl)
  | ⟨_, .regs none (some _), _, _⟩ | ⟨_, .regs (some _) _, _, _⟩ | ⟨_, .rip, _, _⟩ => impossible rfl

theorem narrowed {n bits} {v : Bits n} {g : Bits n → α} (k : bits % 8 == 0 && bits ≤ᵇ 64) :
    Puts immSlots (do return g (Bits.zext n (← Field.unsigned bits))) (g v) (narrowed bits v) :=
  Steps.to ((unsigned k).next <| .doneIf fun e => congrArg g (eq_of_beq e)) (by rfl)

theorem ignoringOperand_register {x : α} : Puts inRmSlots (Field.ignoringOperand x) x anyRegister :=
  skipOperand_register.map (g := fun _ => x)
theorem ignoringOperand_at {x : α} {y} : Puts memSlots (Field.ignoringOperand x) x (memoryAt y) :=
  skipOperand_at.map (g := fun _ => x)
theorem ignoringOperand_memory {x : α} : Puts memSlots (Field.ignoringOperand x) x anyMemory :=
  skipOperand_memory.map (g := fun _ => x)

theorem rm : {x : RegMem sz} → Puts rmSlots Field.rm x (Encode.rm x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem rmSource : {x : RegMemImm sz} → Puts rmSlots Field.rmSource x (Encode.rmSource x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .imm _ => impossible rfl

theorem regMem16 : {x : _} → Puts (.size :: .w :: rmSlots) Field.regMem16 x (Encode.regMem16 x)
  | .reg .. => Steps.ifReg (opSize.next <| rmGpr.next .done) (by rfl)
  | .mem _ => mem.map.one.ifMem rfl

theorem _root_.X86.Encode.Twin.regMem16 :
    {x : _} → Twin (.size :: .w :: rmSlots) Field.regMem16 (Encode.regMem16 x)
  | .reg s _ => Twins.ifReg (Twin.opSize.next s fun _ => rmGpr.still rfl fun _ => .done) (by rfl)
  | .mem _ => (Twin.same mem.map rfl).one.ifMem rfl

theorem gprMem : {x : _} → Puts rmSlots Field.gprMem x (Encode.gprMem x)
  | .reg _ | .anyRsp => vectorGpr.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem regSource : {x : RegImm sz} → Puts regSlots Field.regSource x (Encode.regSource x)
  | .reg _ => reg.map
  | .imm _ => impossible rfl

theorem immSource {m w} (last : ∀ a, Puts immSlots m a (w a)) :
    {x : RegImm sz} → Puts immSlots (Field.immSource m) x (Encode.immSource w x)
  | .reg _ => impossible rfl
  | .imm v => (last v).map

theorem fullImm {x : RegImm sz} : Puts immSlots Field.fullImm x (Encode.fullImm x) :=
  immSource fun _ => imm
theorem byteImm {x : RegImm sz} : Puts immSlots Field.byteImm x (Encode.byteImm x) :=
  immSource fun _ => signedImm8
theorem bitIndex {x : RegImm sz} : Puts immSlots Decode.bitIndex x (Encode.bitIndex x) :=
  immSource fun _ => narrowed (g := id) rfl
theorem rowInImm {x} : Puts immSlots Decode.rowInImm x (Encode.rowInImm x) :=
  immSource fun _ => narrowed (g := id) rfl

theorem rmwDest : {x : RmwDest sz} → Puts (.lock :: rmSlots) Field.rmwDest x (Encode.rmwDest x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem .. => Steps.ifMem (lock.next <| mem.next .done) (by rfl)

theorem rmOperands {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fitReg [inRmSlots, T] (seq rmSlots T))
    (k₂ : fitMem [memSlots, T] (seq rmSlots T)) (k₃ : wellFormed (seq rmSlots T)) :
    {x : TwoOperands sz} → Puts (seq rmSlots T) (Field.rmOperands m) x (Encode.rmOperands w x)
  | .reg _ (.reg r) => Steps.ifReg (rmReg.next <| (last (.reg r)).next .done) k₁
  | .reg _ (.imm v) => Steps.ifReg (rmReg.next <| (last (.imm v)).next .done) k₁
  | .reg _ (.mem _) => impossible k₃
  | .mem _ r => Steps.ifMem (mem.next <| (last r).next .done) k₂

