-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsParts

/-! What the basic readers return. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α : Type} {sz : Size} {w : Seen} {p : Spot}

namespace Yields

theorem amd {Q} (k : Q (w.d.cpu.hasQuirk .amdEncodings) p) : Yields w DecodeM.amd p Q :=
  map (dialect k)
theorem has {f Q} (k : Q (w.d.cpu.has f) p) : Yields w (DecodeM.has f) p Q := map (dialect k)

theorem mayReject {d Q} : Yields w (DecodeM.mayReject d) p Q :=
  fun _ bs _ _ _ _ e => by cases bs <;> cases e
theorem mayRejectUnless {d b Q} (k : b = true → Q () p) :
    Yields w (DecodeM.mayRejectUnless d b) p Q := ite (fun e => pure (k e)) fun _ => mayReject
theorem reservedIf {d b Q} (k : Q () p) : Yields w (DecodeM.reservedIf d b) p Q :=
  ite (fun _ _ bs _ _ _ _ e => by cases bs <;> cases e) fun _ => pure k
theorem amdMayIgnore {d f Q} : Yields w (DecodeM.amdMayIgnore d f) p Q :=
  bind (amd (bind (require fun _ => bind mayReject)))

theorem orInvalid {Q : α → Spot → Prop} :
    {o : Option α} → (∀ a, o = some a → Q a p) → Yields w (DecodeM.orInvalid o) p Q
  | none, _ => invalid
  | some _, k => pure (k _ rfl)

/-- Reading ModRM may leave the spot as it was. -/
theorem peek {Q} (n : p.stage ≠ .bare) (k : Q w.m p) : Yields w DecodeM.modrm p Q := by
  intro s bs a s' bs' t e
  obtain ⟨rfl, u⟩ := t.read n e
  obtain ⟨st, j⟩ := p
  refine ⟨⟨st, j⟩, ⟨u.1, u.2, u.3, fun c => u.4 ?_, u.5.imp_right ?_, u.6⟩, k⟩ <;> cases st <;>
    simp_all [Spot.sawModrm, Spot.hasModrm]

theorem hasEmbeddedRounding {Q} (n : w.h.evexB → p.stage ≠ .bare)
    (k : Q (w.h.evexB && w.m.field 6 2 == 3) p) : Yields w DecodeM.hasEmbeddedRounding p Q :=
  bind (head fun _ => ite (b := w.h.evexB) (fun b => map (peek (n b) (by rwa [b] at k)))
    fun b => pure (by rwa [b] at k))

theorem lengthCode {Q} (n : w.h.evexB → p.stage ≠ .bare) (k : Q (lengthOf w.h w.m) p) :
    Yields w DecodeM.lengthCode p Q :=
  bind (hasEmbeddedRounding n (ite (fun e => pure (by rwa [lengthOf, e] at k))
    fun e => map (head fun _ => by rwa [lengthOf, e] at k)))

theorem embedded {meaning Q} (n : p.stage ≠ .bare) (yes : Rounds w → ∀ x, Q (meaning x) p)
    (no : Q .mxcsr p) : Yields w (Field.embedded meaning) p Q :=
  bind (hasEmbeddedRounding (fun _ => n) (ite (fun e => bind (consume (map (head fun _ =>
    yes ((Bool.and_eq_true_iff.1 e).imp_right eq_of_beq) _)))) fun _ => pure no))

theorem operand64 {Q} (k : Q (w.d.is64Bit && w.h.w) p) : Yields w DecodeM.operand64 p Q :=
  bind (long (map (head fun _ => k)))

theorem opSize {Q} (a : Gives w sizeSlots (Encode.opSize .b16) 0 → Q .b16 p)
    (b : Gives w sizeSlots (Encode.opSize .b32) 0 → Q .b32 p)
    (c : w.d.is64Bit → w.h.w → Q .b64 p) : Yields w DecodeM.opSize p Q := by
  refine bind (dialect (bind (head fun _ => map (operand64 ?_))))
  split
  · exact (Bool.and_eq_true_iff.1 ‹_›).elim c
  split <;> rename_i e
  · exact a (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))
  · exact b (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))

theorem addressSize {Q} (k : Q (addressSizeOf w.d w.h.prefix67) p) :
    Yields w DecodeM.addressSize p Q := by
  intro s bs a s' bs' t e
  rw [run_addressSize] at e; cases e
  exact ⟨_, t, by rw [t.dialect, t.head]; exact k⟩

theorem segFor {base Q} (k : Q (w.h.seg.getD (DecodeM.usualSeg base)) p) :
    Yields w (DecodeM.segFor base) p Q := map (head fun _ => k)

theorem regNumber {Q} (n : p.stage ≠ .bare) (k : ∀ x, Within x w.h.r → Q x p) :
    Yields w Field.regNumber p Q :=
  bind (peek n (map (head fun _ => k _ (joined _ _ w.parsed.tidy.r))))

theorem rmNumber {Q} (n : p.stage ≠ .bare) (k : Q (w.m.field 0 3 + w.h.b) p.sawModrm) :
    Yields w Field.rmNumber p Q := bind (modrm n (map (head fun _ => k)))

theorem opcodeNumber {Q} (k : Q (w.h.opcode.field 0 3 + w.h.b) p) :
    Yields w Field.opcodeNumber p Q := bind (head fun _ => map (head fun _ => k))

theorem vvvvNumber {Q} (k : ∀ n, n < 32 → VvvvOk w (.vec n) → Q n p) :
    Yields w Field.vvvvNumber p Q :=
  bind (consume (bind (consume (bind (head fun _ => bind (head fun _ =>
    map (long (VvvvOk.read.elim (k _)))))))))

theorem registerOnly {m Q} (n : p.stage ≠ .bare) (k : OnRegister w → Yields w m p Q) :
    Yields w (Field.registerOnly m) p Q :=
  bind (map (peek n (bind (require fun e => k (eq_of_beq e)))))

theorem gpr {m Q} (x : Yields w m p fun n q => n < 32 ∧
    ∀ g, Gpr.number g = n → (Encode.gpr g).fits w.d w.h → Q g q) : Yields w (Field.gpr m) p Q :=
  bind (x.mono fun n _ ⟨lt, k⟩ => bind (dialect (bind (require fun e => pure
    (k _ (number_ofNumber n lt) (by rw [Encode.gpr, number_ofNumber n lt]; exact e))))))

theorem byteRegs (d h) : ∀ n < 32,
    let g : Reg .b8 := ((if h.rex then none else List.lookup n
      [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]).map .high).getD (.low (Gpr.ofNumber n))
    (register g).number = n ∧ (register g).fits d h := by
  intro n lt
  by_cases k : n / 4 = 1
  · obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    all_goals cases e : h.rex <;> exact ⟨rfl, by first | exact e | exact congrArg (!·) e⟩
  · have : (n == 4) = false ∧ (n == 5) = false ∧ (n == 6) = false ∧ (n == 7) = false := by
      simp; omega
    simp [List.lookup, this, register, number_ofNumber n lt, k, RegField.number, RegField.fits]

theorem register {m} {Q : Reg sz → Spot → Prop} (x : Yields w m p fun n q => n < 32 ∧
    ∀ g, (register g).number = n → (register g).fits w.d w.h → Q g q) :
    Yields w (Field.register sz m) p Q := by
  cases sz
  · exact bind (x.mono fun n _ ⟨lt, k⟩ => bind (head fun _ => pure
      ((byteRegs w.d w.h n lt).elim (k _))))
  all_goals exact map (gpr (x.mono fun _ _ ⟨lt, k⟩ => ⟨lt, fun g => k (.low g)⟩))

theorem belowEight {m Q} (x : Yields w m p fun n => Q (Bits.ofNat 3 n)) :
    Yields w (Field.belowEight m) p Q :=
  bind (x.mono fun _ _ k => bind (head fun _ => bind (amd (bind (require fun _ =>
    bind (mayRejectUnless fun _ => pure k))))))

theorem maskOrTileReg {Q} (n : p.stage ≠ .bare) (k : ∀ x, Q x p) :
    Yields w Field.maskOrTileReg p Q :=
  bind (regNumber n fun _ _ => bind (dialect (bind (belowEight (pure
    (bind (mayRejectUnless fun _ => pure (k _))))))))

theorem maskField {Q} (k : ∀ x, Gives w [.mask] (mergeMask x) 0 → Q x p) :
    Yields w Field.maskField p Q :=
